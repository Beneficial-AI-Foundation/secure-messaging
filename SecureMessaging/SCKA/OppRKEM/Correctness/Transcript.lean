/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Construction
public import SecureMessaging.RKEM.Correctness.Chain

/-!
# Opp-RKEM execution transcripts

## Definitions

* An execution transcript `T` is a table indexed by epoch `e ∈ ℤ`. Its entry `T e` records
  the receiver's key pair and the RKEM round for epoch `e`, each when available. The round
  updates the sender's fresh pair for epoch `e + 1`.
* The validity predicate `Transcript.Valid` requires B's initial updated pair at epoch `1`.
  Later pairs and all rounds must be possible RKEM outputs on the recorded inputs.
* The agreement predicate `T.Agrees` requires equal sender and receiver keys in every
  recorded round.

## Results

Let `T` be a valid transcript for an RKEM with deterministic decapsulation.

* Inserting a possible fresh pair at epoch `e > 1` or a possible round at epoch `e > 0`
  preserves validity if the corresponding slot is empty (`Transcript.Valid.setKeypair`,
  `Transcript.Valid.setEnc`).
* Decapsulating a recorded ciphertext with the keys used in that round yields the recorded
  receiver key and the sender's updated encapsulation key (`Transcript.Valid.decaps_eq`).
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp
open RKEMScheme (Role)

/-! ## Epochs of a party

A encapsulates in odd epochs and B in even epochs, as in the table of roles of the
construction. -/

/-- Parity of the epochs in which the party receives the ciphertext as requester. -/
def reqParity : Role → ℤ
  | .A => 0
  | .B => 1

/-- Parity of the epochs in which the party encapsulates as responder. -/
def resParity : Role → ℤ
  | .A => 1
  | .B => 0

/-- The peer's requester parity is the party's responder parity. -/
@[simp] theorem reqParity_peer (role : Role) : reqParity role.peer = resParity role := by
  cases role <;> rfl

/-- The peer's responder parity is the party's requester parity. -/
@[simp] theorem resParity_peer (role : Role) : resParity role.peer = reqParity role := by
  cases role <;> rfl

/-- Requester and responder epochs have different parities. -/
theorem reqParity_ne_resParity (role : Role) : reqParity role ≠ resParity role := by
  cases role <;> decide

/-- Adding one exchanges responder and requester parity. -/
theorem succ_parity (role : Role) (e : ℤ) :
    (e + 1) % 2 = reqParity role ↔ e % 2 = resParity role := by
  cases role <;> simp only [reqParity, resParity] <;> omega

/-- The tactic `parity_omega role` splits on the party, simplifies epoch parities and
calls `omega`. -/
macro "parity_omega " role:ident : tactic =>
  `(tactic| (cases $role:ident <;>
    simp only [reqParity, resParity, Role.peer] at * <;> omega))

/-- The sender in epoch `e` is A for odd `e` and B for even `e`. -/
def responder (e : ℤ) : Role := if e % 2 = 1 then .A else .B

/-- A party is the responder of exactly the epochs of its responder parity. -/
theorem responder_eq_iff (e : ℤ) (role : Role) :
    responder e = role ↔ e % 2 = resParity role := by
  unfold responder
  cases role <;> simp only [resParity] <;> split_ifs <;> simp <;> omega

/-- The responder alternates from one epoch to the next. -/
theorem responder_succ (e : ℤ) : responder (e + 1) = (responder e).peer := by
  unfold responder
  split_ifs <;> first | rfl | omega

/-- Initial local state of party `role` for initialization key `ik`. -/
def initialState {Par EK DK CT Sym : Type} (role : Role) (ik : InitKey Par EK DK) :
    State Par EK DK CT Sym :=
  match role with
  | .A => initA ik
  | .B => initB ik

/-- Record for one epoch. The receiver's key pair and the completed round are both optional. -/
structure EpochTranscript (EK DK CT K : Type) where
  /-- Fresh key pair, except at bootstrap index `1`, which contains B's updated pair. -/
  keypair : Option (EK × DK)
  /-- Complete encapsulation round, including the receiver's deterministic output. -/
  enc : Option (RKEMScheme.ChainRound EK DK CT K)

/-- Type of tables with one transcript entry per integer epoch. -/
abbrev Transcript (EK DK CT K : Type) := ℤ → EpochTranscript EK DK CT K

variable {Par EK DK CT K : Type}

/-- The shared key produced by encapsulation at an epoch. -/
def EpochTranscript.key (entry : EpochTranscript EK DK CT K) : Option K :=
  entry.enc.map (·.senderKey)

/-- The shared key recovered by decapsulation at an epoch. -/
def EpochTranscript.receivedKey (entry : EpochTranscript EK DK CT K) : Option K :=
  entry.enc.map (·.receiverKey)

/-- The updated key pair for receiving epoch `e`, if available. B's initial pair is already
updated. -/
def Transcript.updatedPair (T : Transcript EK DK CT K) (e : ℤ) : Option (EK × DK) :=
  if e = 1 then (T e).keypair else (T (e - 1)).enc.map (·.updated)

/-- The decapsulation key for epoch `e`, if available. After initialization, each fresh key
becomes an updated key when its owner encapsulates in epoch `e - 1`. -/
def Transcript.dk (T : Transcript EK DK CT K) (e : ℤ) : Option DK :=
  if e = 1 ∨ (T (e - 1)).enc.isSome then (T.updatedPair e).map Prod.snd
  else (T e).keypair.map Prod.snd

/-- The peer's copy of the encapsulation key for epoch `e`, if available. For `e > 1`, the
copy is updated iff `e - 1` belongs to the peer's ciphertext acknowledgement set `ctRec`. -/
def Transcript.ekPeer (T : Transcript EK DK CT K) (ctRec : Finset ℤ) (e : ℤ) : Option EK :=
  if e = 1 ∨ e - 1 ∈ ctRec then (T.updatedPair e).map Prod.fst
  else (T e).keypair.map Prod.fst

/-- Predicate requiring equal sender and receiver keys in every round of transcript `T`. -/
def Transcript.Agrees (T : Transcript EK DK CT K) : Prop :=
  ∀ e round, (T e).enc = some round → round.senderKey = round.receiverKey

/-- Initial transcript containing only B's updated key pair `keys`. -/
def Transcript.initial (keys : EK × DK) : Transcript EK DK CT K :=
  fun e => ⟨if e = 1 then some keys else none, none⟩

/-- Add a freshly sampled pair at its receiving epoch. -/
def Transcript.setKeypair (T : Transcript EK DK CT K) (e : ℤ) (keys : EK × DK) :
    Transcript EK DK CT K :=
  Function.update T e { T e with keypair := some keys }

/-- Add a complete encapsulation round. -/
def Transcript.setEnc (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) : Transcript EK DK CT K :=
  Function.update T e { T e with enc := some round }

/-! ## Recording a key pair or a round -/

/-- Adding a key pair preserves all encapsulation records. -/
@[simp] theorem Transcript.setKeypair_enc (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) : (T.setKeypair e keys j).enc = (T j).enc := by
  by_cases h : j = e <;> simp [Transcript.setKeypair, h]

/-- Adding a non-bootstrap pair leaves every updated pair unchanged. -/
@[simp] theorem Transcript.setKeypair_updatedPair (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) (he : e ≠ 1) :
    (T.setKeypair e keys).updatedPair j = T.updatedPair j := by
  by_cases hj : j = 1
  · subst j
    simp [Transcript.updatedPair, Transcript.setKeypair, Ne.symm he]
  · simp [Transcript.updatedPair, hj]

/-- Existing key-pair records survive insertion at an empty epoch. -/
theorem Transcript.setKeypair_preserves (T : Transcript EK DK CT K) (e : ℤ)
    (keys : EK × DK) (he : (T e).keypair = none) (j : ℤ) (old : EK × DK)
    (hj : (T j).keypair = some old) : (T.setKeypair e keys j).keypair = some old := by
  have hne : j ≠ e := by intro h; subst j; simp [he] at hj
  simp [Transcript.setKeypair, hne, hj]

/-- Adding a non-bootstrap pair changes no decapsulation key at other epochs. -/
theorem Transcript.setKeypair_dk_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) (he : e ≠ 1) (hj : j ≠ e) :
    (T.setKeypair e keys).dk j = T.dk j := by
  simp only [Transcript.dk, Transcript.setKeypair_enc,
    Transcript.setKeypair_updatedPair T e j keys he]
  simp [Transcript.setKeypair, hj]

/-- Adding a pair at an empty non-bootstrap epoch preserves every existing value of `ekPeer`. -/
theorem Transcript.setKeypair_ekPeer_preserves (T : Transcript EK DK CT K)
    (e : ℤ) (keys : EK × DK) (he : e ≠ 1) (hempty : (T e).keypair = none)
    (ack : Finset ℤ) (j : ℤ) (ek : EK) (hek : T.ekPeer ack j = some ek) :
    (T.setKeypair e keys).ekPeer ack j = some ek := by
  unfold Transcript.ekPeer at hek ⊢
  rw [Transcript.setKeypair_updatedPair T e j keys he]
  split
  · rename_i hc
    simpa only [ite_eq_left hc] using hek
  · rename_i hc
    rw [ite_eq_right hc] at hek
    obtain ⟨old, hold, hval⟩ := Option.map_eq_some_iff.mp hek
    rw [T.setKeypair_preserves e keys hempty j old hold]
    simpa using hval

/-- Adding an encapsulation preserves all fresh-key records. -/
@[simp] theorem Transcript.setEnc_keypair (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) :
    (T.setEnc e round j).keypair = (T j).keypair := by
  by_cases hj : j = e <;> simp [Transcript.setEnc, hj]

/-- An encapsulation insertion changes no other encapsulation record. -/
theorem Transcript.setEnc_enc_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e) :
    (T.setEnc e round j).enc = (T j).enc := by
  simp [Transcript.setEnc, hj]

/-- Insertion at an empty epoch preserves every existing encapsulation record. -/
theorem Transcript.setEnc_preserves (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hempty : (T e).enc = none)
    (j : ℤ) (old : RKEMScheme.ChainRound EK DK CT K) (hj : (T j).enc = some old) :
    (T.setEnc e round j).enc = some old := by
  have hne : j ≠ e := by intro he; subst j; rw [hempty] at hj; cases hj
  rw [T.setEnc_enc_of_ne e j round hne]
  exact hj

/-- Recording a round changes the updated pair only at the following epoch. -/
theorem Transcript.setEnc_updatedPair_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e + 1) :
    (T.setEnc e round).updatedPair j = T.updatedPair j := by
  have hpred : j - 1 ≠ e := by omega
  by_cases hj1 : j = 1
  · simp [Transcript.updatedPair, hj1]
  · simp [Transcript.updatedPair, hj1, T.setEnc_enc_of_ne e (j - 1) round hpred]

/-- Recording a round changes the decapsulation key only at the following epoch. -/
theorem Transcript.setEnc_dk_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e + 1) :
    (T.setEnc e round).dk j = T.dk j := by
  have hpred : j - 1 ≠ e := by omega
  simp only [Transcript.dk, T.setEnc_enc_of_ne e (j - 1) round hpred,
    T.setEnc_updatedPair_of_ne e j round hj, T.setEnc_keypair]

/-- Recording a round at a positive epoch outside `ack` changes no value of `ekPeer`. -/
theorem Transcript.setEnc_ekPeer_of_not_mem (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (ack : Finset ℤ)
    (hepos : 0 < e) (hnot : e ∉ ack) (j : ℤ) :
    (T.setEnc e round).ekPeer ack j = T.ekPeer ack j := by
  by_cases hj : j = e + 1
  · have hj1 : e + 1 ≠ 1 := by omega
    simp [Transcript.ekPeer, hj, hj1, hnot]
  · simp only [Transcript.ekPeer, T.setEnc_updatedPair_of_ne e j round hj, T.setEnc_keypair]

/-- Validity predicate for a transcript `T` relative to the RKEM `rkem` and initialization
key `ik`. Each recorded round must be possible given its recorded inputs. -/
structure Transcript.Valid (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (T : Transcript EK DK CT K) : Prop where
  /-- The bootstrap pair is B's initially shared updated pair. -/
  bootstrap : (T 1).keypair = some ik.2
  /-- Each pair at epoch `e > 1` is a possible output of its owner's fresh-key generator. -/
  fresh_mem : ∀ e keys, 1 < e → (T e).keypair = some keys →
    keys ∈ support ((responder e).peer.keygen rkem ik.1)
  /-- Complete rounds have positive encapsulation epochs. -/
  enc_pos : ∀ e round, (T e).enc = some round → 0 < e
  /-- A round uses the fresh pair indexed by the following receiving epoch. -/
  enc_fresh : ∀ e round, (T e).enc = some round → (T (e + 1)).keypair = some round.fresh
  /-- Round 1 uses the bootstrap pair. Later rounds use the preceding round's updated pair. -/
  enc_inputs : ∀ e round, (T e).enc = some round → ∃ peer,
    T.updatedPair e = some peer ∧
    (round.ciphertext, round.senderKey, round.updated.2) ∈
      support ((responder e).encaps rkem ik.1 peer.1 round.fresh.2) ∧
    (responder e).peer.decaps rkem hDet
        ik.1 peer.2 round.ciphertext round.fresh.1 = (round.receiverKey, round.updated.1)

/-- In an agreeing transcript the two round keys coincide. -/
theorem Transcript.receivedKey_eq_key (T : Transcript EK DK CT K) (h : T.Agrees) (e : ℤ) :
    (T e).receivedKey = (T e).key := by
  cases he : (T e).enc with
  | none => simp [EpochTranscript.receivedKey, EpochTranscript.key, he]
  | some round => simp [EpochTranscript.receivedKey, EpochTranscript.key, he, h e round he]

/-! ## Projections of a recorded round

The two projections identify the inputs and outputs of a recorded decapsulation. Acknowledging
ciphertext `q` changes the encapsulation-key projection only at `q + 1`. -/

/-- If the updated pair for epoch `e` is recorded, the owner holds its decapsulation key. -/
theorem Transcript.dk_eq_of_updatedPair (T : Transcript EK DK CT K)
    {e : ℤ} {keys : EK × DK} (h : T.updatedPair e = some keys) :
    T.dk e = some keys.2 := by
  unfold Transcript.dk
  by_cases he : e = 1
  · simp only [he, true_or, ite_true]
    simpa only [he, Option.map_some] using congrArg (Option.map Prod.snd) h
  · have hp : (T (e - 1)).enc.isSome = true := by
      unfold Transcript.updatedPair at h
      simp only [he, ite_false] at h
      cases hec : (T (e - 1)).enc with
      | none => simp [hec] at h
      | some round => simp
    simp [hp, h]

/-- Acknowledging ciphertext `q` changes `ekPeer` only at `q + 1`. -/
theorem Transcript.ekPeer_insert_of_ne (T : Transcript EK DK CT K) (ack : Finset ℤ)
    (q e : ℤ) (hne : e ≠ q + 1) :
    T.ekPeer (insert q ack) e = T.ekPeer ack e := by
  have hpred : e - 1 ≠ q := by omega
  simp [Transcript.ekPeer, hpred]

/-- After a positive recorded ciphertext `q` is acknowledged, `ekPeer` at `q + 1` is the sender's
updated encapsulation key. -/
theorem Transcript.ekPeer_insert_current (T : Transcript EK DK CT K) (ack : Finset ℤ)
    {q : ℤ} (hqpos : 0 < q) {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T q).enc = some round) :
    T.ekPeer (insert q ack) (q + 1) = some round.updated.1 := by
  have hne : q + 1 ≠ 1 := by omega
  simp [Transcript.ekPeer, Transcript.updatedPair, hne, henc]

/-- Before ciphertext `q` is acknowledged, `ekPeer` at `q + 1` is the sender's fresh
encapsulation key. -/
theorem Transcript.ekPeer_next_of_not_mem (T : Transcript EK DK CT K) (ack : Finset ℤ)
    {q : ℤ} (hqpos : 0 < q) (hqnot : q ∉ ack) :
    T.ekPeer ack (q + 1) = (T (q + 1)).keypair.map Prod.fst := by
  have hne : q + 1 ≠ 1 := by omega
  simp [Transcript.ekPeer, hne, hqnot]

/-- Deterministic decapsulation of a recorded ciphertext using the transcript projections
returns its recorded receiver key and the sender's updated encapsulation key. -/
theorem Transcript.Valid.decaps_eq
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (role : Role) (ack : Finset ℤ)
    {q : ℤ} {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T q).enc = some round) (hqpar : q % 2 = reqParity role)
    (hqnot : q ∉ ack) {dk : DK} {ek : EK}
    (hdk : T.dk q = some dk) (hek : T.ekPeer ack (q + 1) = some ek) :
    role.decaps rkem hDet ik.1 dk round.ciphertext ek =
      (round.receiverKey, round.updated.1) := by
  have hqpos := hvalid.enc_pos q round henc
  obtain ⟨peer, hpeer, _, hdec⟩ := hvalid.enc_inputs q round henc
  have hdk' := T.dk_eq_of_updatedPair hpeer
  have hdkEq : dk = peer.2 := Option.some.inj (hdk.symm.trans hdk')
  rw [T.ekPeer_next_of_not_mem ack hqpos hqnot, hvalid.enc_fresh q round henc] at hek
  have hekEq : ek = round.fresh.1 := (Option.some.inj hek).symm
  subst dk
  subst ek
  have hr : responder q = role.peer := (responder_eq_iff q role.peer).mpr (by simpa using hqpar)
  rwa [hr, Role.peer_peer] at hdec

/-! ## Validity of an extended transcript

Each update fills a previously empty transcript slot. -/

/-- A recorded encapsulation has a key pair at its own receiving index. -/
theorem Transcript.Valid.enc_keypair_current
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) {e : ℤ} {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T e).enc = some round) : (T e).keypair.isSome = true := by
  obtain ⟨peer, hpeer, _, _⟩ := hvalid.enc_inputs e round henc
  by_cases he : e = 1
  · simp [he, hvalid.bootstrap]
  · simp only [Transcript.updatedPair, he, ite_false] at hpeer
    obtain ⟨prev, hp, _⟩ := Option.map_eq_some_iff.mp hpeer
    have hf := hvalid.enc_fresh (e - 1) prev hp
    simpa using congrArg Option.isSome hf

/-- Filling a fresh-key slot with a supported pair preserves transcript validity. -/
theorem Transcript.Valid.setKeypair
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (t : ℤ) (keys : EK × DK)
    (ht : 1 < t) (hempty : (T t).keypair = none)
    (hkeys : keys ∈ support ((responder t).peer.keygen rkem ik.1)) :
    (T.setKeypair t keys).Valid rkem hDet ik := by
  have hne : t ≠ 1 := by omega
  refine
    { bootstrap := by simpa [Transcript.setKeypair, Ne.symm hne] using hvalid.bootstrap
      fresh_mem := ?_
      enc_pos := fun e round h =>
        hvalid.enc_pos e round (by simpa only [Transcript.setKeypair_enc] using h)
      enc_fresh := fun e round h => T.setKeypair_preserves t keys hempty _ _
        (hvalid.enc_fresh e round (by simpa only [Transcript.setKeypair_enc] using h))
      enc_inputs := ?_ }
  · intro e old hepos hold
    by_cases he : e = t
    · subst e
      simp only [Transcript.setKeypair, Function.update_self, Option.some.injEq] at hold
      subst old
      exact hkeys
    · simp only [Transcript.setKeypair, Function.update_of_ne he] at hold
      exact hvalid.fresh_mem e old hepos hold
  · intro e round hold
    rw [Transcript.setKeypair_enc] at hold
    obtain ⟨peer, hp, he, hd⟩ := hvalid.enc_inputs e round hold
    exact ⟨peer, by rw [T.setKeypair_updatedPair t e keys hne]; exact hp, he, hd⟩

/-- Filling an encapsulation slot with a supported round preserves transcript validity. -/
theorem Transcript.Valid.setEnc
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (t : ℤ) (round : RKEMScheme.ChainRound EK DK CT K)
    (ht : 0 < t) (hempty : (T t).enc = none)
    (hfresh : (T (t + 1)).keypair = some round.fresh)
    (peer : EK × DK) (hpeer : T.updatedPair t = some peer)
    (henc : (round.ciphertext, round.senderKey, round.updated.2) ∈
      support ((responder t).encaps rkem ik.1 peer.1 round.fresh.2))
    (hdec : (responder t).peer.decaps rkem hDet
      ik.1 peer.2 round.ciphertext round.fresh.1 = (round.receiverKey, round.updated.1)) :
    (T.setEnc t round).Valid rkem hDet ik := by
  refine
    { bootstrap := by rw [Transcript.setEnc_keypair]; exact hvalid.bootstrap
      fresh_mem := fun e keys he h =>
        hvalid.fresh_mem e keys he (by simpa only [Transcript.setEnc_keypair] using h)
      enc_pos := ?_
      enc_fresh := ?_
      enc_inputs := ?_ }
  · intro e r hr
    by_cases he : e = t
    · omega
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      exact hvalid.enc_pos e r hr
  · intro e r hr
    rw [Transcript.setEnc_keypair]
    by_cases he : e = t
    · subst e
      simp only [Transcript.setEnc, Function.update_self, Option.some.injEq] at hr
      subst r
      exact hfresh
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      exact hvalid.enc_fresh e r hr
  · intro e r hr
    by_cases he : e = t
    · subst e
      simp only [Transcript.setEnc, Function.update_self, Option.some.injEq] at hr
      subst r
      exact ⟨peer, by rw [T.setEnc_updatedPair_of_ne t t round (by omega)]; exact hpeer, henc, hdec⟩
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      obtain ⟨p, hp, hc, hd⟩ := hvalid.enc_inputs e r hr
      have hnext : e ≠ t + 1 := by
        intro heq
        have hne : t + 1 ≠ 1 := by omega
        simp [heq, Transcript.updatedPair, hne, hempty] at hp
      exact ⟨p, by rw [T.setEnc_updatedPair_of_ne t e round hnext]; exact hp, hc, hd⟩

end oppRkemCKA
