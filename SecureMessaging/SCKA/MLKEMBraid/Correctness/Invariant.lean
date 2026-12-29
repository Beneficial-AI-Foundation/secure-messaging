/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Correctness.EpochSafety.StatePair

/-!
# The transcript invariant of the Braid correctness game

An `EpochTranscript` records the key pair and the first-stage encapsulation sampled in an epoch.
`TranscriptInv D T s` states that `s` has a true correctness flag, satisfies the control and
state-pair invariants, and agrees with the transcript `T`: the party states and recorded messages
carry the recorded samples, the output keys are the transcript keys, and the encapsulations of
completed epochs satisfy the condition `D`. `TranscriptConsistent` is `TranscriptInv` with `D`
stating that decapsulation gives the transcript key, and `CorrectnessInv s` states that the
correctness flag is false or that `s` is consistent with some transcript.
-/

@[expose] public section

open OracleSpec OracleComp
open ErasureCodePayload.Streaming
open SCKAScheme.sckaCorrectnessSpec

namespace Braid

variable {P : Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)

/-- The key pair and the first-stage encapsulation sampled in one epoch. -/
structure EpochTranscript (P : Parameters ProbComp) where
  /-- The key pair sampled in this epoch, if any. -/
  keypair : Option (P.PK × P.SK)
  /-- The first-stage encapsulation of this epoch, if any: the encapsulation state, the first
  ciphertext and the KEM key. -/
  encaps1 : Option (P.inc.St × P.inc.C₁ × P.K)

/-- The authenticator state after epoch `e` of the transcript. It starts from `auth.init ik 1`
and is updated with the epoch key of every epoch that has an encapsulation. -/
def transcriptAuth (ik : InitKey) (T : ℕ → EpochTranscript P) : ℕ → AuthState
  | 0 => auth.init ik 1
  | e + 1 =>
      match (T (e + 1)).encaps1 with
      | none => transcriptAuth ik T e
      | some (_, _, key) => auth.update (transcriptAuth ik T e) (e + 1) (P.kdfOK key (e + 1))

/-- Transcripts with the same encapsulation records through epoch `n` have the same
authenticator state after that epoch. -/
theorem transcriptAuth_congr {ik : InitKey} {T T' : ℕ → EpochTranscript P} (n : ℕ)
    (h : ∀ i, i ≤ n → (T' i).encaps1 = (T i).encaps1) :
    transcriptAuth auth ik T' n = transcriptAuth auth ik T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hprev := ih fun i hi => h i (Nat.le_succ_of_le hi)
      rw [transcriptAuth, transcriptAuth, h (n + 1) le_rfl]
      cases (T (n + 1)).encaps1 <;> simp only [hprev]

/-- A party's state agrees with the transcript. Its authenticator is the transcript authenticator,
its keys and ciphertexts are the samples recorded for its epoch, its encoders encode the payloads
of that epoch, and its decoders received only chunks of them (`StreamDecoder.Received`). -/
def LocalPayloadInv (ik : InitKey) (T : ℕ → EpochTranscript P) (st : State P AuthState) : Prop :=
  let encOK := fun {M : Type} (ecp : ErasureCodePayload M P.Sym)
      (payload : M) (enc : EncoderState M P.Sym) =>
      enc.ecp = ecp ∧ enc.payload = payload
  let decOK := fun {M : Type} (sd : StreamDecoder M P.Sym) (ecp : ErasureCodePayload M P.Sym)
      (payload : M) (dec : sd.D) =>
      sd.Received ecp payload dec
  match st with
  | .keysUnsampled e a =>
      a = transcriptAuth auth ik T (e - 1) ∧
        (T e).keypair = none ∧ (T e).encaps1 = none
  | .keysSampled e a sk vec enc =>
      a = transcriptAuth auth ik T (e - 1) ∧
        ∃ pk, (T e).keypair = some (pk, sk) ∧
          vec = P.inc.toVector pk ∧
          encOK P.ecpHdr
            (P.inc.toHeader pk,
              auth.macHeader (transcriptAuth auth ik T (e - 1)) e (P.inc.toHeader pk)) enc
  | .headerSent e a sk dec enc =>
      a = transcriptAuth auth ik T (e - 1) ∧
        ∃ pk encapsState ct1 key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          decOK P.decCt1 P.ecpCt1 ct1 dec ∧ encOK P.ecpEk (P.inc.toVector pk) enc
  | .ct1Received e a sk ct1 enc =>
      a = transcriptAuth auth ik T (e - 1) ∧
        ∃ pk encapsState key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          encOK P.ecpEk (P.inc.toVector pk) enc
  | .ekSentCt1Received e a sk ct1 dec =>
      a = transcriptAuth auth ik T (e - 1) ∧
        ∃ pk encapsState key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          let ct2 := P.hEnc2.encaps2Det encapsState (P.inc.toHeader pk) (P.inc.toVector pk)
          decOK P.decCt2 P.ecpCt2
            (ct2, auth.macCiphertext (transcriptAuth auth ik T e) e (ct1, ct2)) dec
  | .noHeaderReceived e a dec =>
      a = transcriptAuth auth ik T (e - 1) ∧
        match (T e).keypair with
        | none => dec = P.decHdr.empty
        | some (pk, _) => decOK P.decHdr P.ecpHdr
            (P.inc.toHeader pk,
              auth.macHeader (transcriptAuth auth ik T (e - 1)) e (P.inc.toHeader pk)) dec
  | .headerReceived e a hdr dec =>
      a = transcriptAuth auth ik T (e - 1) ∧
        (T e).encaps1 = none ∧
        ∃ pk sk, (T e).keypair = some (pk, sk) ∧
          hdr = P.inc.toHeader pk ∧ dec = P.decEk.empty
  | .ct1Sampled e a hdr encapsState ct1 enc dec =>
      a = transcriptAuth auth ik T e ∧
        ∃ pk sk key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          hdr = P.inc.toHeader pk ∧
          encOK P.ecpCt1 ct1 enc ∧ decOK P.decEk P.ecpEk (P.inc.toVector pk) dec
  | .ekReceivedCt1Sampled e a encapsState ct1 hdr vec enc =>
      a = transcriptAuth auth ik T e ∧
        ∃ pk sk key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          hdr = P.inc.toHeader pk ∧
          vec = P.inc.toVector pk ∧ encOK P.ecpCt1 ct1 enc
  | .ct1Acknowledged e a hdr encapsState ct1 dec =>
      a = transcriptAuth auth ik T e ∧
        ∃ pk sk key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          hdr = P.inc.toHeader pk ∧ decOK P.decEk P.ecpEk (P.inc.toVector pk) dec
  | .ct2Sampled e a enc =>
      a = transcriptAuth auth ik T e ∧
        ∃ pk sk encapsState ct1 key, (T e).keypair = some (pk, sk) ∧
          (T e).encaps1 = some (encapsState, ct1, key) ∧
          let ct2 := P.hEnc2.encaps2Det encapsState (P.inc.toHeader pk) (P.inc.toVector pk)
          encOK P.ecpCt2 (ct2, auth.macCiphertext (transcriptAuth auth ik T e) e (ct1, ct2)) enc

/-- A recorded message carries a chunk of the payload named by its type, computed from the
transcript of its epoch. A message of type `none` carries no data. -/
def MessagePayloadInv (ik : InitKey) (T : ℕ → EpochTranscript P) (msg : Message P.Sym) : Prop :=
  match msg.type with
  | .none => msg.data = none
  | .hdr =>
      ∃ pk sk i, (T msg.epoch).keypair = some (pk, sk) ∧
        msg.data = some (P.ecpHdr.encode
          (P.inc.toHeader pk,
            auth.macHeader (transcriptAuth auth ik T (msg.epoch - 1)) msg.epoch
              (P.inc.toHeader pk)) i)
  | .ek | .ekCt1Ack =>
      ∃ pk sk i, (T msg.epoch).keypair = some (pk, sk) ∧
        msg.data = some (P.ecpEk.encode (P.inc.toVector pk) i)
  | .ct1 =>
      ∃ encapsState ct1 key i, (T msg.epoch).encaps1 = some (encapsState, ct1, key) ∧
        msg.data = some (P.ecpCt1.encode ct1 i)
  | .ct2 =>
      ∃ pk sk encapsState ct1 key i, (T msg.epoch).keypair = some (pk, sk) ∧
        (T msg.epoch).encaps1 = some (encapsState, ct1, key) ∧
        let ct2 := P.hEnc2.encaps2Det encapsState (P.inc.toHeader pk) (P.inc.toVector pk)
        msg.data = some (P.ecpCt2.encode
          (ct2, auth.macCiphertext (transcriptAuth auth ik T msg.epoch) msg.epoch (ct1, ct2)) i)
  | .ct1Ack => False

/-- Payload consistency transfers between transcripts preserving the message's recorded samples and
the relevant authenticator states. -/
theorem MessagePayloadInv.transport {ik : InitKey} {T T' : ℕ → EpochTranscript P}
    {msg : Message P.Sym} (h : MessagePayloadInv auth ik T msg)
    (hkeypair : ∀ kp, (T msg.epoch).keypair = some kp →
      (T' msg.epoch).keypair = some kp)
    (hencaps : ∀ c, (T msg.epoch).encaps1 = some c →
      (T' msg.epoch).encaps1 = some c)
    (hprev : transcriptAuth auth ik T' (msg.epoch - 1) =
      transcriptAuth auth ik T (msg.epoch - 1))
    (hcurrent : ∀ c, (T msg.epoch).encaps1 = some c →
      transcriptAuth auth ik T' msg.epoch = transcriptAuth auth ik T msg.epoch) :
    MessagePayloadInv auth ik T' msg := by
  cases htype : msg.type <;> simp only [MessagePayloadInv, htype] at h ⊢
  case none => exact h
  case hdr =>
    obtain ⟨pk, sk, i, hk, hd⟩ := h
    exact ⟨pk, sk, i, hkeypair _ hk, by rw [hprev]; exact hd⟩
  case ek =>
    obtain ⟨pk, sk, i, hk, hd⟩ := h
    exact ⟨pk, sk, i, hkeypair _ hk, hd⟩
  case ekCt1Ack =>
    obtain ⟨pk, sk, i, hk, hd⟩ := h
    exact ⟨pk, sk, i, hkeypair _ hk, hd⟩
  case ct1 =>
    obtain ⟨es, ct1, key, i, hc, hd⟩ := h
    exact ⟨es, ct1, key, i, hencaps _ hc, hd⟩
  case ct2 =>
    obtain ⟨pk, sk, es, ct1, key, i, hk, hc, hd⟩ := h
    exact ⟨pk, sk, es, ct1, key, i, hkeypair _ hk, hencaps _ hc,
      by rw [hcurrent _ hc]; exact hd⟩

/-- The epoch-`e` key derived by decapsulating, with the key pair `(pk, sk)`, the ciphertext of
the staged encapsulation `(encapsState, ct1)`, or `none` if decapsulation fails. -/
def decapsEpochKey (e : ℕ) (pk : P.PK) (sk : P.SK) (encapsState : P.inc.St) (ct1 : P.inc.C₁) :
    Option P.EpochKey :=
  (P.hDet.decapsDet sk (P.inc.splitC.symm (ct1,
    P.hEnc2.encaps2Det encapsState (P.inc.toHeader pk) (P.inc.toVector pk)))).map
      (fun k => P.kdfOK k e)

/-- The game state agrees with the transcript's samples, payloads, messages and keys, with a true
correctness flag and the control and pair invariants. Each recorded encapsulation of an epoch that
its generator has completed satisfies `D`. -/
structure TranscriptInv (D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop) (ik : InitKey)
    (T : ℕ → EpochTranscript P) (s : GameState P AuthState) : Prop where
  /-- The correctness flag is true. -/
  correct : s.correct = true
  /-- The control invariant holds. -/
  control : ControlInv s
  /-- The state-pair invariant holds. -/
  statePair : StatePairInv s
  /-- Epoch `0` has no key pair. -/
  keypair_zero : (T 0).keypair = none
  /-- Epoch `0` has no encapsulation. -/
  encaps_zero : (T 0).encaps1 = none
  /-- A recorded key pair belongs to a positive epoch its generator has reached. -/
  keypair : ∀ e pk sk, (T e).keypair = some (pk, sk) →
    0 < e ∧ e ≤ (if e % 2 = 1 then s.stA else s.stB).epoch
  /-- A recorded encapsulation belongs to a positive epoch its encapsulator has completed. The
  epoch has a recorded key pair, and once the generator completes the epoch, the record satisfies
  `D`. -/
  encaps : ∀ e encapsState ct1 key,
    (T e).encaps1 = some (encapsState, ct1, key) →
    0 < e ∧
      e ≤ (if e % 2 = 1 then s.stB else s.stA).completedEpoch ∧
      ∃ pk sk, (T e).keypair = some (pk, sk) ∧
        (e ≤ (if e % 2 = 1 then s.stA else s.stB).completedEpoch → D e pk sk encapsState ct1 key)
  /-- A's state agrees with the transcript. -/
  localA : LocalPayloadInv auth ik T s.stA
  /-- B's state agrees with the transcript. -/
  localB : LocalPayloadInv auth ik T s.stB
  /-- Every recorded message agrees with the transcript. -/
  messages : ∀ (party : Bool) n msg tsnd,
    (if party then s.msgA else s.msgB) n = some (msg, tsnd) →
      MessagePayloadInv auth ik T msg
  /-- Each party's output keys are the transcript keys of its completed epochs. -/
  keys : ∀ (party : Bool) e,
    (if party then s.keyA else s.keyB) e =
      if 0 < e ∧ e ≤ (if party then s.stA else s.stB).completedEpoch then
        (T e).encaps1.map (fun (_, _, key) => P.kdfOK key e)
      else none

/-- The game state agrees with the transcript's samples, payloads, messages, keys and
completed-epoch decapsulation, with a true correctness flag and the control and pair invariants. -/
abbrev TranscriptConsistent (ik : InitKey) (T : ℕ → EpochTranscript P)
    (s : GameState P AuthState) : Prop :=
  TranscriptInv auth (fun e pk sk encapsState ct1 key =>
    decapsEpochKey e pk sk encapsState ct1 = some (P.kdfOK key e)) ik T s

variable {D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop}

/-- The state of either party agrees with the transcript. -/
theorem TranscriptInv.local {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s) (party : Bool) :
    LocalPayloadInv auth ik T (s.stateAt party) := by
  cases party; exacts [hT.localB, hT.localA]

variable {auth} in
/-- `TranscriptInv D` reads neither the exposed nor the challenged epochs. -/
theorem TranscriptInv.setFlags {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (h : TranscriptInv auth D ik T s) (X Y : Finset ℕ) :
    TranscriptInv auth D ik T { s with exposed := X, challenged := Y } :=
  ⟨h.correct, h.control.setFlags s.correct X Y, h.statePair, h.keypair_zero, h.encaps_zero,
    h.keypair, h.encaps, h.localA, h.localB, h.messages, h.keys⟩

/-- Either the correctness flag is already false, or some transcript is consistent with the game
state. -/
def CorrectnessInv (ik : InitKey) (s : GameState P AuthState) : Prop :=
  s.correct = false ∨ ∃ T : ℕ → EpochTranscript P, TranscriptConsistent auth ik T s

/-- For every `D`, the initial game state satisfies `TranscriptInv D` for the empty transcript. -/
theorem transcriptInv_initGameState (ik : InitKey) :
    TranscriptInv auth D ik (fun _ => { keypair := none, encaps1 := none })
      (SCKAScheme.initGameState (initA P auth ik) (initB P auth ik)) := by
  have hControl : ControlInv
      (SCKAScheme.initGameState (I := P.EpochKey) (Rho := Message P.Sym)
        (initA P auth ik) (initB P auth ik)) := by
    refine ⟨epochKnowledgeInv_initGameState auth ik,
      recordedReportInv_initGameState (initA P auth ik) (initB P auth ik), ?_, ?_, ?_⟩
    · simp only [SCKAScheme.initGameState, initA, State.epoch, tsub_self, Std.le_refl]
    · simp only [SCKAScheme.initGameState, initB, State.epoch, tsub_self, Std.le_refl]
    · intro party
      cases party <;>
        simp only [PartyControl, State.controlPosition, GameState.stateAt, Bool.false_eq_true,
            ↓reduceIte, SCKAScheme.initGameState, initA, initB, State.epoch, Nat.mod_succ,
            one_ne_zero, decide_false, Bool.not_false, Nat.reduceAdd, OfNat.one_ne_ofNat,
            ControlPosition.mk.injEq, OfNat.zero_ne_ofNat, and_false, imp_self,
            GameState.messagesAt, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_self,
            decide_true, Bool.not_true, Bool.true_eq_false]
  refine ⟨rfl, hControl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [StatePairInv, PairInv, State.epoch, SCKAScheme.initGameState, initA, initB,
      State.controlPosition, AllowedStatePair, imp_self, Nat.reduceAdd, OfNat.one_ne_ofNat,
      ControlPosition.mk.injEq, Bool.true_eq_false, OfNat.zero_ne_ofNat, and_self, and_true,
      Bool.false_eq_true, and_false]
  · simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true]
  · simp only [reduceCtorEq, false_and, exists_false, and_false, imp_self, implies_true]
  · simp only [LocalPayloadInv, SCKAScheme.initGameState, initA, tsub_self, transcriptAuth,
      and_self]
  · simp only [LocalPayloadInv, SCKAScheme.initGameState, initB, tsub_self, transcriptAuth,
      and_self]
  · simp only [SCKAScheme.initGameState, ite_self, reduceCtorEq, IsEmpty.forall_iff, implies_true]
  · intro party e
    cases party <;>
      simp only [Bool.false_eq_true, ↓reduceIte, SCKAScheme.initGameState, initA, initB,
          State.completedEpoch, State.epoch, tsub_self, nonpos_iff_eq_zero, Option.map_none,
          ite_self]

/-- The initial game state is consistent with the empty transcript. -/
theorem transcriptConsistent_initGameState (ik : InitKey) :
    TranscriptConsistent auth ik (fun _ => { keypair := none, encaps1 := none })
      (SCKAScheme.initGameState (initA P auth ik) (initB P auth ik)) :=
  transcriptInv_initGameState auth ik

/-! ### The peer of a sampling party -/

/-- The peer of a key generator in `keysUnsampled` waits for the header of the same epoch. -/
theorem PairInv.peer_of_keysUnsampled {st peer : State P AuthState}
    (h : PairInv st peer) (h' : PairInv peer st)
    (hpos : 0 < st.epoch) (hposP : 0 < peer.epoch)
    (hcross : st.epoch ≤ peer.completedEpoch + 1) (hcrossP : peer.epoch ≤ st.completedEpoch + 1)
    {e : ℕ} {a : AuthState} (hst : st = .keysUnsampled e a) :
    ∃ b dec, peer = .noHeaderReceived e b dec := by
  subst hst
  cases peer <;>
    simp only [State.epoch, PairInv, State.controlPosition, AllowedStatePair, imp_false,
        not_true_eq_false, ControlPosition.mk.injEq, Bool.true_eq_false, OfNat.zero_ne_ofNat,
        and_self, and_true, State.completedEpoch, reduceCtorEq, exists_false, one_ne_zero,
        OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, imp_self, implies_true, true_and,
        Bool.false_eq_true, and_false, State.noHeaderReceived.injEq, exists_and_left,
        ↓existsAndEq] at * <;>
    omega

/-- The peer of an encapsulator in `headerReceived` holds the key pair of the same epoch. -/
theorem PairInv.peer_of_headerReceived {st peer : State P AuthState}
    (h : PairInv st peer) (h' : PairInv peer st)
    (hpos : 0 < st.epoch) (hposP : 0 < peer.epoch)
    (hcross : st.epoch ≤ peer.completedEpoch + 1) (hcrossP : peer.epoch ≤ st.completedEpoch + 1)
    (hroles : st.epoch = peer.epoch →
      st.controlPosition.isGenerator = (!peer.controlPosition.isGenerator))
    {e : ℕ} {a : AuthState} {hdr : P.inc.PKheader} {dec : P.decEk.D}
    (hst : st = .headerReceived e a hdr dec) :
    ∃ b sk vec enc, peer = .keysSampled e b sk vec enc := by
  subst hst
  cases peer <;>
    simp only [State.epoch, PairInv, State.controlPosition, Bool.false_eq_true, AllowedStatePair,
        imp_self, implies_true, ControlPosition.mk.injEq, OfNat.one_ne_ofNat, and_false,
        Bool.true_eq_false, and_true, and_self, imp_false, true_and, not_true_eq_false,
        OfNat.zero_ne_ofNat, one_ne_zero, State.completedEpoch, Bool.not_true, reduceCtorEq,
        exists_false, State.keysSampled.injEq, exists_and_left, ↓existsAndEq, OfNat.ofNat_ne_zero,
        Nat.reduceEqDiff, Bool.not_false] at * <;>
    omega

/-- Under `TranscriptInv D`, the states `st` of `party` and `peer` of its peer satisfy `PairInv` in
both directions, have positive epochs, each have an epoch at most the other's completed epoch plus
one, and have opposite roles at equal epochs. -/
theorem TranscriptInv.pairBounds {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s) (party : Bool) :
    let st := s.stateAt party
    let peer := s.stateAt (!party)
    PairInv st peer ∧ PairInv peer st ∧ 0 < st.epoch ∧ 0 < peer.epoch ∧
      st.epoch ≤ peer.completedEpoch + 1 ∧ peer.epoch ≤ st.completedEpoch + 1 ∧
      (st.epoch = peer.epoch →
        st.controlPosition.isGenerator = (!peer.controlPosition.isGenerator)) := by
  have hE := hT.control.epochKnowledge
  refine ⟨hT.statePair.pair party, by simpa only [Bool.not_not] using hT.statePair.pair (!party),
    hE.keyPrefix.pos party, hE.keyPrefix.pos (!party), hE.epoch_le party,
    by simpa only [Bool.not_not] using hE.epoch_le (!party), ?_⟩
  cases party
  · intro heq
    simpa only [GameState.stateAt, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_not] using (congrArg Bool.not (roles_opposite hT.control heq.symm)).symm
  · exact roles_opposite hT.control

/-- When a party is about to sample its key pair, its peer is waiting for the header of the same
epoch. -/
theorem peer_noHeaderReceived_of_keysUnsampled {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (party : Bool) {e : ℕ} {a : AuthState}
    (hst : s.stateAt party = .keysUnsampled e a) :
    ∃ b dec, s.stateAt (!party) = .noHeaderReceived e b dec := by
  obtain ⟨h, h', hpos, hposP, hcross, hcrossP, -⟩ := hT.pairBounds auth party
  exact PairInv.peer_of_keysUnsampled h h' hpos hposP hcross hcrossP hst

/-- When a party is about to encapsulate against a received header, the epoch has a recorded key
pair, the header is that key pair's header, and the peer holds its secret key and vector. -/
theorem peer_keysSampled_of_headerReceived {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (party : Bool) {e : ℕ} {a : AuthState} {hdr : P.inc.PKheader}
    {dec : P.decEk.D}
    (hst : s.stateAt party = .headerReceived e a hdr dec) :
    ∃ pk sk b enc,
      (T e).keypair = some (pk, sk) ∧
      s.stateAt (!party) = .keysSampled e b sk (P.inc.toVector pk) enc ∧
      hdr = P.inc.toHeader pk := by
  obtain ⟨h, h', hpos, hposP, hcross, hcrossP, hroles⟩ := hT.pairBounds auth party
  obtain ⟨b, sk', vec, enc, hpeer⟩ :=
    PairInv.peer_of_headerReceived h h' hpos hposP hcross hcrossP hroles hst
  have hLs := hT.local auth party
  have hLp := hT.local auth (!party)
  rw [hst] at hLs
  rw [hpeer] at hLp
  obtain ⟨-, -, pk, sk, hkp, hhdr, -⟩ := hLs
  obtain ⟨-, pk', hkp', hvec, -⟩ := hLp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hkp.symm.trans hkp'))
  exact ⟨pk, sk, b, enc, hkp, by rw [hpeer, hvec], hhdr⟩

/-! ### `TranscriptInv D` for states that agree on the relevant fields -/

/-- Let `s` satisfy `TranscriptInv D` for `T`. If `s'` has a true correctness flag, satisfies
`ControlInv` and `StatePairInv`, has the epochs, completed epochs and keys of `s`, and its party
states and recorded messages agree with `T`, then `s'` satisfies `TranscriptInv D` for `T`. -/
theorem TranscriptInv.of_party {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s s' : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (hc : s'.correct = true) (hC : ControlInv s') (hP : StatePairInv s')
    (he : ∀ party, (s'.stateAt party).epoch = (s.stateAt party).epoch)
    (hcomp : ∀ party, (s'.stateAt party).completedEpoch = (s.stateAt party).completedEpoch)
    (hLocal : ∀ party, LocalPayloadInv auth ik T (s'.stateAt party))
    (hMessages : ∀ party n msg tsnd, s'.messagesAt party n = some (msg, tsnd) →
      MessagePayloadInv auth ik T msg)
    (hKeys : ∀ party, s'.keysAt party = s.keysAt party) :
    TranscriptInv auth D ik T s' := by
  refine ⟨hc, hC, hP, hT.keypair_zero, hT.encaps_zero, ?_, ?_,
    hLocal true, hLocal false, hMessages, ?_⟩
  · intro e pk sk hk
    obtain ⟨hpos, hle⟩ := hT.keypair e pk sk hk
    refine ⟨hpos, ?_⟩
    rw [← GameState.stateAt_generator, he, GameState.stateAt_generator]
    exact hle
  · intro e es ct1 key hc'
    obtain ⟨hpos, hle, pk, sk, hkp, hdec⟩ := hT.encaps e es ct1 key hc'
    refine ⟨hpos, ?_, pk, sk, hkp, fun h => hdec ?_⟩
    · rw [← GameState.stateAt_encapsulator, hcomp, GameState.stateAt_encapsulator]
      exact hle
    · rw [← GameState.stateAt_generator, ← hcomp, GameState.stateAt_generator]
      exact h
  · intro party e
    change s'.keysAt party e =
      if 0 < e ∧ e ≤ (s'.stateAt party).completedEpoch then
        (T e).encaps1.map (fun (_, _, key) => P.kdfOK key e) else none
    rw [hKeys, hcomp]
    exact hT.keys party e

/-- Replacing the messages sent by `party` with a table `msgs` keeps `TranscriptInv D` for `T`,
provided every entry of `msgs` has the epoch bounds, stored report, control condition and payload
invariant of a recorded entry. -/
theorem TranscriptInv.setMessages {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s) (party : Bool)
    (msgs : ℕ → Option (Message P.Sym × ℕ))
    (hmsgs : ∀ n msg tsnd, msgs n = some (msg, tsnd) →
      (msg.epoch ≤ (s.stateAt party).completedEpoch + 1 ∧
        msg.epoch ≤ (s.stateAt (!party)).completedEpoch + 1 ∧
        (msg.type = .ct2 → msg.epoch ≤ (s.stateAt party).completedEpoch)) ∧
      tsnd = msg.epoch - 1 ∧ MessageControl party (s.stateAt party) msg ∧
      MessagePayloadInv auth ik T msg) :
    TranscriptInv auth D ik T (s.setMessages party msgs) := by
  have hEK := hT.control.epochKnowledge
  have hRR := hT.control.recordedReport
  have hall : ∀ who n msg tsnd,
      (s.setMessages party msgs).messagesAt who n = some (msg, tsnd) →
      (msg.epoch ≤ (s.stateAt who).completedEpoch + 1 ∧
        msg.epoch ≤ (s.stateAt (!who)).completedEpoch + 1 ∧
        (msg.type = .ct2 → msg.epoch ≤ (s.stateAt who).completedEpoch)) ∧
      tsnd = msg.epoch - 1 ∧ MessageControl who (s.stateAt who) msg ∧
      MessagePayloadInv auth ik T msg := by
    intro who n msg tsnd h
    rw [messagesAt_setMessages] at h
    by_cases hw : who = party
    · subst hw
      exact hmsgs n msg tsnd (by simpa only [↓reduceIte] using h)
    · rw [ite_eq_right hw] at h
      exact ⟨hEK.msgs who n msg tsnd h, hRR.report who n msg tsnd h,
        (hT.control.roles who).2.2 n msg tsnd h, hT.messages who n msg tsnd h⟩
  exact { hT with
    control := { hT.control with
      epochKnowledge := { hEK with
        keyPrefix := ⟨hEK.keyPrefix.posA, hEK.keyPrefix.posB, hEK.keyPrefix.prefixA,
          hEK.keyPrefix.prefixB⟩
        msgA := fun n msg tsnd h => (hall true n msg tsnd h).1
        msgB := fun n msg tsnd h => (hall false n msg tsnd h).1 }
      recordedReport := { hRR with
        msgA := fun n msg tsnd h => (hall true n msg tsnd h).2.1
        msgB := fun n msg tsnd h => (hall false n msg tsnd h).2.1 }
      roles := fun who =>
        ⟨(hT.control.roles who).1, (hT.control.roles who).2.1,
          fun n msg tsnd h => (hall who n msg tsnd h).2.2.1⟩ }
    messages := fun who n msg tsnd h => (hall who n msg tsnd h).2.2.2 }

/-! ### Relabelling a recorded vector chunk -/

/-- If a property of recorded messages holds for a new entry and for every entry of a message
table, it holds for every entry of the table updated with the new entry. -/
private theorem forall_update_record {f : ℕ → Option (Message P.Sym × ℕ)} {n : ℕ}
    {e : Message P.Sym × ℕ} {Q : Message P.Sym → ℕ → Prop}
    (hold : ∀ k m t, f k = some (m, t) → Q m t) (hnew : Q e.1 e.2) :
    ∀ k m t, Function.update f n (some e) k = some (m, t) → Q m t :=
  (Function.forall_update_iff f (fun _ entry => ∀ m t, entry = some (m, t) → Q m t)).2
    ⟨fun m t h => by obtain rfl := Option.some.inj h; exact hnew, fun k _ => hold k⟩

/-- Under `TranscriptInv D`, the sender of a plain vector chunk recorded at the epoch of a receiver
in `ct1Acknowledged` is in `ct1Received` at that epoch, so it may send an acknowledging chunk. -/
theorem TranscriptInv.messageControl_ekCt1Ack {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (party : Bool) {n e : ℕ} {a : AuthState} {hdr : P.inc.PKheader} {es : P.inc.St}
    {ct1 : P.inc.C₁} {dec : P.decEk.D} {chunk : ℕ × P.Sym} {tsnd : ℕ}
    (hst : s.stateAt party = .ct1Acknowledged e a hdr es ct1 dec)
    (hmsg : s.messagesAt (!party) n = some (⟨e, .ek, some chunk⟩, tsnd)) :
    MessageControl (!party) (s.stateAt (!party)) ⟨e, .ekCt1Ack, some chunk⟩ := by
  obtain ⟨-, hle, -, hown⟩ := (hT.control.roles (!party)).2.2 n _ tsnd hmsg
  obtain ⟨h, h', -, -, -, hcrossP, hroles⟩ := hT.pairBounds auth party
  rw [hst] at h h' hcrossP hroles
  refine ⟨rfl, hle, fun hep => ?_, by simpa only [MessageOwner, Bool.not_eq_eq_eq_not] using hown⟩
  simp only at hle hep
  generalize s.stateAt (!party) = peer at h h' hcrossP hroles hle hep
  cases peer <;>
    simp_all only [State.epoch, PairInv, State.controlPosition, Bool.false_eq_true,
        AllowedStatePair, implies_true, Nat.left_eq_add, one_ne_zero,
        ControlPosition.mk.injEq, Nat.reduceEqDiff, and_false, Bool.true_eq_false, and_self,
        imp_false, not_true_eq_false, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, and_true,
        OfNat.one_ne_ofNat, State.completedEpoch, le_add_iff_nonneg_right, zero_le, Bool.not_true,
        Std.le_refl, MessageType.sendStep, Bool.not_false]

/-- Changing the type of a recorded vector chunk to `ek` or `ekCt1Ack` keeps `TranscriptInv D`,
provided the sender's state allows the new type. -/
theorem TranscriptInv.retype {ik : InitKey} {T : ℕ → EpochTranscript P}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s) (party : Bool) (n : ℕ)
    {msg : Message P.Sym} {tsnd : ℕ} (hmsg : s.messagesAt party n = some (msg, tsnd))
    (hty : msg.type = .ek ∨ msg.type = .ekCt1Ack) (ty : MessageType)
    (hty' : ty = .ek ∨ ty = .ekCt1Ack)
    (hctl : MessageControl party (s.stateAt party) { msg with type := ty }) :
    TranscriptInv auth D ik T
      (s.setMessages party
        (Function.update (s.messagesAt party) n (some ({ msg with type := ty }, tsnd)))) := by
  have hpay : MessagePayloadInv auth ik T { msg with type := ty } := by
    have h := hT.messages party n msg tsnd hmsg
    rcases hty with h1 | h1 <;> rcases hty' with rfl | rfl <;>
      simpa only [MessagePayloadInv, h1] using h
  have hEK := hT.control.epochKnowledge
  have hRR := hT.control.recordedReport
  have hbound := hEK.msgs party n msg tsnd hmsg
  have hct2 : ty ≠ .ct2 := by rcases hty' with rfl | rfl <;> simp only [ne_eq, reduceCtorEq,
      not_false_eq_true]
  refine hT.setMessages auth party _ ?_
  refine forall_update_record ?_ ?_
  · intro k m t hk
    exact ⟨hEK.msgs party k m t hk, hRR.report party k m t hk,
      (hT.control.roles party).2.2 k m t hk, hT.messages party k m t hk⟩
  · exact ⟨⟨hbound.1, hbound.2.1, fun h => absurd h hct2⟩, hRR.report party n msg tsnd hmsg, hctl,
      hpay⟩

/-- The invariant for `D` gives the invariant for `D'` if `D` implies `D'` on the recorded key
pairs and encapsulations. -/
theorem TranscriptInv.mono {ik : InitKey} {T : ℕ → EpochTranscript P} {s : GameState P AuthState}
    (hT : TranscriptInv auth D ik T s) (D' : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop)
    (hD : ∀ e pk sk es ct1 key, (T e).keypair = some (pk, sk) →
      (T e).encaps1 = some (es, ct1, key) → D e pk sk es ct1 key → D' e pk sk es ct1 key) :
    TranscriptInv auth D' ik T s :=
  { hT with
    encaps := fun e es ct1 key hc => by
      obtain ⟨h0, hle, pk, sk, hkp, hdec⟩ := hT.encaps e es ct1 key hc
      exact ⟨h0, hle, pk, sk, hkp, fun h => hD e pk sk es ct1 key hkp hc (hdec h)⟩ }

end Braid
