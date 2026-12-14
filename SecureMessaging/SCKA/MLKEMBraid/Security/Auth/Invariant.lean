/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Basic

/-!
# The invariant of the authenticated Braid proof games

This module defines the invariant `Inv auth` on the game states of the authenticated Braid proof
games, and proves that the correctness queries of Braid over ideal operations (`Auth.Basic`)
preserve it.

A game state `s` is *sample-consistent* if it satisfies the transcript invariant
`Braid.TranscriptInv` for some initial key and some transcript, with trivial decapsulation clause.
The invariant `Inv auth s` adds that the send counters of the parties bound their epochs
(`SendCountInv`).

**Main results.** Assume that the stream decoders are sound.

- *Preservation.* If the operations `ops` return only possible outputs of the operations of `P`
  (`OpsPossible`), every correctness query of `schemeWith auth (idealOps ops s) sampleInitKey`
  preserves `Inv auth` (`idealCorrectness_preserves_at`).
- *Ideal receive.* If the second-stage encapsulation of `ops` is that of `P`, then from a
  sample-consistent state `s`, the receive over `idealOps ops s` accepts every message recorded by
  the peer and outputs no key other than the key recorded by the peer (`recvWith_ideal_outcome`).
- *Epoch bound.* Under `Inv auth s`, every epoch `t` with a recorded key satisfies
  `0 < t ≤ s.nA + s.nB` (`Inv.keys_le_sends`).

`Auth.Ideal` uses these results to compare the real game with the ideal game and to identify the
last hybrid.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming

namespace Braid.Auth.Proof

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
  (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)

/-! ### The invariant -/

/-- The send-count invariant: the send counter of each party is at least `epoch - 1 + sentInEpoch`
of its state; `sentInEpoch` is `1` if it has sent in its epoch and `0` otherwise. -/
def SendCountInv (s : GameState P AuthState) : Prop :=
  ∀ party, (s.stateAt party).epoch - 1 + (s.stateAt party).sentInEpoch ≤ s.countAt party

/-- The invariant of the proof games: `s` satisfies the transcript invariant for some initial key
and transcript, together with `SendCountInv`. The decapsulation clause of the transcript invariant
is `True`: over ideal operations, a receiver outputs the key recorded by its peer. -/
def Inv (s : GameState P AuthState) : Prop :=
  (∃ (ik : InitKey) (T : ℕ → EpochTranscript P.toParameters),
    TranscriptInv auth (fun _ _ _ _ _ _ => True) ik T s) ∧ SendCountInv s

/-- The operations `ops` are possible: their key generation and first-stage encapsulation return
only possible outputs of those of `P`, and their second-stage encapsulation is that of `P`. -/
def OpsPossible (P : Config) (ops : Ops P) : Prop :=
  (∀ t out, out ∈ support (ops.keygenRleak t) → out.1 ∈ support P.kem.keygen) ∧
  (∀ t hdr out, out ∈ support (ops.encaps1Rleak t hdr) → out.1 ∈ support (P.inc.encaps1 hdr)) ∧
  (∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)

/-- The operations `Ops.real P` are possible. -/
theorem opsPossible_real : OpsPossible P (Ops.real P) :=
  ⟨fun _ out hout => by
      rw [← P.irl.keygen_fst]
      exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, (mem_support_pure_iff _ _).mpr rfl⟩,
    fun _ hdr out hout => by
      rw [← P.irl.encaps1_fst hdr]
      exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, (mem_support_pure_iff _ _).mpr rfl⟩,
    fun _ => rfl⟩

/-- The operations `ops` are possible at a state `st`: the key generation or first-stage
encapsulation that a send from `st` runs, if any, returns only possible outputs of that of `P`. -/
def OpsPossibleAt (ops : Ops P) : PartyState P AuthState → Prop
  | .keysUnsampled e _ =>
      ∀ out ∈ support (ops.keygenRleak e), out.1 ∈ support P.kem.keygen
  | .headerReceived e _ hdr _ =>
      ∀ out ∈ support (ops.encaps1Rleak e hdr), out.1 ∈ support (P.inc.encaps1 hdr)
  | _ => True

/-- Possible operations are possible at every state. -/
private theorem OpsPossible.at {ops : Ops P} (h : OpsPossible P ops)
    (st : PartyState P AuthState) : OpsPossibleAt ops st := by
  cases st
  case keysUnsampled e a => exact fun out hout => h.1 _ _ hout
  case headerReceived e a hdr dec => exact fun out hout => h.2.1 _ _ _ hout
  all_goals trivial

/-- If `ops` is possible at `st`, every possible result of `sendWith auth ops` from `st` is a
possible result of `Braid.send`. -/
theorem sendWith_mem_support_send {ops : Ops P}
    {st : PartyState P AuthState} (hposs : OpsPossibleAt ops st)
    {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth ops st)) :
    r ∈ support (Braid.send P.toParameters auth st) := by
  cases st
  case keysUnsampled e a =>
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff] at hr
    obtain ⟨x, ⟨⟨⟨pk, sk⟩, rnd⟩, hkg, hx⟩, rfl⟩ := hr
    simp only [mem_support_pure_iff] at hx
    subst hx
    have hg := hposs _ hkg
    simp only [Braid.send, mem_support_bind_iff]
    exact ⟨(pk, sk), hg, by simp⟩
  case headerReceived e a hdr dec =>
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff] at hr
    obtain ⟨x, ⟨⟨⟨es, c1, k⟩, rnd⟩, henc, hx⟩, rfl⟩ := hr
    simp only [mem_support_pure_iff] at hx
    subst hx
    have hg := hposs _ henc
    simp only [Braid.send, mem_support_bind_iff]
    exact ⟨(es, c1, k), hg, by simp⟩
  all_goals
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image] at hr
    obtain ⟨x, ⟨y, hy, rfl⟩, rfl⟩ := hr
    exact hy

/-- `Inv` does not depend on the sets `exposed` and `challenged`. -/
theorem Inv.with_bookkeeping {s : GameState P AuthState} (h : Inv auth s)
    (exposed challenged : Finset ℕ) :
    Inv auth { s with exposed := exposed, challenged := challenged } := by
  obtain ⟨⟨ik, T, hT⟩, hcount⟩ := h
  exact ⟨⟨ik, T, hT.setFlags exposed challenged⟩, hcount⟩

/-- The initial game state satisfies `Inv`. -/
theorem Inv_initGameState (ik : InitKey) :
    Inv auth (SCKAScheme.initGameState
      (Braid.initA P.toParameters auth ik) (Braid.initB P.toParameters auth ik)) := by
  refine ⟨⟨ik, fun _ => { keypair := none, encaps1 := none },
    Braid.transcriptInv_initGameState auth ik⟩, ?_⟩
  intro party
  cases party <;>
    simp [GameState.countAt, GameState.stateAt, SCKAScheme.initGameState,
      Braid.initA, Braid.initB, State.epoch, State.sentInEpoch]

/-- Under `Inv auth s`, every epoch `t` with a recorded key satisfies `0 < t ≤ s.nA + s.nB`. -/
theorem Inv.keys_le_sends {s : GameState P AuthState} (h : Inv auth s) (t : ℕ)
    (hk : (s.keyA t).isSome ∨ (s.keyB t).isSome) : 0 < t ∧ t ≤ s.nA + s.nB := by
  obtain ⟨⟨ik, T, hT⟩, hcount⟩ := h
  have hpref := hT.control.epochKnowledge.keyPrefix
  have key (party : Bool) (hk : (s.keysAt party t).isSome) :
      0 < t ∧ t ≤ s.nA + s.nB := by
    obtain ⟨hpos, hle⟩ := (hpref.keys party t).1 (Option.isSome_iff_ne_none.mp hk)
    have h1 := (s.stateAt party).completedEpoch_le_sent
    have h2 := hcount party
    refine ⟨hpos, ?_⟩
    cases party <;> simp only [GameState.countAt, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
  rcases hk with hk | hk
  · exact key true hk
  · exact key false hk

/-! ### The ideal receive

The *ideal receive* from a game state `s` is `recvWith auth (idealOps ops s)`. -/

section Receive

variable {D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop}

include hSound in
/-- Under `TranscriptInv`, a party in `ekSentCt1Received` whose peer recorded a `ct₂` chunk of its
epoch is the generator, and its `sk`, `ct1`, the peer's key, and the decoded `c2` agree with `T`. -/
private theorem ct2_cell_transcript {ik : InitKey}
    {T : ℕ → EpochTranscript P.toParameters} {s : GameState P AuthState}
    (hT : TranscriptInv auth D ik T s) (party : Bool) {n tsnd e : ℕ}
    {a : AuthState} {sk : P.SK} {ct1 : P.inc.C₁} {dec : P.decCt2.D} {chunk : ℕ × P.Sym}
    (hst : s.stateAt party = .ekSentCt1Received e a sk ct1 dec)
    (hentry : s.messagesAt (!party) n = some (⟨e, .ct2, some chunk⟩, tsnd)) :
    generatorOf e = party ∧
    ∃ pk es key, (T e).keypair = some (pk, sk) ∧
      (T e).encaps1 = some (es, ct1, key) ∧
      s.keysAt (!party) e = some (P.kdfOK key e) ∧
      ∀ c2 tag, P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = some (c2, tag) →
        c2 = P.hEnc2.encaps2Det es (P.inc.toHeader pk) (P.inc.toVector pk) := by
  have hPayload := hT.messages (!party) n _ tsnd hentry
  have hLocal := hT.local auth party
  have hgen : (s.stateAt party).controlPosition.isGenerator = true := by rw [hst]; rfl
  have hpeerKey := Braid.generator_peer_key auth hT party hgen
  simp only [hst, State.epoch] at hpeerKey
  have hparty : generatorOf e = party := by
    have hRole := hT.control.role party
    rw [hgen, hst] at hRole
    simp only [State.epoch] at hRole
    have h := of_decide_eq_true hRole.symm
    cases party
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact decide_eq_false (by omega)
    · exact decide_eq_true h
  rw [hst] at hLocal
  simp only [LocalPayloadInv] at hLocal
  obtain ⟨-, pk, es, key, hkp, hc, hrcv⟩ := hLocal
  simp only [MessagePayloadInv] at hPayload
  obtain ⟨pk', sk', es', ct1', key', i, hkp', hc', hchunk⟩ := hPayload
  obtain ⟨rfl, -⟩ : pk = pk' ∧ sk = sk' := by simpa using hkp.symm.trans hkp'
  obtain ⟨rfl, hc1, rfl⟩ : es = es' ∧ ct1 = ct1' ∧ key = key' := by
    have heq := Option.some.inj (hc.symm.trans hc')
    exact ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq,
      congrArg (fun x => x.2.2) heq⟩
  rw [← hc1] at hchunk
  have hch := Option.some.inj hchunk
  have hC := hSound.ct2.received_addChunk hrcv i
  erw [← hch] at hC
  refine ⟨hparty, pk, es, key, hkp, hc, hpeerKey es ct1 key hc, fun c2 tag hdec => ?_⟩
  obtain ⟨-, hnone | hsome⟩ := hC
  · rw [hnone] at hdec
    cases hdec
  · rw [hsome] at hdec
    exact (congrArg Prod.fst (Option.some.inj hdec)).symm

include hSound in
/-- Under `TranscriptInv`, if `ops.encaps2` is that of `P`, the ideal receive accepts each message
recorded by the peer and outputs no key other than the peer's recorded key. -/
theorem recvWith_ideal_outcome
    {ops : Ops P} (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    {ik : InitKey} {T : ℕ → EpochTranscript P.toParameters}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (party : Bool) {n : ℕ} {msg : Message P.Sym} {tsnd : ℕ}
    (hentry : s.messagesAt (!party) n = some (msg, tsnd)) :
    ∃ r : RecvResult P.toParameters AuthState,
      recvWith auth (idealOps ops s) (s.stateAt party) msg = .ok r ∧
      ReceiveEdge auth (s.stateAt party) msg r ∧
      LocalPayloadInv auth ik T r.state ∧
      msg.epoch ≤ r.state.epoch ∧
      (∀ e key, r.outputKey = some (e, key) →
        s.keysAt (!party) e = some key ∧
        ∃ es ct1 k, (T e).encaps1 = some (es, ct1, k) ∧ key = P.kdfOK k e) := by
  have hPayload := hT.messages (!party) n _ tsnd hentry
  have hLocal := hT.local auth party
  have hpos := hT.control.epochKnowledge.keyPrefix.pos party
  by_cases hcell : ∃ e a sk ct1 dec chunk,
      s.stateAt party = .ekSentCt1Received e a sk ct1 dec ∧ msg = ⟨e, .ct2, some chunk⟩
  · -- The `ct₂` chunk of the current epoch: the decoder of `ct₂ ‖ tag` of the transcript grows,
    -- or it completes and the generator outputs the key of the peer, which updates the
    -- authenticator state to the state under which the tag was computed.
    obtain ⟨e, a, sk, ct1, dec, chunk, hst, rfl⟩ := hcell
    have hgen : (s.stateAt party).controlPosition.isGenerator = true := by rw [hst]; rfl
    have hpeerKey := Braid.generator_peer_key auth hT party hgen
    simp only [hst, State.epoch] at hpeerKey
    have hparty : generatorOf e = party := by
      have hRole := hT.control.role party
      rw [hgen, hst] at hRole
      simp only [State.epoch] at hRole
      have h := of_decide_eq_true hRole.symm
      cases party
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact decide_eq_false (by omega)
      · exact decide_eq_true h
    rw [hst] at hLocal hpos ⊢
    simp only [State.epoch] at hpos
    simp only [LocalPayloadInv] at hLocal
    obtain ⟨ha, pk, es, key, hkp, hc, hrcv⟩ := hLocal
    simp only [MessagePayloadInv] at hPayload
    obtain ⟨pk', sk', es', ct1', key', i, hkp', hc', hchunk⟩ := hPayload
    obtain ⟨rfl, -⟩ : pk = pk' ∧ sk = sk' := by simpa using hkp.symm.trans hkp'
    obtain ⟨rfl, hc1, rfl⟩ : es = es' ∧ ct1 = ct1' ∧ key = key' := by
      have heq := Option.some.inj (hc.symm.trans hc')
      exact ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq,
        congrArg (fun x => x.2.2) heq⟩
    rw [← hc1] at hchunk
    have hch := Option.some.inj hchunk
    have hC := hSound.ct2.received_addChunk hrcv i
    erw [← hch] at hC
    obtain ⟨hrcv', hnone | hsome⟩ := hC
    · refine ⟨⟨e - 1, none, .ekSentCt1Received e a sk ct1 (P.decCt2.addChunk dec chunk)⟩,
        ?_, ReceiveEdge.ct2Chunk _ _ _ _ _ _ hnone, ⟨ha, pk, es, key, hkp, hc, hrcv'⟩,
        le_rfl, fun e' k h => by cases h⟩
      rw [recvWith_ekSentCt1Received_ct2, hnone]
    · -- The decoder completes to `ct₂ ‖ tag` of the transcript.
      set ct2 := P.hEnc2.encaps2Det es (P.inc.toHeader pk) (P.inc.toVector pk)
      have hlookup : (idealOps ops s).completeKey e sk ct1 ct2 = some (P.kdfOK key e) := by
        simp only [idealOps, hparty]
        exact hpeerKey es ct1 key hc
      have hauth : transcriptAuth auth ik T e = auth.update a e (P.kdfOK key e) := by
        obtain ⟨m, hm⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
        rw [ha, hm]
        simp only [transcriptAuth, Nat.add_sub_cancel]
        rw [hm] at hc
        simp only [hc]
      refine ⟨⟨e - 1, some (e, P.kdfOK key e),
          .noHeaderReceived (e + 1) (auth.update a e (P.kdfOK key e)) P.decHdr.empty⟩,
        ?_, ?_, ?_, Nat.le_succ _, ?_⟩
      · simp only [recvWith_ekSentCt1Received_ct2, hsome, recvCt2With, hlookup]
        rw [← hauth, auth.verifyCiphertext_correct]
        rfl
      · refine ReceiveEdge.ct2Done _ _ _ _ _ _ _ _ _ hsome ?_
        rw [← hauth]
        exact auth.verifyCiphertext_correct _ _ _
      · simp only [LocalPayloadInv, Nat.add_sub_cancel]
        refine ⟨hauth.symm, ?_⟩
        cases (T (e + 1)).keypair with
        | none => trivial
        | some kp => exact P.decHdr.received_empty P.ecpHdr _
      · intro e' k h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hpeerKey es ct1 key hc, es, ct1, key, hc, rfl⟩
  · -- Every other delivery uses `Braid.receive`.
    rw [recvWith_eq_recv_of_real auth (idealOps ops s) _ _ h2
      (fun e a sk ct1 dec chunk hst hmsg => hcell ⟨e, a, sk, ct1, dec, chunk, hst, hmsg⟩)]
    obtain ⟨r, hr, hnone, hLocalNew⟩ := Braid.receive_recorded_noKey auth
      hSound.hdr hSound.ek hSound.ct1 hT party hentry
      (fun e a sk ct1 dec chunk hst hmsg => hcell ⟨e, a, sk, ct1, dec, chunk, hst, hmsg⟩)
    exact ⟨r, hr, ReceiveEdge.of_eq_ok auth hr, hLocalNew,
      Braid.receive_msg_epoch_le auth hT.control party hentry hr,
      fun e' k h => by rw [hnone] at h; cases h⟩

include hSound in
/-- Under `TranscriptInv`, the ideal receive is `Braid.receive` on each message recorded by the
peer, if `ops.encaps2` is that of `P` and decapsulation derives the key of `T` at the epoch of
`party`. -/
theorem recvWith_idealOps_eq_recv
    (ops : Ops P) (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    {ik : InitKey} {T : ℕ → EpochTranscript P.toParameters}
    {s : GameState P AuthState} (hT : TranscriptInv auth D ik T s)
    (party : Bool) {n : ℕ} {msg : Message P.Sym} {tsnd : ℕ}
    (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    (hdec : ∀ pk sk es ct1 key,
      (T (s.stateAt party).epoch).keypair = some (pk, sk) →
      (T (s.stateAt party).epoch).encaps1 = some (es, ct1, key) →
      decapsEpochKey (s.stateAt party).epoch pk sk es ct1 =
        some (P.kdfOK key (s.stateAt party).epoch)) :
    recvWith auth (idealOps ops s) (s.stateAt party) msg =
      Braid.receive P.toParameters auth (s.stateAt party) msg := by
  refine recvWith_eq_recv_of_completeKey auth _ _ _ h2 ?_
  intro e a sk c1 dec chunk c2 tag hst hmsg hdecoded
  subst hmsg
  obtain ⟨hparty, pk, es, key, hkp, hc, hkey, hpayload⟩ :=
    ct2_cell_transcript auth hSound hT party hst hentry
  obtain rfl := hpayload c2 tag hdecoded
  rw [hst] at hdec
  simp only [State.epoch] at hdec
  have h := hdec pk sk es c1 key hkp hc
  simp only [idealOps, hparty, Ops.real]
  rw [show (P.hDet.decapsDet sk (P.inc.splitC.symm (c1,
      P.hEnc2.encaps2Det es (P.inc.toHeader pk) (P.inc.toVector pk)))).map (P.kdfOK · e) =
      decapsEpochKey e pk sk es c1 from rfl, h]
  exact hkey

end Receive

/-! ### Preservation by the correctness queries over ideal operations -/

section Preservation

variable [DecidableEq P.EpochKey]

/-- A send of `party` adds one to the send counter of `party` and keeps that of its peer. -/
private theorem countAt_sendUpdate (s : GameState P AuthState) (party who : Bool)
    (r : SendResult P.toParameters AuthState) :
    (sendUpdate s party r).countAt who = s.countAt who + if who = party then 1 else 0 := by
  cases party <;> cases who <;> rcases hkey : r.outputKey with _ | ⟨e, key⟩ <;>
    simp [sendUpdate, SCKAScheme.sendAUpdate, SCKAScheme.sendBUpdate, GameState.countAt, hkey]

/-- A receive keeps both send counters. -/
private theorem countAt_recvUpdate (s : GameState P AuthState) (party who : Bool) (tsnd : ℕ)
    (r : RecvResult P.toParameters AuthState) (trcv : ℕ) :
    (recvUpdate s party tsnd r trcv).countAt who = s.countAt who := by
  cases party <;> cases who <;> rcases hkey : r.outputKey with _ | ⟨e, key⟩ <;>
    simp [recvUpdate, SCKAScheme.recvAUpdate, SCKAScheme.recvBUpdate, GameState.countAt, hkey]

/-- A send of `party` through `sendWith auth ops` preserves `Inv` if `ops` is possible at the
state of `party`. -/
private theorem Inv_sendUpdate {ops : Ops P} {s : GameState P AuthState}
    (party : Bool) (hposs : OpsPossibleAt ops (s.stateAt party)) (hs : Inv auth s)
    {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth ops (s.stateAt party))) :
    Inv auth (sendUpdate s party r) := by
  classical
  obtain ⟨⟨ik, T, hT⟩, hcount⟩ := hs
  have hedge : SendEdge auth (s.stateAt party) r :=
    (mem_support_send_iff auth).mp (sendWith_mem_support_send auth hposs hr)
  have hCP := controlInv_statePairInv_sendUpdate auth ⟨hT.control, hT.statePair⟩ party hedge
  have hc := sendUpdate_correct_of_transcriptInv auth hT party hedge
  have heq := sendUpdate_eq_successor_of_correct s party r hT.correct hc
  refine ⟨⟨ik, ?_⟩, ?_⟩
  · rw [heq]
    exact send_preserves_transcript auth hT party hedge (heq ▸ hCP)
  · intro who
    rw [countAt_sendUpdate, stateAt_sendUpdate]
    have h := hcount who
    by_cases hwho : who = party
    · subst hwho
      simp only [↓reduceIte]
      have := hedge.sent_le
      omega
    · simp only [ite_eq_right hwho, add_zero]
      exact h

include hSound in
/-- If `ops.encaps2` is that of `P`, a successful ideal receive of a recorded message preserves
`TranscriptInv` and yields a `ReceiveEdge`. -/
theorem transcriptInv_recvUpdate_ideal
    {ops : Ops P} (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    {ik : InitKey} {T : ℕ → EpochTranscript P.toParameters} {s : GameState P AuthState}
    (hT : TranscriptInv auth (fun _ _ _ _ _ _ => True) ik T s)
    (party : Bool) {n : ℕ} {msg : Message P.Sym} {tsnd : ℕ}
    (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    {r : RecvResult P.toParameters AuthState}
    (hr : recvWith auth (idealOps ops s) (s.stateAt party) msg = .ok r) :
    TranscriptInv auth (fun _ _ _ _ _ _ => True) ik T
        (recvUpdate s party tsnd r (msg.epoch - 1)) ∧
      ReceiveEdge auth (s.stateAt party) msg r := by
  obtain ⟨r', hr', hedge, hLocalNew, hepoch, hkeys⟩ :=
    recvWith_ideal_outcome auth hSound h2 hT party hentry
  obtain rfl : r = r' := by
    rw [hr'] at hr
    exact (Except.ok.inj hr).symm
  refine ⟨Braid.transcriptInv_recvUpdate auth hT party hentry hedge hepoch hLocalNew
    fun t key h => by
      obtain ⟨hpeer, es, ct1, k, hc, hk⟩ := hkeys t key h
      exact ⟨hpeer, es, ct1, k, hc, hk, fun _ _ _ => trivial⟩, hedge⟩

include hSound in
/-- If `ops.encaps2` is that of `P`, a successful receive of a recorded message through
`recvWith auth (idealOps ops s)` preserves `Inv`. -/
private theorem Inv_recvUpdate
    {ops : Ops P} (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    {s : GameState P AuthState} (hs : Inv auth s) (party : Bool) {n : ℕ} {msg : Message P.Sym}
    {tsnd : ℕ} (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    {r : RecvResult P.toParameters AuthState}
    (hr : recvWith auth (idealOps ops s) (s.stateAt party) msg = .ok r) :
    Inv auth (recvUpdate s party tsnd r (msg.epoch - 1)) := by
  obtain ⟨⟨ik, T, hT⟩, hcount⟩ := hs
  obtain ⟨hT', hedge⟩ := transcriptInv_recvUpdate_ideal auth hSound h2 hT party hentry hr
  refine ⟨⟨ik, T, hT'⟩, fun who => ?_⟩
  rw [countAt_recvUpdate, stateAt_recvUpdate]
  have h := hcount who
  by_cases hwho : who = party
  · subst hwho
    simp only [↓reduceIte]
    have hpos := hT.control.epochKnowledge.keyPrefix.pos who
    have := hedge.sent_eq hpos
    omega
  · simp only [ite_eq_right hwho]
    exact h

/-- A correctness query of the scheme over `idealOps ops s` preserves a state predicate `I` from
`s`, if its sends preserve `I` and its receive accepts each recorded message and preserves `I`. -/
theorem schemeWith_correctness_preserves (ops : Ops P) (I : GameState P AuthState → Prop)
    (s : GameState P AuthState) (hs : I s)
    (hsend : ∀ party r, r ∈ support (sendWith auth ops (s.stateAt party)) →
      I (sendUpdate s party r))
    (hrecv : ∀ party n msg tsnd, s.messagesAt (!party) n = some (msg, tsnd) →
      ∃ r, recvWith auth (idealOps ops s) (s.stateAt party) msg = .ok r ∧
        I (recvUpdate s party tsnd r (msg.epoch - 1)))
    (t : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Domain)
    (res : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Range t × GameState P AuthState)
    (hres : res ∈ support ((SCKAScheme.sckaCorrectnessImpl
      (schemeWith auth (idealOps ops s) sampleInitKey) t).run s)) : I res.2 := by
  have hS : ∀ party z, z ∈ support ((SCKAScheme.oracleSend
      (schemeWith auth (idealOps ops s) sampleInitKey) party ()).run s) → I z.2 := by
    intro party z hz
    obtain ⟨out, hout, rfl⟩ := (SCKAScheme.mem_support_oracleSend_run_iff _ s rfl party z).mp hz
    simp only [schemeWith, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨r, hr, rfl⟩ := hout
    rw [sendWith_idealOps] at hr
    exact hsend party r hr
  have hR : ∀ party n z, z ∈ support ((SCKAScheme.oracleRecv
      (schemeWith auth (idealOps ops s) sampleInitKey) party n).run s) → I z.2 := by
    intro party n z hz
    rcases (SCKAScheme.mem_support_oracleRecv_run_iff _ s rfl party n z).mp hz with
      ⟨-, rfl⟩ | ⟨ρ, tsnd, hentry, hrefuse, -⟩ | ⟨ρ, tsnd, keyOpt, trcv, st', hentry, hok, rfl⟩
    · exact hs
    · obtain ⟨r, hr, -⟩ := hrecv party _ _ _ hentry
      have hr' : recvWith auth (idealOps ops s) (if party then s.stA else s.stB) ρ = .ok r := hr
      simp [schemeWith, recvSCKAWith, hr'] at hrefuse
    · obtain ⟨r, hr, hI⟩ := hrecv party _ _ _ hentry
      have hr' : recvWith auth (idealOps ops s) (if party then s.stA else s.stB) ρ = .ok r := hr
      simp only [schemeWith, recvSCKAWith, hr', Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl, rfl⟩ := hok
      exact hI
  rcases t with ((((m | u) | u) | m) | m)
  · rw [SCKAScheme.mem_support_oracleUnif_run m s res hres]
    exact hs
  · exact hS true res hres
  · exact hS false res hres
  · exact hR true m res hres
  · exact hR false m res hres

include hSound in
/-- If the stream decoders are sound and `ops` is possible, every correctness query of
`schemeWith auth (idealOps ops s) sampleInitKey` preserves `Inv auth` from `s`. -/
theorem idealCorrectness_preserves_at
    {ops : Ops P} (hops : OpsPossible P ops)
    (s : GameState P AuthState) (hs : Inv auth s)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Domain)
    (res : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Range t × GameState P AuthState)
    (hres : res ∈ support ((SCKAScheme.sckaCorrectnessImpl
      (schemeWith auth (idealOps ops s) sampleInitKey) t).run s)) : Inv auth res.2 :=
  schemeWith_correctness_preserves auth sampleInitKey ops (Inv auth) s hs
    (fun party _ hr => Inv_sendUpdate auth party (hops.at _) hs hr)
    (fun party _ _ _ hentry => by
      obtain ⟨r, hr, -⟩ := recvWith_ideal_outcome auth hSound
        hops.2.2 hs.1.choose_spec.choose_spec party hentry
      exact ⟨r, hr, Inv_recvUpdate auth hSound hops.2.2 hs party hentry hr⟩)
    t res hres

end Preservation

end Braid.Auth.Proof
