/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Reduction.Simulation

/-!
# Deferring the KEM samples of an epoch

This module proves that drawing the KEM material of an epoch before the run, or at the protocol
calls that use it, gives stopped games that accept equally often.

Fix an epoch `e`, a *stopping epoch* `e' ∈ {e, e + 1}`, and a *challenge mode* `μ : ℕ → Bool`,
which selects the epochs at which an eligible challenge returns a uniform key. The *pinned game*
of a KEM material `kemMat` is the stopped game (`Security.Ideal`) of the honest instance of
`kemMat` (`Reduction.Relation`), in which the two KEM samples of the epoch `e` are those of
`kemMat`.

**Main result** (`stoppedRun_material_deferred`). If the stream decoders are sound, then

```text
Pr[kemMat ← sampleMaterial; pinned game of kemMat = true] = Pr[stopped ideal game of μ = true].
```

Before the first exposure of `e'`, at most one query uses each of the two samples of `e`, so the
sample can be drawn when that query runs.

`Reduction.Reductions` combines this result with the simulation theorem (`Reduction.Simulation`).
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open SCKAScheme.sckaSecuritySpec SCKAScheme.sckaCorrectnessSpec

namespace SPQR

open Chunked

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)
  (e : ℕ) {e' : ℕ}

/-! ### The sampling phases and their use

The two *sampling phases* of the epoch `e` are its key generation and its first-stage
encapsulation. The test `usesPhase` states that a query uses the sample of a phase, and
`phaseSent` that the phase has run. They are the tests `hit` and `used` of
`stoppedRun_sample_once_eq`.
-/

/-- The two sampling phases of an epoch. -/
private inductive Phase where
  /-- The key generation, run by the generator of the epoch. -/
  | keygen
  /-- The first-stage encapsulation, run by the peer of the generator. -/
  | encaps1
  deriving DecidableEq

/-- Whether a send from the state `st` runs `phase` at the epoch `e`. -/
private def runsPhase (phase : Phase) : PartyState P AuthState → Bool
  | .keysUnsampled core => decide (phase = .keygen ∧ core.ep = e)
  | .headerReceived core _ => decide (phase = .encaps1 ∧ core.ep = e)
  | _ => false

/-- The payload of the message that a send running `phase` emits: a header chunk for key
generation, and a `ct₁` chunk for first-stage encapsulation. -/
private def phasePayload (phase : Phase) (chunk : ℕ × P.Sym) : Payload P.Sym :=
  match phase with
  | .keygen => .hdr chunk
  | .encaps1 => .ct1 chunk

/-- The phase `phase` has run at the epoch `e`: a party has recorded a message of the epoch `e`
with the payload of `phase`. -/
private def phaseSent (phase : Phase) (s : GameState P AuthState) : Prop :=
  ∃ party n chunk tsnd, n ≤ s.countAt party ∧
    s.messagesAt party n = some (⟨e, phasePayload phase chunk⟩, tsnd)

/-- Whether the query `t` from `s` uses the sample of `phase` at the epoch `e`: `t` is an ordinary
send from a state that runs `phase`, or a leaking send from such a state that is not rejected. -/
private def usesPhase (phase : Phase) (t : (securitySpec P AuthState).Domain)
    (s : GameState P AuthState) : Bool :=
  match t with
  | OCorrectness OSendA => runsPhase e phase s.stA
  | OCorrectness OSendB => runsPhase e phase s.stB
  | OSendArleak => runsPhase e phase s.stA && decide (e ∉ s.challenged ∧ e + 1 ∉ s.challenged)
  | OSendBrleak => runsPhase e phase s.stB && decide (e ∉ s.challenged ∧ e + 1 ∉ s.challenged)
  | _ => false

/-- A state runs the key generation of `e` iff it is `keysUnsampled` at the epoch `e`. -/
private theorem runsPhase_keygen_iff (st : PartyState P AuthState) :
    runsPhase e .keygen st = true ↔ ∃ core, st = .keysUnsampled core ∧ core.ep = e := by
  cases st <;> simp only [runsPhase, true_and, decide_eq_true_eq, PartyState.keysUnsampled.injEq,
      exists_eq_left', Bool.false_eq_true, reduceCtorEq, false_and, exists_false, decide_false]

/-- A state runs the first-stage encapsulation of `e` iff it is `headerReceived` at the epoch
`e`. -/
private theorem runsPhase_encaps1_iff (st : PartyState P AuthState) :
    runsPhase e .encaps1 st = true ↔ ∃ core dec, st = .headerReceived core dec ∧ core.ep = e := by
  cases st <;> simp only [runsPhase, reduceCtorEq, false_and, decide_false, Bool.false_eq_true,
      exists_false, true_and, decide_eq_true_eq, PartyState.headerReceived.injEq, exists_and_right,
      ↓existsAndEq, and_true, exists_eq_left']

/-! ### Sends that do not use a pinned sample -/

/-- A leaking send from a state that does not run the key generation of `e` is the same
computation for every pinned key pair. -/
private theorem sendRleakWith_pinOps_kg_irrel (kg? kg?' : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (st : PartyState P AuthState) (h : runsPhase e .keygen st = false) :
    sendRleakWith auth (pinOps kg? enc? e) st =
      sendRleakWith auth (pinOps kg?' enc? e) st := by
  cases st
  case keysUnsampled core =>
    have hne : core.ep ≠ e := by simpa only [ne_eq, runsPhase, true_and,
        decide_eq_false_iff_not] using h
    simp only [sendRleakWith, pinOps_keygenRleak_of_ne _ _ _ hne]
  all_goals rfl

/-- The version of `sendRleakWith_pinOps_kg_irrel` for first-stage encapsulation. -/
private theorem sendRleakWith_pinOps_enc_irrel (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? enc?' : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (st : PartyState P AuthState) (h : runsPhase e .encaps1 st = false) :
    sendRleakWith auth (pinOps kg? enc? e) st =
      sendRleakWith auth (pinOps kg? enc?' e) st := by
  cases st
  case headerReceived core dec =>
    have hne : core.ep ≠ e := by simpa only [ne_eq, runsPhase, true_and,
        decide_eq_false_iff_not] using h
    simp only [sendRleakWith, pinOps_encaps1Rleak_of_ne _ _ _ hne]
  all_goals rfl

/-- The message of a send that runs `phase` at `e` has the epoch `e` and the payload of
`phase`. -/
private theorem sendWith_phase_msg
    (ops : Ops P)
    (phase : Phase) {st : PartyState P AuthState} (hrun : runsPhase e phase st = true)
    {r : SendResult P AuthState} (hr : r ∈ support (sendWith auth ops st)) :
    ∃ chunk, r.msg = ⟨e, phasePayload phase chunk⟩ := by
  cases phase
  · obtain ⟨core, rfl, rfl⟩ := (runsPhase_keygen_iff e st).mp hrun
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff,
      mem_support_pure_iff] at hr
    obtain ⟨x, ⟨⟨⟨pk, sk⟩, rnd⟩, -, rfl⟩, rfl⟩ := hr
    exact ⟨_, rfl⟩
  · obtain ⟨core, dec, rfl, rfl⟩ := (runsPhase_encaps1_iff e st).mp hrun
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff,
      mem_support_pure_iff] at hr
    obtain ⟨x, ⟨⟨⟨es, c1, k⟩, rnd⟩, -, rfl⟩, rfl⟩ := hr
    exact ⟨_, rfl⟩

/-- A leaking send that runs `phase` at `e` exposes the epochs `{e, e + 1}`. -/
private theorem rleak_of_runsPhase (phase : Phase) {st : PartyState P AuthState}
    (hrun : runsPhase e phase st = true)
    (rand : Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :
    (vuln P AuthState).rleak st rand = {e, e + 1} := by
  cases phase
  · obtain ⟨core, rfl, rfl⟩ := (runsPhase_keygen_iff e st).mp hrun
    rfl
  · obtain ⟨core, dec, rfl, rfl⟩ := (runsPhase_encaps1_iff e st).mp hrun
    rfl

/-- If neither `e` nor `e + 1` is in `C`, then `{e, e + 1} ∩ C = ∅`. -/
private theorem inter_eq_empty_of_notMem {C : Finset ℕ} (hc : e ∉ C ∧ e + 1 ∉ C) :
    ({e, e + 1} ∩ C : Finset ℕ) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ⟨rfl | rfl, ht⟩
  · exact hc.1 ht
  · exact hc.2 ht

/-- If `e` or `e + 1` is in `C`, then `{e, e + 1} ∩ C ≠ ∅`. -/
private theorem inter_ne_empty_of_mem {C : Finset ℕ} (hc : e ∈ C ∨ e + 1 ∈ C) :
    ({e, e + 1} ∩ C : Finset ℕ) ≠ ∅ := by
  rw [Finset.ne_empty_iff_nonempty]
  rcases hc with hc | hc
  · exact ⟨e, Finset.mem_inter.mpr ⟨by simp only [Finset.mem_insert, Finset.mem_singleton,
      Nat.left_eq_add, one_ne_zero, or_false], hc⟩⟩
  · exact ⟨e + 1, Finset.mem_inter.mpr ⟨by simp only [Finset.mem_insert, Nat.add_eq_left,
      one_ne_zero, Finset.mem_singleton, or_true], hc⟩⟩

/-- The operations with key generation pinned to a possible key pair, and first-stage
encapsulation not pinned, are possible. -/
private theorem opsPossible_pinOps_kg (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (hkg : kg.1 ∈ support P.det.toKEM.keygen) : OpsPossible P (pinOps (some kg) none e) := by
  refine ⟨fun t out hout => ?_, fun t hdr out hout => ?_, fun _ => rfl⟩
  · by_cases ht : t = e
    · subst ht
      simp only [pinOps_keygenRleak_self, Option.elim, mem_support_pure_iff] at hout
      exact hout ▸ hkg
    · rw [pinOps_keygenRleak_of_ne _ _ _ ht] at hout
      exact (opsPossible_real).1 t out hout
  · by_cases ht : t = e
    · subst ht
      simp only [pinOps_encaps1Rleak_self, Option.elim] at hout
      exact (opsPossible_real).2.1 t hdr out hout
    · rw [pinOps_encaps1Rleak_of_ne _ _ _ ht] at hout
      exact (opsPossible_real).2.1 t hdr out hout

/-! ### Each sample is used once -/

/-- Every query of the security oracles preserves `phaseSent e phase`, if ordinary sends are leaking
sends with the coins discarded and the challenge oracle records challenges. -/
private theorem phaseSent_preserved [DecidableEq P.EpochKey] (phase : Phase)
    (schemeOf : GameState P AuthState → SCKAScheme ProbComp InitKey (PartyState P AuthState)
      (PartyState P AuthState) P.EpochKey (Message P.Sym)
      (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand))
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hmA : ∀ s st, (do
      let out ← (schemeOf s).sendArleak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
        (schemeOf s).sendA st)
    (hmB : ∀ s st, (do
      let out ← (schemeOf s).sendBrleak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
        (schemeOf s).sendB st)
    (hchall : SCKAScheme.RecordsChallenges chall) :
    QueryImpl.PreservesInv
      (securityImpl schemeOf chall)
      (phaseSent e phase) := by
  rintro t s ⟨party, n, chunk, tsnd, hn, hm⟩ res hres
  cases party
  · exact ⟨false, n, chunk, tsnd,
      SCKAScheme.securityImplAt_preserves_recordedB schemeOf chall _ _ hmA hmB hchall n _ t s
        ⟨hn, hm⟩ res hres⟩
  · exact ⟨true, n, chunk, tsnd,
      SCKAScheme.securityImplAt_preserves_recordedA schemeOf chall _ _ hmA hmB hchall n _ t s
        ⟨hn, hm⟩ res hres⟩

/-- In a state that satisfies the transcript invariant, if `phase` has run at `e`, then the state
of neither party runs `phase` at `e`. -/
private theorem not_runsPhase_of_phaseSent {ik : InitKey} {T : ℕ → Braid.EpochTranscript
    P.toBraid}
    {s : GameState P AuthState}
    {D : ℕ → P.toBraid.PK → P.toBraid.SK → P.toBraid.inc.St → P.toBraid.inc.C₁ → P.toBraid.K → Prop}
    (hT : Braid.TranscriptInv auth D ik T s.toBraid)
    (phase : Phase) (hsent : phaseSent e phase s) (party : Bool) :
    runsPhase e phase (s.stateAt party) = false := by
  obtain ⟨p', n, chunk, tsnd, -, hm⟩ := hsent
  have hmsg := hT.messages p' n _ tsnd (GameState.toBraid_messagesAt_eq_some hm)
  have hloc := hT.local (P := P.toBraid) auth party
  rw [GameState.toBraid_stateAt] at hloc
  cases phase
  · simp only [Message.toBraid, phasePayload, Braid.MessagePayloadInv] at hmsg
    obtain ⟨pk, sk, i, hkp, -⟩ := hmsg
    cases hst : s.stateAt party
    all_goals try rfl
    case keysUnsampled core =>
      rw [hst] at hloc
      simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hloc
      obtain ⟨-, hnone, -⟩ := hloc
      simp only [runsPhase, decide_eq_false_iff_not, not_and, true_implies]
      intro he
      rw [he, hkp] at hnone
      cases hnone
  · simp only [Message.toBraid, phasePayload, Braid.MessagePayloadInv] at hmsg
    obtain ⟨es, ct1, key, i, hc, -⟩ := hmsg
    cases hst : s.stateAt party
    all_goals try rfl
    case headerReceived core dec =>
      rw [hst] at hloc
      simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hloc
      obtain ⟨-, hnone, -⟩ := hloc
      simp only [runsPhase, decide_eq_false_iff_not, not_and, true_implies]
      intro he
      rw [he, hc] at hnone
      cases hnone

/-- In a state that satisfies the transcript invariant, if `phase` has run at `e`, then no query
uses the sample of `phase` at `e`. -/
private theorem usesPhase_eq_false_of_phaseSent {ik : InitKey}
    {T : ℕ → Braid.EpochTranscript P.toBraid}
    {s : GameState P AuthState}
    {D : ℕ → P.toBraid.PK → P.toBraid.SK → P.toBraid.inc.St → P.toBraid.inc.C₁ → P.toBraid.K → Prop}
    (hT : Braid.TranscriptInv auth D ik T s.toBraid)
    (phase : Phase) (hsent : phaseSent e phase s) (t : (securitySpec P AuthState).Domain) :
    usesPhase e phase t s = false := by
  have hA := not_runsPhase_of_phaseSent auth e hT phase hsent true
  have hB := not_runsPhase_of_phaseSent auth e hT phase hsent false
  simp only [GameState.stateAt, Bool.false_eq_true, ↓reduceIte] at hA hB
  rcases t with (((((t | u) | u) | t) | u) | u)
  · rcases t with ((((n | u) | u) | n) | n)
    all_goals try cases u
    all_goals simp only [usesPhase, hA, hB]
  all_goals try cases u
  all_goals simp only [usesPhase, hA, Bool.decide_and, decide_not, Bool.false_and, hB]

/-! ### Drawing a sample before a send -/

/-- Drawing the key pair `kg` before a leaking send with key generation pinned to `kg` gives the
distribution of the leaking send with key generation not pinned. -/
private theorem sendRleakWith_sample_keygen
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (st : PartyState P AuthState) :
    (do
      let kg ← P.det.toRandLeak.keygenRleak
      sendRleakWith auth (pinOps (some kg) enc? e) st) =ᵈ
    sendRleakWith auth (pinOps none enc? e) st := by
  cases st
  case keysUnsampled core =>
    by_cases he : core.ep = e
    · subst he
      refine ToVCVio.evalDistEq_of_eq ?_
      simp only [sendRleakWith, pinOps_keygenRleak_self, Option.elim,
        KEMScheme.IncrementalKEMDet.toRandLeak, KEMScheme.IncrementalKEMDet.toIncremental,
        bind_assoc, pure_bind]
    · simp only [sendRleakWith, pinOps_keygenRleak_of_ne _ _ _ he]
      exact OracleComp.EvalDistEq.bind_const_of_support P.det.toRandLeak.keygenRleak fun _ _ => rfl
  all_goals exact OracleComp.EvalDistEq.bind_const_of_support P.det.toRandLeak.keygenRleak fun _ _
    => rfl

/-- The version of `sendRleakWith_sample_keygen` for first-stage encapsulation, with key generation
pinned to `kg`: the sample `enc` is drawn on the header of the public key of `kg`. -/
private theorem sendRleakWith_sample_encaps1 (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (st : PartyState P AuthState)
    (hhdr : ∀ core dec, st = .headerReceived core dec → core.ep = e →
      core.hdr = P.det.toHeader kg.1.1) :
    (do
      let enc ← P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1)
      sendRleakWith auth (pinOps (some kg) (some enc) e) st) =ᵈ
    sendRleakWith auth (pinOps (some kg) none e) st := by
  cases st
  case headerReceived core dec =>
    by_cases he : core.ep = e
    · have hh := hhdr core dec rfl he
      subst he
      refine ToVCVio.evalDistEq_of_eq ?_
      simp only [sendRleakWith, pinOps_encaps1Rleak_self, Option.elim, hh,
        KEMScheme.IncrementalKEMDet.toRandLeak, KEMScheme.IncrementalKEMDet.toIncremental,
        bind_assoc, pure_bind]
    · simp only [sendRleakWith, pinOps_encaps1Rleak_of_ne _ _ _ he]
      exact OracleComp.EvalDistEq.bind_const_of_support _ fun _ _ => rfl
  all_goals exact OracleComp.EvalDistEq.bind_const_of_support _ fun _ _ => rfl

/-! ### The invariant of the deferral of first-stage encapsulation

The sample of first-stage encapsulation is drawn on the header of the pinned public key. Its
deferral therefore holds from the states that satisfy `encapsDeferralInv kg`. The deferral of key
generation holds from the states that satisfy `Inv auth` (`Security.Invariant`).
-/

/-- The pinned invariant with first-stage encapsulation pinned implies the pinned invariant with
first-stage encapsulation not pinned. -/
private theorem PinnedInv.weaken {kg? : Option (P.PK × P.SK)} {enc₀ : P.det.St × P.det.C₁ × P.K}
    {s : GameState P AuthState} (h : PinnedInv auth kg? (some enc₀) e s) :
    PinnedInv auth kg? none e s :=
  let ⟨⟨ik, T, hT, hpin⟩, hack⟩ := h
  ⟨⟨ik, T, hT, hpin.1, fun _ _ _ h => by cases h⟩, hack⟩

/-- The invariant of the deferral of first-stage encapsulation: the pinned invariant of `kg` and,
until the first-stage encapsulation of `e` has run, that of `kg` and every possible sample `enc`. -/
private def encapsDeferralInv (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (s : GameState P AuthState) : Prop :=
  PinnedInv auth (some kg.1) none e s ∧
    (¬ phaseSent e .encaps1 s → ∀ enc ∈ support (P.det.toRandLeak.encaps1Rleak (P.det.toHeader
      kg.1.1)),
      PinnedInv auth (some kg.1) (some enc.1) e s)

/-- The invariant of the deferral of first-stage encapsulation holds at the initial game
state. -/
private theorem encapsDeferralInv_initState (kg : (P.PK × P.SK) × P.det.KeygenRand) (ik : InitKey) :
    encapsDeferralInv auth e kg (initState auth ik) :=
  ⟨pinnedInv_initState auth _ _ e ik, fun _ _ _ => pinnedInv_initState auth _ _ e ik⟩

section Oracles


/-! ### Queries that do not use a pinned sample -/

/-- From a state that does not run the key generation of `e`, the ordinary sends of two pinned
instances that differ only in the pinned key pair are equal. -/
private theorem schemeWith_pinOps_kg_irrel_sendA
    (kg? kg?' : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (s : GameState P AuthState)
    (st : PartyState P AuthState) (h : runsPhase e .keygen st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendA st =
      (schemeWith auth (idealOps (pinOps kg?' enc? e) s) sampleInitKey).sendA st := by
  simp only [schemeWith, sendWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_kg_irrel auth e kg? kg?' enc? st h]

/-- The version of `schemeWith_pinOps_kg_irrel_sendA` for first-stage encapsulation. -/
private theorem schemeWith_pinOps_enc_irrel_sendA (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? enc?' : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (s : GameState P AuthState) (st : PartyState P AuthState)
    (h : runsPhase e .encaps1 st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendA st =
      (schemeWith auth (idealOps (pinOps kg? enc?' e) s) sampleInitKey).sendA st := by
  simp only [schemeWith, sendWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_enc_irrel auth e kg? enc? enc?' st h]

/-- The version of `schemeWith_pinOps_enc_irrel_sendA` for the leaking send. -/
private theorem schemeWith_pinOps_enc_irrel_sendArleak
    (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? enc?' : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (s : GameState P AuthState) (st : PartyState P AuthState)
    (h : runsPhase e .encaps1 st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendArleak st =
      (schemeWith auth (idealOps (pinOps kg? enc?' e) s) sampleInitKey).sendArleak st := by
  simp only [schemeWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_enc_irrel auth e kg? enc? enc?' st h]

variable [DecidableEq P.EpochKey]

/-- After an ordinary send of `party` that runs `phase` at `e`, `phase` has run at `e`. -/
private theorem phaseSent_of_send (ops : Ops P) (phase : Phase) (party : Bool)
    (s : GameState P AuthState) (hrun : runsPhase e phase (s.stateAt party) = true)
    (res : Option (ℕ × Option ℕ × Message P.Sym) × GameState P AuthState)
    (hres : res ∈ support
      ((SCKAScheme.oracleSend (schemeWith auth ops sampleInitKey) party ()).run s)) :
    phaseSent e phase res.2 := by
  obtain ⟨out, hout, rfl⟩ :=
    (SCKAScheme.mem_support_oracleSend_run_iff _ s rfl party res).mp hres
  simp only [schemeWith, mem_support_bind_iff, mem_support_pure_iff] at hout
  obtain ⟨r, hr, rfl⟩ := hout
  obtain ⟨chunk, hmsg⟩ := sendWith_phase_msg auth e ops phase hrun hr
  refine ⟨party, s.countAt party + 1, chunk, r.sendingEpoch, ?_, ?_⟩ <;>
    cases party <;> rcases r.outputKey with _ | ⟨_, _⟩ <;>
    simp only [GameState.countAt, Bool.false_eq_true, ↓reduceIte, SCKAScheme.sendBUpdate, hmsg,
        Std.le_refl, SCKAScheme.sendAUpdate, GameState.messagesAt, Function.update_self]

/-- If the state of `party` runs `phase` at `e` and neither `e` nor `e + 1` is challenged, the
leaking send of `party` exposes `e'`, for `e' = e` or `e' = e + 1`. -/
private theorem exposed_of_sendRleak_phase (ops : Ops P) (phase : Phase) (party : Bool)
    (he' : e' = e ∨ e' = e + 1) (s : GameState P AuthState)
    (hrun : runsPhase e phase (s.stateAt party) = true)
    (hc : e ∉ s.challenged ∧ e + 1 ∉ s.challenged)
    (res : Option (ℕ × Option ℕ × Message P.Sym ×
      Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) × GameState P AuthState)
    (hres : res ∈ support ((SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
      (schemeWith auth ops sampleInitKey) party ()).run s)) :
    e' ∈ res.2.exposed := by
  rw [oracleSendRleak_schemeWith_run, support_map] at hres
  obtain ⟨⟨r, rand⟩, -, rfl⟩ := hres
  have hleak := rleak_of_runsPhase e phase hrun rand
  dsimp only
  rw [hleak, inter_eq_empty_of_notMem e hc]
  rcases he' with rfl | rfl <;> simp only [ne_eq, not_true_eq_false, ↓reduceIte,
      Finset.union_insert, Finset.union_singleton, Finset.mem_insert, Nat.left_eq_add, one_ne_zero,
      false_or, true_or, Nat.add_eq_left, or_true]

/-- A leaking-send query of `party` that does not run the key generation of `e`, or that is
rejected, is the same computation for every pinned key pair. -/
private theorem oracleSendRleak_pinned_keygen_irrel (party : Bool)
    (kg kg' : (P.PK × P.SK) × P.det.KeygenRand)
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (s : GameState P AuthState)
    (h : (runsPhase e .keygen (s.stateAt party) &&
      decide (e ∉ s.challenged ∧ e + 1 ∉ s.challenged)) = false) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps (some kg) enc? e) s) sampleInitKey) party ()).run s =
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps (some kg') enc? e) s) sampleInitKey) party
        ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, sendRleakWith_idealOps,
    sendRleakWith_idealOps]
  by_cases hrun : runsPhase e .keygen (s.stateAt party) = true
  · have hc : e ∈ s.challenged ∨ e + 1 ∈ s.challenged := by
      have h' : e ∉ s.challenged → e + 1 ∈ s.challenged := by simpa only [hrun, Bool.decide_and,
          decide_not, Bool.true_and, Bool.and_eq_false_imp, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, Bool.not_false, decide_eq_true_eq] using h
      exact (em (e ∈ s.challenged)).imp_right h'
    obtain ⟨core, hst, he⟩ := (runsPhase_keygen_iff e (s.stateAt party)).mp hrun
    simp only [vuln, PartyState.epoch, PartyState.samplesRand, hst, ↓reduceIte, he, ne_eq,
        inter_ne_empty_of_mem e hc, not_false_eq_true,
        sendRleakWith_pinOps_keysUnsampled auth e _ enc? core he, map_pure]
  · rw [sendRleakWith_pinOps_kg_irrel auth e (some kg) (some kg') enc? _
      (Bool.eq_false_iff.mpr hrun)]

/-- The version of `oracleSendRleak_pinned_keygen_irrel` for first-stage encapsulation and its
pinned samples. -/
private theorem oracleSendRleak_pinned_encaps1_irrel (party : Bool)
    (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc enc' : (P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand) (s : GameState P AuthState)
    (h : (runsPhase e .encaps1 (s.stateAt party) &&
      decide (e ∉ s.challenged ∧ e + 1 ∉ s.challenged)) = false) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps kg? (some enc) e) s) sampleInitKey) party ()).run s =
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps kg? (some enc') e) s) sampleInitKey) party
        ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, sendRleakWith_idealOps,
    sendRleakWith_idealOps]
  by_cases hrun : runsPhase e .encaps1 (s.stateAt party) = true
  · have hc : e ∈ s.challenged ∨ e + 1 ∈ s.challenged := by
      have h' : e ∉ s.challenged → e + 1 ∈ s.challenged := by simpa only [hrun, Bool.decide_and,
          decide_not, Bool.true_and, Bool.and_eq_false_imp, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, Bool.not_false, decide_eq_true_eq] using h
      exact (em (e ∈ s.challenged)).imp_right h'
    obtain ⟨core, dec, hst, he⟩ := (runsPhase_encaps1_iff e (s.stateAt party)).mp hrun
    simp only [vuln, PartyState.epoch, PartyState.samplesRand, hst, ↓reduceIte, he, ne_eq,
        inter_ne_empty_of_mem e hc, not_false_eq_true,
        sendRleakWith_pinOps_headerReceived auth e kg? _ core dec he, map_pure]
  · rw [sendRleakWith_pinOps_enc_irrel auth e kg? (some enc) (some enc') _
      (Bool.eq_false_iff.mpr hrun)]

/-! ### The pinned oracles -/

variable [SampleableType P.EpochKey]

/-- The pinned oracles: the oracles of the ideal game with the key generation of `e` pinned to
`kg?` and its first-stage encapsulation pinned to `enc?`, for the challenge mode `mode`. -/
abbrev pinnedImpl (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (mode : ℕ → Bool) :=
  SCKAScheme.modeImpl (pinnedSchemeOf auth sampleInitKey kg? enc? e) (vuln P AuthState)
    (vuln P AuthState) mode

/-- Without pinned samples, `pinnedImpl` is `idealImpl`. -/
private theorem pinnedImpl_none_none (mode : ℕ → Bool) :
    pinnedImpl auth sampleInitKey e none none mode = idealImpl auth sampleInitKey mode := by
  unfold pinnedImpl idealImpl idealSchemeOf pinnedSchemeOf
  rw [pinOps_none_none]

/-- From a state in which no party runs the first-stage encapsulation of `e`, the pinned oracles
with the samples `enc?` and `enc?'` answer every query with the same computation. -/
private theorem pinnedImpl_run_eq_of_not_runs_encaps1
    (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? enc?' : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (mode : ℕ → Bool)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (hA : runsPhase e .encaps1 s.stA = false) (hB : runsPhase e .encaps1 s.stB = false) :
    (pinnedImpl auth sampleInitKey e kg? enc? mode t).run s =
      (pinnedImpl auth sampleInitKey e kg? enc?' mode t).run s := by
  apply SCKAScheme.securityImplAt_congr (R := fun {_} => Eq) (hrefl := fun _ => rfl)
  · exact fun _ =>
      schemeWith_pinOps_enc_irrel_sendA auth sampleInitKey e kg? enc? enc?' s s.stA hA
  · exact fun _ =>
      schemeWith_pinOps_enc_irrel_sendA auth sampleInitKey e kg? enc? enc?' s s.stB hB
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ => SCKAScheme.oracleSendArleak_run_congr _ _ _ s
      (schemeWith_pinOps_enc_irrel_sendArleak auth sampleInitKey e kg? enc? enc?' s s.stA hA)
  · exact fun _ => SCKAScheme.oracleSendBrleak_run_congr _ _ _ s
      (schemeWith_pinOps_enc_irrel_sendArleak auth sampleInitKey e kg? enc? enc?' s s.stB hB)

/-- A query that does not use the sample of the key generation of `e`
(`usesPhase e .keygen t s = false`) is the same computation for every pinned key pair. -/
private theorem pinnedImpl_run_eq_of_not_uses_keygen (kg kg' : (P.PK × P.SK) × P.det.KeygenRand)
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (mode : ℕ → Bool)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (h : usesPhase e .keygen t s = false) :
    (pinnedImpl auth sampleInitKey e (some kg) enc? mode t).run s =
      (pinnedImpl auth sampleInitKey e (some kg') enc? mode t).run s := by
  apply SCKAScheme.securityImplAt_congr (R := fun {_} => Eq) (hrefl := fun _ => rfl)
  · rintro rfl
    simp only [usesPhase] at h
    exact schemeWith_pinOps_kg_irrel_sendA auth sampleInitKey e _ _ enc? s s.stA h
  · rintro rfl
    simp only [usesPhase] at h
    exact schemeWith_pinOps_kg_irrel_sendA auth sampleInitKey e _ _ enc? s s.stB h
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ _ _ _ => rfl
  · rintro rfl
    exact oracleSendRleak_pinned_keygen_irrel auth sampleInitKey e true kg kg' enc? s h
  · rintro rfl
    exact oracleSendRleak_pinned_keygen_irrel auth sampleInitKey e false kg kg' enc? s h

/-- The version of `pinnedImpl_run_eq_of_not_uses_keygen` for first-stage encapsulation. -/
private theorem pinnedImpl_run_eq_of_not_uses_encaps1
    (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc enc' : (P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand) (mode : ℕ → Bool)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (h : usesPhase e .encaps1 t s = false) :
    (pinnedImpl auth sampleInitKey e kg? (some enc) mode t).run s =
      (pinnedImpl auth sampleInitKey e kg? (some enc') mode t).run s := by
  apply SCKAScheme.securityImplAt_congr (R := fun {_} => Eq) (hrefl := fun _ => rfl)
  · rintro rfl
    simp only [usesPhase] at h
    exact schemeWith_pinOps_enc_irrel_sendA auth sampleInitKey e kg? _ _ s s.stA h
  · rintro rfl
    simp only [usesPhase] at h
    exact schemeWith_pinOps_enc_irrel_sendA auth sampleInitKey e kg? _ _ s s.stB h
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ _ _ _ => rfl
  · rintro rfl
    exact oracleSendRleak_pinned_encaps1_irrel auth sampleInitKey e true kg? enc enc' s h
  · rintro rfl
    exact oracleSendRleak_pinned_encaps1_irrel auth sampleInitKey e false kg? enc enc' s h

/-- After a query that uses the sample of `phase` at `e`, `phase` has run at `e` in every
possible successor state in which `e'` is not exposed. -/
private theorem phaseSent_of_usesPhase (phase : Phase)
    (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (mode : ℕ → Bool)
    (he' : e' = e ∨ e' = e + 1)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (hh : usesPhase e phase t s = true)
    (res : (securitySpec P AuthState).Range t × GameState P AuthState)
    (hres : res ∈ support ((pinnedImpl auth sampleInitKey e kg? enc? mode t).run s))
    (hstop : decide (e' ∈ res.2.exposed) = false) : phaseSent e phase res.2 := by
  rw [SCKAScheme.securityImplAt_run] at hres
  rcases t with (((((t | u) | u) | t) | u) | u)
  · rcases t with ((((n | u) | u) | n) | n)
    all_goals try cases u
    all_goals simp only [usesPhase, Bool.false_eq_true] at hh
    · exact phaseSent_of_send auth sampleInitKey e _ phase true s hh res hres
    · exact phaseSent_of_send auth sampleInitKey e _ phase false s hh res hres
  · cases u
    simp only [usesPhase, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact absurd (exposed_of_sendRleak_phase auth sampleInitKey e _ phase true he' s hh.1 hh.2
      res hres) (by simpa only [add_apply_inl, add_apply_inr, decide_eq_false_iff_not] using hstop)
  · cases u
    simp only [usesPhase, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact absurd (exposed_of_sendRleak_phase auth sampleInitKey e _ phase false he' s hh.1 hh.2
      res hres) (by simpa only [add_apply_inl, add_apply_inr, decide_eq_false_iff_not] using hstop)
  all_goals try cases u
  all_goals simp only [usesPhase, Bool.false_eq_true] at hh

/-- Drawing the key pair `kg` before a query of the oracles with key generation pinned to `kg`
gives the distribution of the query of the oracles with key generation not pinned. -/
private theorem pinnedImpl_sample_keygen_eq
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (mode : ℕ → Bool) (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState) :
    (do
      let kg ← P.det.toRandLeak.keygenRleak
      (pinnedImpl auth sampleInitKey e (some kg) enc? mode t).run s) =ᵈ
    (pinnedImpl auth sampleInitKey e none enc? mode t).run s := by
  refine SCKAScheme.securityImplAt_sample_eq _ _ _ P.det.toRandLeak.keygenRleak
    (fun kg s => schemeWith auth (idealOps (pinOps (some kg) enc? e) s) sampleInitKey)
    (pinnedSchemeOf auth sampleInitKey none enc? e) s
    ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) t
  all_goals
    simp only [schemeWith, sendWith, sendRleakWith_idealOps, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← bind_assoc]
    exact (sendRleakWith_sample_keygen auth e enc? _).bind_left _

/-- The version of `pinnedImpl_sample_keygen_eq` for first-stage encapsulation, under the pinned
invariant of `kg`: the sample `enc` is drawn on the header of the public key of `kg`. -/
private theorem pinnedImpl_sample_encaps1_eq (kg : (P.PK × P.SK) × P.det.KeygenRand)
    {s : GameState P AuthState} (hs : PinnedInv auth (some kg.1) none e s) (mode : ℕ → Bool)
    (t : (securitySpec P AuthState).Domain) :
    (do
      let enc ← P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1)
      (pinnedImpl auth sampleInitKey e (some kg) (some enc) mode t).run s) =ᵈ
    (pinnedImpl auth sampleInitKey e (some kg) none mode t).run s := by
  have hhdrA : ∀ core dec, s.stA = .headerReceived core dec → core.ep = e →
      core.hdr = P.det.toHeader kg.1.1 := fun core dec hst he =>
    PinnedInv.hdr_eq auth (pk₀ := kg.1.1) (sk₀ := kg.1.2) hs true hst he
  have hhdrB : ∀ core dec, s.stB = .headerReceived core dec → core.ep = e →
      core.hdr = P.det.toHeader kg.1.1 := fun core dec hst he =>
    PinnedInv.hdr_eq auth (pk₀ := kg.1.1) (sk₀ := kg.1.2) hs false hst he
  refine SCKAScheme.securityImplAt_sample_eq _ _ _ (P.det.toRandLeak.encaps1Rleak (P.det.toHeader
    kg.1.1))
    (fun enc s => schemeWith auth (idealOps (pinOps (some kg) (some enc) e) s) sampleInitKey)
    (pinnedSchemeOf auth sampleInitKey (some kg) none e) s
    ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) t
  all_goals
    simp only [schemeWith, sendWith, sendRleakWith_idealOps, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← bind_assoc]
    first
    | exact (sendRleakWith_sample_encaps1 auth e kg s.stA hhdrA).bind_left _
    | exact (sendRleakWith_sample_encaps1 auth e kg s.stB hhdrB).bind_left _

/-! ### Preservation of the invariants -/

include hSound in
/-- Every query of the oracles pinned to `kg` and `enc?` preserves their pinned invariant, if `kg`
is possible and `enc?` is a possible encapsulation on the header of the public key of `kg`. -/
private theorem pinnedImpl_preserves_pinnedInv (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (hkg : kg.1 ∈ support P.det.toKEM.keygen)
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand))
    (henc : ∀ enc, enc? = some enc → enc.1 ∈ support (P.det.toIncremental.encaps1 (P.det.toHeader
      kg.1.1)))
    (mode : ℕ → Bool) :
    QueryImpl.PreservesInv (pinnedImpl auth sampleInitKey e (some kg) enc? mode)
      (PinnedInv auth (some kg.1) (enc?.map Prod.fst) e) :=
  SCKAScheme.securityImplAt_preservesInv _ _ _ _ _
    (fun _ exposed challenged h => h.with_bookkeeping auth exposed challenged)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (SCKAScheme.challOf_recordsChallenges _)
    (fun s hs t res hres => pinnedCorrectness_preserves_at auth (kg? := some kg) (enc? := enc?)
      sampleInitKey hSound
      (fun _ h => by cases h; exact hkg) (fun _ enc h1 h2 => by cases h1; exact henc enc h2)
      (fun _ _ => ⟨kg, rfl⟩) s hs t res hres)

include hSound in
/-- Every query of the oracles with only key generation pinned, to a possible key pair,
preserves `Inv auth`. -/
private theorem pinnedImpl_preserves_Inv (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (hkg : kg.1 ∈ support P.det.toKEM.keygen) (mode : ℕ → Bool) :
    QueryImpl.PreservesInv (pinnedImpl auth sampleInitKey e (some kg) none mode) (Inv auth) :=
  SCKAScheme.securityImplAt_preservesInv _ _ _ _ _
    (fun _ exposed challenged h => h.with_bookkeeping auth exposed challenged)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (SCKAScheme.challOf_recordsChallenges _)
    (fun s hs t res hres => idealCorrectness_preserves_at auth sampleInitKey hSound
      (opsPossible_pinOps_kg e kg hkg) s hs t res hres)

include hSound in
/-- For possible `kg` and `enc`, a query of the oracles pinned to them preserves `encapsDeferralInv`
on the successor states in which `e'` is not exposed, for `e' = e` or `e' = e + 1`. -/
private theorem encapsDeferralInv_preserved (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (hkg : kg ∈ support P.det.toRandLeak.keygenRleak) (enc : (P.det.St × P.det.C₁ × P.K) ×
      P.det.Encaps1Rand)
    (henc : enc ∈ support (P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1))) (mode : ℕ → Bool)
    (he' : e' = e ∨ e' = e + 1)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (hs : encapsDeferralInv auth e kg s)
    (res : (securitySpec P AuthState).Range t × GameState P AuthState)
    (hres : res ∈ support ((pinnedImpl auth sampleInitKey e (some kg) (some enc) mode t).run s))
    (hstop : decide (e' ∈ res.2.exposed) = false) : encapsDeferralInv auth e kg res.2 := by
  obtain ⟨hpin, hfresh⟩ := hs
  have hkg' : kg.1 ∈ support P.det.toKEM.keygen := by
    rw [← P.det.toRandLeak.keygen_fst]
    exact (mem_support_bind_iff _ _ _).mpr ⟨_, hkg, by simp only [MonadAttach.support_pure,
        Set.mem_singleton_iff]⟩
  have henc' : ∀ enc', enc' ∈ support (P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1)) →
      enc'.1 ∈ support (P.det.toIncremental.encaps1 (P.det.toHeader kg.1.1)) := fun enc' h => by
    exact (opsPossible_real (P := P)).2.1 e (P.det.toHeader kg.1.1) enc' h
  have hT := hpin.1.choose_spec.choose_spec.1
  by_cases hsent : phaseSent e .encaps1 s
  · have hA := not_runsPhase_of_phaseSent auth e hT .encaps1 hsent true
    have hB := not_runsPhase_of_phaseSent auth e hT .encaps1 hsent false
    simp only [GameState.stateAt, Bool.false_eq_true, ↓reduceIte] at hA hB
    rw [pinnedImpl_run_eq_of_not_runs_encaps1 auth sampleInitKey e (some kg) (some enc) none
      mode t s hA hB] at hres
    refine ⟨pinnedImpl_preserves_pinnedInv auth sampleInitKey hSound e kg hkg' none
      (fun _ h => by cases h) mode t s hpin res hres, fun hns => ?_⟩
    exact absurd (phaseSent_preserved e .encaps1 _ _
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (SCKAScheme.challOf_recordsChallenges _) t s hsent res hres) hns
  · have hall := hfresh hsent
    refine ⟨PinnedInv.weaken auth e (pinnedImpl_preserves_pinnedInv auth sampleInitKey
      hSound e kg hkg' (some enc)
      (fun _ h => by cases h; exact henc' enc henc) mode t s (hall enc henc) res hres),
      fun hns enc' henc'' => ?_⟩
    by_cases huse : usesPhase e .encaps1 t s = true
    · exact absurd (phaseSent_of_usesPhase auth sampleInitKey e .encaps1 (some kg) (some enc)
        mode he' t s huse res hres hstop) hns
    · rw [pinnedImpl_run_eq_of_not_uses_encaps1 auth sampleInitKey e (some kg) enc enc' mode
        t s (Bool.eq_false_iff.mpr huse)] at hres
      exact pinnedImpl_preserves_pinnedInv auth sampleInitKey hSound e kg hkg' (some enc')
        (fun _ h => by cases h; exact henc' enc' henc'')
        mode t s (hall enc' henc'') res hres

/-! ### The deferrals

The two samples of `e` move from the start of the run to their protocol calls: first the sample
of first-stage encapsulation, for each possible pinned key pair, and then the sample of key
generation.
-/

include hSound in
/-- Drawing the key pair of `e` before the run, or at its key generation, gives stopped games
that accept equally often. -/
private theorem stoppedRun_keygen_deferred (he' : e' = e ∨ e' = e + 1) (mode : ℕ → Bool)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (do
      let kg ← P.det.toRandLeak.keygenRleak
      stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) none mode) e' adv ik)}[x = true] =
    Pr{let x ← stoppedGame auth (pinnedImpl auth sampleInitKey e none none mode) e' adv
        ik}[x = true] :=
  stoppedRun_sample_once_eq P.det.toRandLeak.keygenRleak
    (fun kg => pinnedImpl auth sampleInitKey e (some kg) none mode)
    (pinnedImpl auth sampleInitKey e none none mode) (SCKAScheme.isExposed e')
    (Inv auth) (phaseSent e .keygen) (usesPhase e .keygen)
    (fun kg hkg t s hs res hres _ => pinnedImpl_preserves_Inv auth sampleInitKey hSound e kg (by
        rw [← P.det.toRandLeak.keygen_fst]
        exact (mem_support_bind_iff _ _ _).mpr ⟨_, hkg, by simp only [MonadAttach.support_pure,
            Set.mem_singleton_iff]⟩) mode t s hs res hres)
    (fun _ _ t s _ hu res hres _ => phaseSent_preserved e .keygen _ _
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (SCKAScheme.challOf_recordsChallenges _) t s hu res hres)
    (fun t s _ hh kg _ kg' _ => ToVCVio.evalDistEq_of_eq
      (pinnedImpl_run_eq_of_not_uses_keygen auth sampleInitKey e kg kg' none mode t s hh))
    (fun t _ hs hu => usesPhase_eq_false_of_phaseSent auth e hs.1.choose_spec.choose_spec
      .keygen hu t)
    (fun _ _ t s _ hh res hres hstop => phaseSent_of_usesPhase auth sampleInitKey e .keygen _ _
      mode he' t s hh res hres hstop)
    (fun t s _ => pinnedImpl_sample_keygen_eq auth sampleInitKey e none mode t s)
    adv _ (Inv_initGameState auth ik)

include hSound in
/-- For a possible pinned key pair `kg`, drawing the sample of the first-stage encapsulation of
`e` before the run, or at its protocol call, gives stopped games that accept equally often. -/
private theorem stoppedRun_encaps1_deferred (he' : e' = e ∨ e' = e + 1)
    (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (hkg : kg ∈ support P.det.toRandLeak.keygenRleak) (mode : ℕ → Bool)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (do
      let enc ← P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1)
      stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) (some enc) mode) e' adv
        ik)}[x = true] =
    Pr{let x ← stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) none mode) e' adv
        ik}[x = true] :=
  stoppedRun_sample_once_eq (P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1))
    (fun enc => pinnedImpl auth sampleInitKey e (some kg) (some enc) mode)
    (pinnedImpl auth sampleInitKey e (some kg) none mode) (SCKAScheme.isExposed e')
    (encapsDeferralInv auth e kg) (phaseSent e .encaps1) (usesPhase e .encaps1)
    (fun enc henc t s hs res hres hstop => encapsDeferralInv_preserved auth sampleInitKey
      hSound e kg hkg enc henc mode he' t s hs res hres hstop)
    (fun _ _ t s _ hu res hres _ => phaseSent_preserved e .encaps1 _ _
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
      (SCKAScheme.challOf_recordsChallenges _) t s hu res hres)
    (fun t s _ hh enc _ enc' _ => ToVCVio.evalDistEq_of_eq
      (pinnedImpl_run_eq_of_not_uses_encaps1 auth sampleInitKey e (some kg) enc enc' mode t s
        hh))
    (fun t _ hs hu => usesPhase_eq_false_of_phaseSent auth e
      hs.1.1.choose_spec.choose_spec.1 .encaps1 hu t)
    (fun _ _ t s _ hh res hres hstop => phaseSent_of_usesPhase auth sampleInitKey e .encaps1 _ _
      mode he' t s hh res hres hstop)
    (fun t _ hs => pinnedImpl_sample_encaps1_eq auth sampleInitKey e kg hs.1 mode t)
    adv _ (encapsDeferralInv_initState auth e kg ik)

include hSound in
/-- If the stream decoders are sound, the pinned game of a sampled KEM material accepts as often as
the ideal game, for each challenge mode, both stopped at `e'`, for `e' = e` or `e' = e + 1`. -/
theorem stoppedRun_material_deferred (he' : e' = e ∨ e' = e + 1) (mode : ℕ → Bool)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (do
      let kemMat ← sampleMaterial
      stoppedGame auth (pinnedImpl auth sampleInitKey e (some kemMat.kg) (some kemMat.enc) mode)
        e' adv ik)}[x = true] =
    Pr{let x ← stoppedGame auth (idealImpl auth sampleInitKey mode) e' adv ik}[x = true] := by
  rw [← pinnedImpl_none_none auth sampleInitKey e mode,
    ← stoppedRun_keygen_deferred auth sampleInitKey hSound e he' mode adv ik]
  simp only [sampleMaterial, bind_assoc, pure_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun kg hkg => ?_
  simpa only [map_bind] using stoppedRun_encaps1_deferred auth sampleInitKey hSound e he' kg hkg
    mode adv ik

end Oracles

end SPQR
