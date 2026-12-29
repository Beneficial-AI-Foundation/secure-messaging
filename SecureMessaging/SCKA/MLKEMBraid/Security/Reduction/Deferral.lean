/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Simulation

/-!
# Deferring the KEM samples of an epoch

This module proves that drawing the KEM samples of an epoch before the run, or at the protocol
calls that use them, gives stopped games that accept equally often.

Fix an epoch `e` and a *stopping epoch* `e' ∈ P.secretSpan e`: `e`, or under the keyed policy also
`e + 1`. The two Braid games differ only in when they draw the KEM samples for `e`.

- In the *ideal game* (`idealImpl`), key generation and first-stage encapsulation at `e`
  draw fresh coins when the protocol invokes them.
- The *pinned game* generates the key pair and runs first-stage encapsulation on the resulting
  public-key header in advance (`sampleMaterial`). Its oracles (`pinnedImpl`) use these outputs
  and their disclosed coins at `e`.

Both games run the same adversary from the same initial key and return `false` at the first
exposure of `e'`. A common *challenge mode* selects the epochs at which eligible challenges
return uniform keys. Other eligible challenges return recorded keys.

**Main result** (`stoppedRun_material_deferred`). If the stream decoders are sound, then for
every adversary, initial key and challenge mode,

`Pr[pinned game = true] = Pr[ideal game = true]`.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open SCKAScheme.sckaSecuritySpec SCKAScheme.sckaCorrectnessSpec

namespace Braid.Security

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)
  (e : ℕ) {e' : ℕ}

/-! ### Sampling phases -/

/-- The two sampling phases of an epoch. -/
private inductive Phase where
  /-- The key generation, run by the generator of the epoch. -/
  | keygen
  /-- The first-stage encapsulation, run by the peer of the generator. -/
  | encaps1
  deriving DecidableEq

/-- Whether a send from the state `st` runs `phase` at the epoch `e`. -/
private def runsPhase (phase : Phase) : PartyState P AuthState → Bool
  | .keysUnsampled t _ => decide (phase = .keygen ∧ t = e)
  | .headerReceived t _ _ _ => decide (phase = .encaps1 ∧ t = e)
  | _ => false

/-- Message type sent by each sampling phase. -/
private def phaseType (phase : Phase) : MessageType :=
  match phase with
  | .keygen => .hdr
  | .encaps1 => .ct1

/-- A party has recorded a chunk of the message type for this phase at epoch `e`. -/
private def phaseSent (phase : Phase) (s : GameState P AuthState) : Prop :=
  ∃ party n chunk tsnd, n ≤ s.countAt party ∧
    s.messagesAt party n = some (⟨e, phaseType phase, some chunk⟩, tsnd)

/-- Whether an ordinary or permitted leaking send runs this phase at epoch `e`. -/
private def usesPhase (phase : Phase) (t : (securitySpec P AuthState).Domain)
    (s : GameState P AuthState) : Bool :=
  match t with
  | OCorrectness OSendA => runsPhase e phase s.stA
  | OCorrectness OSendB => runsPhase e phase s.stB
  | OSendArleak => runsPhase e phase s.stA && decide (P.secretSpan e ∩ s.challenged = ∅)
  | OSendBrleak => runsPhase e phase s.stB && decide (P.secretSpan e ∩ s.challenged = ∅)
  | _ => false

/-- A send generates keys for `e` exactly from `keysUnsampled` at `e`. -/
private theorem runsPhase_keygen_iff (st : PartyState P AuthState) :
    runsPhase e .keygen st = true ↔ ∃ t a, st = .keysUnsampled t a ∧ t = e := by
  cases st <;> simp only [runsPhase, true_and, decide_eq_true_eq, ↓existsAndEq,
      State.keysUnsampled.injEq, and_true, exists_and_left, Bool.false_eq_true, reduceCtorEq,
      exists_false, false_and, decide_false]

/-- A send runs first-stage encapsulation for `e` exactly from `headerReceived` at `e`. -/
private theorem runsPhase_encaps1_iff (st : PartyState P AuthState) :
    runsPhase e .encaps1 st = true ↔
      ∃ t a hdr dec, st = .headerReceived t a hdr dec ∧ t = e := by
  cases st <;> simp only [runsPhase, reduceCtorEq, false_and, decide_false, Bool.false_eq_true,
      ↓existsAndEq, and_true, exists_false, true_and, decide_eq_true_eq, State.headerReceived.injEq,
      exists_and_left]

/-! ### Sends that do not use a pinned sample -/

/-- A leaking send from a state that does not run the key generation of `e` is the same
computation for every pinned key pair. -/
private theorem sendRleakWith_pinOps_kg_irrel (kg? kg?' : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (st : PartyState P AuthState) (h : runsPhase e .keygen st = false) :
    sendRleakWith auth (pinOps kg? enc? e) st =
      sendRleakWith auth (pinOps kg?' enc? e) st := by
  cases st
  case keysUnsampled t a =>
    have hne : t ≠ e := by simpa only [ne_eq, runsPhase, true_and, decide_eq_false_iff_not] using h
    simp only [sendRleakWith, pinOps_keygenRleak_of_ne _ _ _ hne]
  all_goals rfl

/-- The version of `sendRleakWith_pinOps_kg_irrel` for first-stage encapsulation. -/
private theorem sendRleakWith_pinOps_enc_irrel (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? enc?' : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (st : PartyState P AuthState) (h : runsPhase e .encaps1 st = false) :
    sendRleakWith auth (pinOps kg? enc? e) st =
      sendRleakWith auth (pinOps kg? enc?' e) st := by
  cases st
  case headerReceived t a hdr dec =>
    have hne : t ≠ e := by simpa only [ne_eq, runsPhase, true_and, decide_eq_false_iff_not] using h
    simp only [sendRleakWith, pinOps_encaps1Rleak_of_ne _ _ _ hne]
  all_goals rfl

/-- The message of a send that runs `phase` at `e` has the epoch `e` and the type of `phase`. -/
private theorem sendWith_phase_msg (ops : Ops P) (phase : Phase) {st : PartyState P AuthState}
    (hrun : runsPhase e phase st = true) {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth ops st)) :
    ∃ chunk, r.msg = ⟨e, phaseType phase, some chunk⟩ := by
  cases phase
  · obtain ⟨t, a, rfl, rfl⟩ := (runsPhase_keygen_iff e st).mp hrun
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff,
      mem_support_pure_iff] at hr
    obtain ⟨x, ⟨⟨⟨pk, sk⟩, rnd⟩, -, rfl⟩, rfl⟩ := hr
    exact ⟨_, rfl⟩
  · obtain ⟨t, a, hdr, dec, rfl, rfl⟩ := (runsPhase_encaps1_iff e st).mp hrun
    simp only [sendWith, sendRleakWith, support_map, Set.mem_image, mem_support_bind_iff,
      mem_support_pure_iff] at hr
    obtain ⟨x, ⟨⟨⟨es, c1, k⟩, rnd⟩, -, rfl⟩, rfl⟩ := hr
    exact ⟨_, rfl⟩

/-- A leaking send that runs `phase` at `e` exposes the epochs `P.secretSpan e`. -/
private theorem rleak_of_runsPhase (phase : Phase) {st : PartyState P AuthState}
    (hrun : runsPhase e phase st = true)
    (rand : Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :
    (vuln P AuthState).rleak st rand = P.secretSpan e := by
  cases phase
  · obtain ⟨t, a, rfl, rfl⟩ := (runsPhase_keygen_iff e st).mp hrun
    rfl
  · obtain ⟨t, a, hdr, dec, rfl, rfl⟩ := (runsPhase_encaps1_iff e st).mp hrun
    rfl

/-- Pinning only key generation to a possible key pair preserves `OpsPossible`. -/
private theorem opsPossible_pinOps_kg (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (hkg : kg.1 ∈ support P.kem.keygen) : OpsPossible P (pinOps (some kg) none e) := by
  refine ⟨fun t out hout => ?_, fun t hdr out hout => ?_, fun _ => rfl⟩
  · by_cases ht : t = e
    · subst ht
      simp only [pinOps_keygenRleak_self, Option.elim, mem_support_pure_iff] at hout
      exact hout ▸ hkg
    · rw [pinOps_keygenRleak_of_ne _ _ _ ht] at hout
      exact opsPossible_real.1 t out hout
  · by_cases ht : t = e
    · subst ht
      simp only [pinOps_encaps1Rleak_self, Option.elim] at hout
      exact opsPossible_real.2.1 t hdr out hout
    · rw [pinOps_encaps1Rleak_of_ne _ _ _ ht] at hout
      exact opsPossible_real.2.1 t hdr out hout

/-! ### Each sample is used at most once -/

/-- Every query of the security oracles preserves `phaseSent e phase`, if ordinary sends are leaking
sends with the coins discarded and the challenge oracle records challenges. -/
private theorem phaseSent_preserved [DecidableEq P.EpochKey] (phase : Phase)
    (schemeOf : GameState P AuthState → SCKAScheme ProbComp InitKey (PartyState P AuthState)
      (PartyState P AuthState) P.EpochKey (Message P.Sym)
      (Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand))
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

/-- Under the transcript invariant, neither party can repeat a recorded phase at `e`. -/
private theorem not_runsPhase_of_phaseSent {ik : InitKey}
    {T : ℕ → Braid.EpochTranscript P.toParameters} {s : GameState P AuthState}
    {D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop}
    (hT : Braid.TranscriptInv auth D ik T s)
    (phase : Phase) (hsent : phaseSent e phase s) (party : Bool) :
    runsPhase e phase (s.stateAt party) = false := by
  obtain ⟨p', n, chunk, tsnd, -, hm⟩ := hsent
  have hmsg := hT.messages p' n _ tsnd hm
  have hloc := hT.local auth party
  cases phase
  · simp only [phaseType, Braid.MessagePayloadInv] at hmsg
    obtain ⟨pk, sk, i, hkp, -⟩ := hmsg
    cases hst : s.stateAt party
    all_goals try rfl
    case keysUnsampled t a =>
      rw [hst] at hloc
      simp only [Braid.LocalPayloadInv] at hloc
      obtain ⟨-, hnone, -⟩ := hloc
      simp only [runsPhase, decide_eq_false_iff_not, not_and, true_implies]
      intro he
      rw [he, hkp] at hnone
      cases hnone
  · simp only [phaseType, Braid.MessagePayloadInv] at hmsg
    obtain ⟨es, ct1, key, i, hc, -⟩ := hmsg
    cases hst : s.stateAt party
    all_goals try rfl
    case headerReceived t a hdr dec =>
      rw [hst] at hloc
      simp only [Braid.LocalPayloadInv] at hloc
      obtain ⟨-, hnone, -⟩ := hloc
      simp only [runsPhase, decide_eq_false_iff_not, not_and, true_implies]
      intro he
      rw [he, hc] at hnone
      cases hnone

/-- Under the transcript invariant, no query can reuse a recorded phase's sample at `e`. -/
private theorem usesPhase_eq_false_of_phaseSent {ik : InitKey}
    {T : ℕ → Braid.EpochTranscript P.toParameters} {s : GameState P AuthState}
    {D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop}
    (hT : Braid.TranscriptInv auth D ik T s)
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
  all_goals simp only [usesPhase, hA, Bool.false_and, hB]

/-! ### Drawing a sample before a send -/

/-- Sampling and pinning the key pair for `e` before a leaking send preserves its distribution. -/
private theorem sendRleakWith_sample_keygen
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (st : PartyState P AuthState) :
    (do
      let kg ← P.irl.keygenRleak
      sendRleakWith auth (pinOps (some kg) enc? e) st) =ᵈ
    sendRleakWith auth (pinOps none enc? e) st := by
  cases st
  case keysUnsampled t a =>
    by_cases he : t = e
    · subst he
      refine ToVCVio.evalDistEq_of_eq ?_
      simp only [sendRleakWith, pinOps_keygenRleak_self, Option.elim, pure_bind]
    · simp only [sendRleakWith, pinOps_keygenRleak_of_ne _ _ _ he]
      exact OracleComp.EvalDistEq.bind_const_of_support P.irl.keygenRleak fun _ _ => rfl
  all_goals exact OracleComp.EvalDistEq.bind_const_of_support P.irl.keygenRleak fun _ _ => rfl

/-- The version of `sendRleakWith_sample_keygen` for first-stage encapsulation, assuming the
send uses the pinned public-key header whenever it encapsulates at `e`. -/
private theorem sendRleakWith_sample_encaps1 (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (st : PartyState P AuthState)
    (hhdr : ∀ t a hdr dec, st = .headerReceived t a hdr dec → t = e →
      hdr = P.inc.toHeader kg.1.1) :
    (do
      let enc ← P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)
      sendRleakWith auth (pinOps (some kg) (some enc) e) st) =ᵈ
    sendRleakWith auth (pinOps (some kg) none e) st := by
  cases st
  case headerReceived t a hdr dec =>
    by_cases he : t = e
    · have hh := hhdr t a hdr dec rfl he
      subst he
      refine ToVCVio.evalDistEq_of_eq ?_
      simp only [sendRleakWith, pinOps_encaps1Rleak_self, Option.elim, hh, pure_bind]
    · simp only [sendRleakWith, pinOps_encaps1Rleak_of_ne _ _ _ he]
      exact OracleComp.EvalDistEq.bind_const_of_support _ fun _ _ => rfl
  all_goals exact OracleComp.EvalDistEq.bind_const_of_support _ fun _ _ => rfl

/-! ### Invariant for deferring first-stage encapsulation -/

/-- Removing the constraint on first-stage encapsulation preserves `PinnedInv`. -/
private theorem PinnedInv.weaken {kg? : Option (P.PK × P.SK)} {enc₀ : P.inc.St × P.inc.C₁ × P.K}
    {s : GameState P AuthState} (h : PinnedInv auth kg? (some enc₀) e s) :
    PinnedInv auth kg? none e s :=
  let ⟨ik, T, hT, hpin⟩ := h
  ⟨ik, T, hT, hpin.1, fun _ _ _ h => by cases h⟩

/-- `PinnedInv` holds for the pinned key pair and, until first-stage encapsulation at `e`,
also for every possible encapsulation on its public-key header. -/
private def encapsDeferralInv (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (s : GameState P AuthState) : Prop :=
  PinnedInv auth (some kg.1) none e s ∧
    (¬ phaseSent e .encaps1 s →
      ∀ enc ∈ support (P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)),
        PinnedInv auth (some kg.1) (some enc.1) e s)

/-- The initial game state satisfies `encapsDeferralInv`. -/
private theorem encapsDeferralInv_initState (kg : (P.PK × P.SK) × P.irl.KeygenRand) (ik : InitKey) :
    encapsDeferralInv auth e kg (initState auth ik) :=
  ⟨pinnedInv_initState auth _ _ e ik, fun _ _ _ => pinnedInv_initState auth _ _ e ik⟩

section Oracles

/-! ### Queries that do not use a pinned sample -/

/-- An ordinary send that skips key generation at `e` is independent of the pinned key pair. -/
private theorem schemeWith_pinOps_kg_irrel_sendA
    (kg? kg?' : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (s : GameState P AuthState)
    (st : PartyState P AuthState) (h : runsPhase e .keygen st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendA st =
      (schemeWith auth (idealOps (pinOps kg?' enc? e) s) sampleInitKey).sendA st := by
  simp only [schemeWith, sendWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_kg_irrel auth e kg? kg?' enc? st h]

/-- The version of `schemeWith_pinOps_kg_irrel_sendA` for first-stage encapsulation. -/
private theorem schemeWith_pinOps_enc_irrel_sendA (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? enc?' : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (s : GameState P AuthState) (st : PartyState P AuthState)
    (h : runsPhase e .encaps1 st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendA st =
      (schemeWith auth (idealOps (pinOps kg? enc?' e) s) sampleInitKey).sendA st := by
  simp only [schemeWith, sendWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_enc_irrel auth e kg? enc? enc?' st h]

/-- The version of `schemeWith_pinOps_enc_irrel_sendA` for the leaking send. -/
private theorem schemeWith_pinOps_enc_irrel_sendArleak
    (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? enc?' : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (s : GameState P AuthState) (st : PartyState P AuthState)
    (h : runsPhase e .encaps1 st = false) :
    (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey).sendArleak st =
      (schemeWith auth (idealOps (pinOps kg? enc?' e) s) sampleInitKey).sendArleak st := by
  simp only [schemeWith, sendRleakWith_idealOps,
    sendRleakWith_pinOps_enc_irrel auth e kg? enc? enc?' st h]

variable [DecidableEq P.EpochKey]

/-- An ordinary send that runs a sampling phase at `e` records its message. -/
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

/-- A permitted leaking send that runs a sampling phase at `e` exposes `P.secretSpan e`. -/
private theorem exposed_of_sendRleak_phase (ops : Ops P) (phase : Phase) (party : Bool)
    (he' : e' ∈ P.secretSpan e) (s : GameState P AuthState)
    (hrun : runsPhase e phase (s.stateAt party) = true)
    (hc : P.secretSpan e ∩ s.challenged = ∅)
    (res : Option (ℕ × Option ℕ × Message P.Sym ×
      Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand) × GameState P AuthState)
    (hres : res ∈ support ((SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
      (schemeWith auth ops sampleInitKey) party ()).run s)) :
    e' ∈ res.2.exposed := by
  rw [oracleSendRleak_schemeWith_run, support_map] at hres
  obtain ⟨⟨r, rand⟩, -, rfl⟩ := hres
  have hleak := rleak_of_runsPhase e phase hrun rand
  dsimp only
  rw [hleak, hc]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.mem_union, he', or_true]

/-- A leaking-send query of `party` that does not run the key generation of `e`, or that is
rejected, is the same computation for every pinned key pair. -/
private theorem oracleSendRleak_pinned_keygen_irrel (party : Bool)
    (kg kg' : (P.PK × P.SK) × P.irl.KeygenRand)
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (s : GameState P AuthState)
    (h : (runsPhase e .keygen (s.stateAt party) &&
      decide (P.secretSpan e ∩ s.challenged = ∅)) = false) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps (some kg) enc? e) s) sampleInitKey) party ()).run s =
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps (some kg') enc? e) s) sampleInitKey) party
        ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, sendRleakWith_idealOps,
    sendRleakWith_idealOps]
  by_cases hrun : runsPhase e .keygen (s.stateAt party) = true
  · have hc : P.secretSpan e ∩ s.challenged ≠ ∅ := by simpa only [ne_eq,
      Finset.ne_empty_iff_nonempty, hrun, Bool.true_and, decide_eq_false_iff_not] using h
    obtain ⟨t, a, hst, rfl⟩ := (runsPhase_keygen_iff e (s.stateAt party)).mp hrun
    simp only [vuln, State.epoch, State.samplesRand, hst, ↓reduceIte, ne_eq, hc, not_false_eq_true,
        sendRleakWith_pinOps_keysUnsampled auth t _ enc? a rfl, map_pure]
  · rw [sendRleakWith_pinOps_kg_irrel auth e (some kg) (some kg') enc? _
      (Bool.eq_false_iff.mpr hrun)]

/-- The version of `oracleSendRleak_pinned_keygen_irrel` for first-stage encapsulation. -/
private theorem oracleSendRleak_pinned_encaps1_irrel (party : Bool)
    (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc enc' : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand) (s : GameState P AuthState)
    (h : (runsPhase e .encaps1 (s.stateAt party) &&
      decide (P.secretSpan e ∩ s.challenged = ∅)) = false) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps kg? (some enc) e) s) sampleInitKey) party ()).run s =
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith auth (idealOps (pinOps kg? (some enc') e) s) sampleInitKey) party
        ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, sendRleakWith_idealOps,
    sendRleakWith_idealOps]
  by_cases hrun : runsPhase e .encaps1 (s.stateAt party) = true
  · have hc : P.secretSpan e ∩ s.challenged ≠ ∅ := by simpa only [ne_eq,
      Finset.ne_empty_iff_nonempty, hrun, Bool.true_and, decide_eq_false_iff_not] using h
    obtain ⟨t, a, hdr, dec, hst, rfl⟩ := (runsPhase_encaps1_iff e (s.stateAt party)).mp hrun
    simp only [vuln, State.epoch, State.samplesRand, hst, ↓reduceIte, ne_eq, hc, not_false_eq_true,
        sendRleakWith_pinOps_headerReceived auth t kg? _ a hdr dec rfl, map_pure]
  · rw [sendRleakWith_pinOps_enc_irrel auth e kg? (some enc) (some enc') _
      (Bool.eq_false_iff.mpr hrun)]

/-! ### The pinned oracles -/

variable [SampleableType P.EpochKey]

/-- Ideal game oracles with optional pinned samples for key generation and first-stage
encapsulation at `e`. The mode selects which eligible challenges receive uniform keys. -/
abbrev pinnedImpl (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (mode : ℕ → Bool) :=
  SCKAScheme.modeImpl (pinnedSchemeOf auth sampleInitKey kg? enc? e) (vuln P AuthState)
    (vuln P AuthState) mode

/-- Without pinned samples, `pinnedImpl` is `idealImpl`. -/
private theorem pinnedImpl_none_none (mode : ℕ → Bool) :
    pinnedImpl auth sampleInitKey e none none mode = idealImpl auth sampleInitKey mode := by
  unfold pinnedImpl idealImpl idealSchemeOf pinnedSchemeOf
  rw [pinOps_none_none]

/-- If neither party can run first-stage encapsulation at `e` on its next send, every query
is independent of the pinned encapsulation sample. -/
private theorem pinnedImpl_run_eq_of_not_runs_encaps1
    (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? enc?' : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (mode : ℕ → Bool)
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

/-- A query that skips key generation at `e` or is rejected is independent of the pinned pair. -/
private theorem pinnedImpl_run_eq_of_not_uses_keygen (kg kg' : (P.PK × P.SK) × P.irl.KeygenRand)
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (mode : ℕ → Bool)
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
    (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc enc' : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand) (mode : ℕ → Bool)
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
    (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (mode : ℕ → Bool)
    (he' : e' ∈ P.secretSpan e)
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

/-- Sampling and pinning the key pair for `e` before a query preserves the joint distribution
of its answer and successor state. -/
private theorem pinnedImpl_sample_keygen_eq
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (mode : ℕ → Bool) (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState) :
    (do
      let kg ← P.irl.keygenRleak
      (pinnedImpl auth sampleInitKey e (some kg) enc? mode t).run s) =ᵈ
    (pinnedImpl auth sampleInitKey e none enc? mode t).run s := by
  refine SCKAScheme.securityImplAt_sample_eq _ _ _ P.irl.keygenRleak
    (fun kg s => schemeWith auth (idealOps (pinOps (some kg) enc? e) s) sampleInitKey)
    (pinnedSchemeOf auth sampleInitKey none enc? e) s
    ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) t
  all_goals
    simp only [schemeWith, sendWith, sendRleakWith_idealOps, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← bind_assoc]
    exact (sendRleakWith_sample_keygen auth e enc? _).bind_left _

/-- The version of `pinnedImpl_sample_keygen_eq` for first-stage encapsulation on the pinned
public-key header, assuming `PinnedInv` for the key pair. -/
private theorem pinnedImpl_sample_encaps1_eq (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    {s : GameState P AuthState} (hs : PinnedInv auth (some kg.1) none e s) (mode : ℕ → Bool)
    (t : (securitySpec P AuthState).Domain) :
    (do
      let enc ← P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)
      (pinnedImpl auth sampleInitKey e (some kg) (some enc) mode t).run s) =ᵈ
    (pinnedImpl auth sampleInitKey e (some kg) none mode t).run s := by
  have hhdrA : ∀ u a hdr dec, s.stA = .headerReceived u a hdr dec → u = e →
      hdr = P.inc.toHeader kg.1.1 := fun _ _ _ _ hst he =>
    PinnedInv.hdr_eq auth (pk₀ := kg.1.1) (sk₀ := kg.1.2) hs true hst he
  have hhdrB : ∀ u a hdr dec, s.stB = .headerReceived u a hdr dec → u = e →
      hdr = P.inc.toHeader kg.1.1 := fun _ _ _ _ hst he =>
    PinnedInv.hdr_eq auth (pk₀ := kg.1.1) (sk₀ := kg.1.2) hs false hst he
  refine SCKAScheme.securityImplAt_sample_eq _ _ _ (P.irl.encaps1Rleak (P.inc.toHeader kg.1.1))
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
/-- Queries preserve `PinnedInv` if the pinned key pair is possible and any pinned first-stage
sample is possible on its public-key header. -/
private theorem pinnedImpl_preserves_pinnedInv (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (hkg : kg.1 ∈ support P.kem.keygen)
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    (henc : ∀ enc, enc? = some enc →
      enc.1 ∈ support (P.inc.encaps1 (P.inc.toHeader kg.1.1)))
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
/-- If only a possible key pair is pinned, every query preserves `Inv auth`. -/
private theorem pinnedImpl_preserves_Inv (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (hkg : kg.1 ∈ support P.kem.keygen) (mode : ℕ → Bool) :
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
on the successor states in which `e'` is not exposed, for `e' ∈ P.secretSpan e`. -/
private theorem encapsDeferralInv_preserved (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (hkg : kg ∈ support P.irl.keygenRleak)
    (enc : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)
    (henc : enc ∈ support (P.irl.encaps1Rleak (P.inc.toHeader kg.1.1))) (mode : ℕ → Bool)
    (he' : e' ∈ P.secretSpan e)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (hs : encapsDeferralInv auth e kg s)
    (res : (securitySpec P AuthState).Range t × GameState P AuthState)
    (hres : res ∈ support ((pinnedImpl auth sampleInitKey e (some kg) (some enc) mode t).run s))
    (hstop : decide (e' ∈ res.2.exposed) = false) : encapsDeferralInv auth e kg res.2 := by
  obtain ⟨hpin, hfresh⟩ := hs
  have hkg' : kg.1 ∈ support P.kem.keygen := by
    rw [← P.irl.keygen_fst]
    exact (mem_support_bind_iff _ _ _).mpr ⟨_, hkg, by simp only [MonadAttach.support_pure,
        Set.mem_singleton_iff]⟩
  have henc' : ∀ enc', enc' ∈ support (P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)) →
      enc'.1 ∈ support (P.inc.encaps1 (P.inc.toHeader kg.1.1)) := fun enc' h =>
    (opsPossible_real (P := P)).2.1 e (P.inc.toHeader kg.1.1) enc' h
  have hT := hpin.choose_spec.choose_spec.1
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

/-! ### Deferring the samples in the stopped game -/

include hSound in
/-- Deferring key generation at `e` preserves the stopped game's acceptance probability. -/
private theorem stoppedRun_keygen_deferred (he' : e' ∈ P.secretSpan e) (mode : ℕ → Bool)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (do
      let kg ← P.irl.keygenRleak
      stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) none mode) e' adv ik)}[x = true] =
    Pr{let x ← stoppedGame auth (pinnedImpl auth sampleInitKey e none none mode) e' adv
        ik}[x = true] :=
  stoppedRun_sample_once_eq P.irl.keygenRleak
    (fun kg => pinnedImpl auth sampleInitKey e (some kg) none mode)
    (pinnedImpl auth sampleInitKey e none none mode) (SCKAScheme.isExposed e')
    (Inv auth) (phaseSent e .keygen) (usesPhase e .keygen)
    (fun kg hkg t s hs res hres _ => pinnedImpl_preserves_Inv auth sampleInitKey hSound e kg (by
        rw [← P.irl.keygen_fst]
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
/-- For a possible pinned key pair, deferring first-stage encapsulation at `e` preserves the
stopped game's acceptance probability. -/
private theorem stoppedRun_encaps1_deferred (he' : e' ∈ P.secretSpan e)
    (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (hkg : kg ∈ support P.irl.keygenRleak) (mode : ℕ → Bool)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (do
      let enc ← P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)
      stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) (some enc) mode) e' adv
        ik)}[x = true] =
    Pr{let x ← stoppedGame auth (pinnedImpl auth sampleInitKey e (some kg) none mode) e' adv
        ik}[x = true] :=
  stoppedRun_sample_once_eq (P.irl.encaps1Rleak (P.inc.toHeader kg.1.1))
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
      hs.1.choose_spec.choose_spec.1 .encaps1 hu t)
    (fun _ _ t s _ hh res hres hstop => phaseSent_of_usesPhase auth sampleInitKey e .encaps1 _ _
      mode he' t s hh res hres hstop)
    (fun t _ hs => pinnedImpl_sample_encaps1_eq auth sampleInitKey e kg hs.1 mode t)
    adv _ (encapsDeferralInv_initState auth e kg ik)

include hSound in
/-- With sound stream decoders, sampling the KEM material for `e` in advance preserves the ideal
game's acceptance probability for any challenge mode and stopping epoch `e' ∈ P.secretSpan e`. -/
theorem stoppedRun_material_deferred (he' : e' ∈ P.secretSpan e) (mode : ℕ → Bool)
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

end Braid.Security
