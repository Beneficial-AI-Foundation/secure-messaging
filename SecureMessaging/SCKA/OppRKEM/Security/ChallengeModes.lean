/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedAdaptive

/-!
# Epoch-dependent challenge modes

A mode assigns a real or random response to each challenge epoch. Other queries are unchanged.
The stopped masking identity holds for every mode, including modes used in successive hybrids.
Initialization is part of the tape observation and commutes with masking the bootstrap pair.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Select the challenge bit for a query; non-challenge queries use the real-game handler. -/
def challengeBit (mode : ℕ → Bool) :
    (sckaSecuritySpec Unit Unit Unit Unit Unit).Domain → Bool
  | .inl (.inl (.inr e)) => mode e
  | _ => false

/-- The recorded game with an independently specified real/random mode at each epoch. -/
def recordedModeImpl {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (mode : ℕ → Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  fun query => recordedGameImpl leak hDet ecEk ecCt (challengeBit mode query) query

/-- A constant mode recovers the corresponding fixed-bit recorded game. -/
theorem recordedModeImpl_const {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    recordedModeImpl leak hDet ecEk ecCt (fun _ => b) =
      recordedGameImpl leak hDet ecEk ecCt b := by
  funext query z
  change (recordedGameImpl leak hDet ecEk ecCt
    (challengeBit (fun _ => b) query) query).run z =
      (recordedGameImpl leak hDet ecEk ecCt b query).run z
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · rw [recordedGame_unif_run, recordedGame_unif_run]
    · cases u; rw [recordedGame_sendA_run, recordedGame_sendA_run]
    · cases u; rw [recordedGame_sendB_run, recordedGame_sendB_run]
    · rfl
    · rfl
  · cases u; rw [recordedGame_leakA_run, recordedGame_leakA_run]
  · cases u; rw [recordedGame_leakB_run, recordedGame_leakB_run]
  · rfl
  · cases u; rfl
  · cases u; rfl

/-- Stopping a mode-dependent query suppresses its response precisely at target exposure. -/
theorem stoppedModeQuery_eq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    ((stopOnState (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed)) query).run).run z =
      stopGameOutput t <$> (recordedGameImpl leak hDet ecEk ecCt
        (challengeBit mode query) query).run z := by
  simp only [stopOnState, StateT.run, OptionT.run, decide_eq_true_eq,
    map_eq_bind_pure_comp]
  rfl

/-- Before exposure, masking preserves the acceptance probability under every challenge mode. -/
theorem maskedModeStoppedRun_probability {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed)) adv (maskGame t fill z))}[x = true] =
      Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
        (fun z => decide (t ∈ z.1.exposed)) adv z)}[x = true] := by
  apply prEvent_optionRun_eq_of_state_map
    (stopOnState (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed))) _ (maskGame t fill)
    (fun z => z.2.2.1.length = z.2.1.remaining) _ _ adv z hlen
  · intro query z hz w hw _
    rw [stoppedModeQuery_eq, support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact recordedGame_preserves_length leak hDet ecEk ecCt _ query z hz v hv
  · intro query z hz
    rw [stoppedModeQuery_eq, stoppedModeQuery_eq]
    exact recordedGame_query_stopped_mask leak hDet ecEk ecCt _ ht fill query z hz

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialize protocol and sampler from a tape, using its length as the primitive budget. -/
def recordedTapeState {RKey REnc : Type} (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (initGameState (initialState .A (tape.par, tape.initial))
    (initialState .B (tape.par, tape.initial)), completedFromTape tape tape.rounds.length)

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialized tape states always satisfy the suffix-length invariant. -/
theorem recordedTapeState_length {RKey REnc : Type}
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    (recordedTapeState (Sym := Sym) tape).2.2.1.length =
      (recordedTapeState (Sym := Sym) tape).2.1.remaining := rfl

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialization and target masking commute, including the bootstrap secret key. -/
theorem recordedTapeState_mask {RKey REnc : Type} (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    recordedTapeState (Sym := Sym) (maskTape t fill tape) =
      maskGame t fill (recordedTapeState tape) := by
  simp only [recordedTapeState, maskTape, maskRoundsFrom_length]
  rw [initGameState_mask]
  exact congrArg (fun c => (maskProtocol t fill.secret
    (initGameState (initialState .A (tape.par, tape.initial))
      (initialState .B (tape.par, tape.initial))), c))
    (completedFromTape_mask t fill tape tape.rounds.length)

/-- Observe a complete initialized tape under an epoch-dependent challenge mode. -/
def recordedTapeRun {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  (simulateQ (recordedModeImpl leak hDet ecEk ecCt mode) adv).run' (recordedTapeState tape)

/-- Observe an initialized tape, suppressing the first response exposing the target epoch. -/
def recordedStoppedTapeRun {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
    (fun z => decide (t ∈ z.1.exposed)) adv (recordedTapeState tape)

/-- Masking preserves the stopped observation of every initialized tape and challenge mode. -/
theorem recordedStoppedTapeRun_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    Pr{let x ← (recordedStoppedTapeRun leak hDet ecEk ecCt mode t adv
      (maskTape t fill tape))}[x = true] =
      Pr{let x ← recordedStoppedTapeRun leak hDet ecEk ecCt mode t adv tape}[x = true] := by
  unfold recordedStoppedTapeRun
  rw [recordedTapeState_mask]
  exact maskedModeStoppedRun_probability leak hDet ecEk ecCt mode ht fill adv _ rfl

/-- The tape observer with a constant mode has the actual game's fixed-bit distribution. -/
theorem recordedTapeRun_eq_actual {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    chainTapeRleak leak .A q >>= recordedTapeRun leak hDet ecEk ecCt (fun _ => b) adv =ᵈ
      securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  refine EvalDistEq.trans ?_ (recordedSecurityExp_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)
  unfold recordedSecurityExp
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun tape ht => ?_
  simp only [recordedTapeRun, recordedModeImpl_const, recordedTapeState,
    chainTapeRleak_length leak .A q tape ht, EvalDistEq.refl]

end oppRkemCKA.rleakSampler
