/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedReplay

/-!
# Adaptive observation reconstruction before target exposure

All security queries commute with the target mask when an exposing reply is suppressed.
The suffix-length invariant lifts these query identities to arbitrary adaptive adversaries.
This is an observation-reconstruction result, not a bound on secrecy advantage.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Every security query reconstructs its permitted response and masked successor on the
masked tape, suppressing a response that exposes the positive target. -/
theorem recordedGame_query_stopped_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) {t : ℕ} (ht : 0 < t) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    stopGameOutput t <$> (recordedGameImpl leak hDet ecEk ecCt b query).run
      (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b query).run z) := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · apply stopped_mask_of_mask
      rw [recordedGame_unif_run, recordedGame_unif_run]
      simp only [Functor.map_map, EvalDistEq.refl]
    · cases u
      exact stopped_mask_of_mask _ _ _ _
        (recordedGame_sendA_mask leak hDet ecEk ecCt b t fill z hlen)
    · cases u
      exact stopped_mask_of_mask _ _ _ _
        (recordedGame_sendB_mask leak hDet ecEk ecCt b t fill z hlen)
    · exact stopped_mask_of_mask _ _ _ _
        (recordedGame_recvA_mask leak hDet ecEk ecCt b t n fill z)
    · exact stopped_mask_of_mask _ _ _ _
        (recordedGame_recvB_mask leak hDet ecEk ecCt b t n fill z)
  · cases u
    exact recordedGame_leakA_stopped_mask leak hDet ecEk ecCt b ht fill z hlen
  · cases u
    exact recordedGame_leakB_stopped_mask leak hDet ecEk ecCt b ht fill z hlen
  · exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill (.challenge e) z
  · cases u
    exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill .corruptA z
  · cases u
    exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill .corruptB z

/-- The generic stopped interpreter suppresses exactly the exposing responses specified by
`stopGameOutput`. -/
theorem stoppedRecordedQuery_eq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : ℕ)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    ((stopOnState (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => decide (t ∈ z.1.exposed)) query).run).run z =
      stopGameOutput t <$> (recordedGameImpl leak hDet ecEk ecCt b query).run z := by
  simp only [stopOnState, StateT.run, OptionT.run, decide_eq_true_eq,
    map_eq_bind_pure_comp]
  rfl

/-- Before an exposing response is revealed, an arbitrary adaptive adversary has exactly
the same acceptance probability on the original and target-masked completed games. -/
theorem maskedStoppedRun_probability {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) {t : ℕ} (ht : 0 < t) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    Pr{let x ← (stoppedRun (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => decide (t ∈ z.1.exposed)) adv (maskGame t fill z))}[x = true] =
      Pr{let x ← (stoppedRun (recordedGameImpl leak hDet ecEk ecCt b)
        (fun z => decide (t ∈ z.1.exposed)) adv z)}[x = true] := by
  apply prEvent_optionRun_eq_of_state_map
    (stopOnState (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => decide (t ∈ z.1.exposed))) _ (maskGame t fill)
    (fun z => z.2.2.1.length = z.2.1.remaining) _ _ adv z hlen
  · intro query z hz w hw _
    rw [stoppedRecordedQuery_eq, support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact recordedGame_preserves_length leak hDet ecEk ecCt b query z hz v hv
  · intro query z hz
    rw [stoppedRecordedQuery_eq, stoppedRecordedQuery_eq]
    exact recordedGame_query_stopped_mask leak hDet ecEk ecCt b ht fill query z hz

end oppRkemCKA.rleakSampler
