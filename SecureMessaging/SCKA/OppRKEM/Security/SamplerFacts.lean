/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SecureMessaging.SCKA.OppRKEM.Security.SamplerProjection
import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript

/-!
# Indexed RKEM sampler operations

These equations expose the distributions sampled by an indexed request when the protocol's
control invariant identifies the requested epoch and the corresponding empty fresh-pair slot.
-/

open OracleSpec OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K : Type}

/-- A current-epoch request uses the sampler's current fresh-pair slot. -/
theorem requestFresh_run_current {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (simulateQ (samplerFullImpl leak) (requestFresh (s.history.length + 1))).run s = (do
      let fresh ← pendingFresh leak s.role s.par s.current
      pure (some fresh, { s with current := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run,
    Nat.add_right_cancel_iff, bind_pure_comp, simulateQ_ite, simulateQ_map,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pure_bind, ite_true]
  change StateT.run (StateT.map (σ
    := SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) (m := ProbComp)
    some (fun u => (fun fresh => (fresh, { u with current := some fresh })) <$>
      pendingFresh leak u.role u.par u.current)) s = _
  simp [StateT.map, StateT.run, map_eq_bind_pure_comp]

/-- A following-epoch request uses the sampler's second fresh-pair slot. -/
theorem requestFresh_run_next {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) (h : s.remaining ≠ 0) :
    (simulateQ (samplerFullImpl leak) (requestFresh (s.history.length + 2))).run s = (do
      let fresh ← pendingFresh leak s.role.other s.par s.next
      pure (some fresh, { s with next := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run, h]

/-- A current encapsulation request completes exactly the sampler's next round. -/
theorem requestEncaps_run_current {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) (fresh
    : (EK × DK) × leak.KeygenRand)
    (h : s.remaining ≠ 0) (hfresh : s.current = some fresh) :
    (simulateQ (samplerFullImpl leak) (requestEncaps (s.history.length + 1))).run s = (do
      let round ← roundWithFresh leak s.role s.par s.peer fresh
      pure (some ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand),
    s.advance round)) := by
  simp only [requestEncaps, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run, h, hfresh]

/-- Forgetting the receiver's round record recovers the encapsulation computation with its coins. -/
theorem roundWithFresh_encaps_marginal {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand) :
    𝒟[(fun round : ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand =>
      ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand)) <$>
        roundWithFresh leak role par peer fresh] =
      𝒟[match role with
        | .A => leak.rencARleak par peer.1 fresh.1.2
        | .B => leak.rencBRleak par peer.1 fresh.1.2] := by
  cases role <;> apply evalDist_ext <;> intro out <;>
    simp only [roundWithFresh, map_eq_bind_pure_comp, bind_assoc, Function.comp_def] <;>
    rw [probOutput_bind_eq_tsum] <;>
    simp only [bind_pure_comp, map_pure, Prod.mk.eta, probOutput_map_const,
      probFailure_of_liftM_PMF, tsub_zero, one_mul]
  · rw [← probOutput_bind_eq_tsum]
    simp
  · rw [← probOutput_bind_eq_tsum]
    simp


end oppRkemCKA.rleakSampler
