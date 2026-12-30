/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript

/-!
# Indexed RKEM sampler operations

These equations expose the distributions sampled by an indexed request when the protocol's
control invariant identifies the requested epoch and the corresponding empty fresh-pair slot.
-/

@[expose] public section

open OracleSpec OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- A current-epoch request uses the sampler's current fresh-pair slot. -/
theorem requestFresh_run_current (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) :
    (simulateQ (samplerImpl rkem) (requestFresh (s.history.length + 1))).run s = (do
      let fresh ← pendingFresh rkem s.role s.par s.current
      pure (some fresh, { s with current := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [QueryImpl.mk_apply, samplerImpl, simulateQ_pure, StateT.run,
    Nat.add_right_cancel_iff, bind_pure_comp, simulateQ_ite, simulateQ_map,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pure_bind, ite_true]
  change StateT.run (StateT.map (σ := SamplerState Par EK DK CT K) (m := ProbComp)
    some (fun u => (fun fresh => (fresh, { u with current := some fresh })) <$>
      pendingFresh rkem u.role u.par u.current)) s = _
  simp [StateT.map, StateT.run, map_eq_bind_pure_comp]

/-- A following-epoch request uses the sampler's second fresh-pair slot. -/
theorem requestFresh_run_next (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) (h : s.remaining ≠ 0) :
    (simulateQ (samplerImpl rkem) (requestFresh (s.history.length + 2))).run s = (do
      let fresh ← pendingFresh rkem s.role.other s.par s.next
      pure (some fresh, { s with next := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerImpl, simulateQ_pure, StateT.run, h]

/-- A current encapsulation request completes exactly the sampler's next round. -/
theorem requestEncaps_run_current (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) (fresh : EK × DK)
    (h : s.remaining ≠ 0) (hfresh : s.current = some fresh) :
    (simulateQ (samplerImpl rkem) (requestEncaps (s.history.length + 1))).run s = (do
      let round ← roundWithFresh rkem s.role s.par s.peer fresh
      pure (some (round.ciphertext, round.senderKey, round.updated.2), s.advance round)) := by
  simp only [requestEncaps, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerImpl, simulateQ_pure, StateT.run, h, hfresh]

/-- Forgetting the receiver's round record recovers the ordinary encapsulation computation. -/
theorem roundWithFresh_encaps_marginal (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : ChainRole) (par : Par) (peer fresh : EK × DK) :
    (fun round : ChainRound EK DK CT K =>
      (round.ciphertext, round.senderKey, round.updated.2)) <$>
        roundWithFresh rkem role par peer fresh =ᵈ
      match role with
        | .A => rkem.rencA par peer.1 fresh.2
        | .B => rkem.rencB par peer.1 fresh.2 := by
  cases role <;>
    simp only [roundWithFresh, map_bind, map_pure] <;>
    refine (EvalDistEq.bind_right _ fun enc => OracleComp.EvalDistEq.bind_const _ _).trans ?_ <;>
    simp

/-- With deterministic decapsulation, a sampled round records the receiver's fixed output. -/
theorem roundWithFresh_eq_deterministic (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (role : Role) (par : Par) (peer fresh : EK × DK) :
    roundWithFresh rkem role.chainRole par peer fresh = (do
      let enc ← role.encaps rkem par peer.1 fresh.2
      let dec := role.peer.decaps rkem hDet par peer.2 enc.1 fresh.1
      pure ⟨fresh, enc.1, enc.2.1, dec.1, (dec.2, enc.2.2)⟩) := by
  cases role <;>
    simp [roundWithFresh, Role.chainRole, Role.encaps, Role.peer, Role.decaps,
      hDet.rdecA_eq, hDet.rdecB_eq]

/-- A sampled round uses a supported encapsulation and records its deterministic receiver. -/
theorem roundWithFresh_support (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (role : Role) (par : Par) (peer fresh : EK × DK)
    (round : ChainRound EK DK CT K)
    (h : round ∈ support (roundWithFresh rkem role.chainRole par peer fresh)) :
    round.fresh = fresh ∧
      (round.ciphertext, round.senderKey, round.updated.2) ∈
        support (role.encaps rkem par peer.1 fresh.2) ∧
      role.peer.decaps rkem hDet par peer.2 round.ciphertext fresh.1 =
        (round.receiverKey, round.updated.1) := by
  rw [roundWithFresh_eq_deterministic rkem hDet role par peer fresh] at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  exact ⟨rfl, henc, rfl⟩

end oppRkemCKA
