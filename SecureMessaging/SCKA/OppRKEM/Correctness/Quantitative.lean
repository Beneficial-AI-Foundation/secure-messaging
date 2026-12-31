/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Game
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# From adaptive sends to a fixed number of RKEM rounds

## Definitions

* For the Opp-RKEM-CKA scheme `Π` and an adaptive adversary `𝒜`, the SCKA correctness
  experiment `correctnessExp(Π, 𝒜)` returns `false` iff a correctness check fails.
* For a send bound `q ∈ ℕ`, the predicate `SendQueryBound 𝒜 q` requires `𝒜` to make at most
  `q` send queries to A and B combined on every execution path.
* The randomized experiment `chainExp(A, q)` samples `q` alternating RKEM rounds with A sending
  first. It returns `true` iff the parties derive different keys in at least one round.

## Results

Assume deterministic decapsulation and correct erasure codes for Opp-RKEM-CKA `Π`.
For every adaptive adversary `𝒜` and send bound `q` satisfying `SendQueryBound 𝒜 q`,
`Pr[correctnessExp(Π, 𝒜) = false] ≤ Pr[chainExp(A, q) = true]` (`correctness_failure_le_chain`).
-/

@[expose] public section

open OracleSpec OracleComp SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K]

/-- Lift the bound for each continuation through the query that selects it. -/
private theorem CoupledStep.failure_le {α β : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {s : SamplerState Par EK DK CT K} {query : ProbComp α}
    {post : α → SamplerState Par EK DK CT K → Prop}
    (h : CoupledStep rkem s query post) (cont : α → ProbComp β) (fails : β → Prop)
    (ih : ∀ a s', post a s' → Pr{let x ← cont a}[fails x] ≤
      Pr{let rounds ← completeHistory rkem s'}[rounds.any ChainRound.bad = true]) :
    Pr{let x ← query >>= cont}[fails x] ≤
      Pr{let rounds ← completeHistory rkem s}[rounds.any ChainRound.bad = true] := by
  obtain ⟨joint, hp, hc, hpost⟩ := h
  rw [← (hp.bind_left cont).prEvent_eq, bind_map_left, ← hc.prEvent_eq]
  simp only [map_bind]
  exact prEvent_bind_mono_of_support joint _ _ fun z hz => ih z.1 z.2 (hpost z hz)

variable [DecidableEq Sym] (rkem : RKEMScheme ProbComp Par EK DK CT K)
  (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
  (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
  (leak : rkem.RandLeak)

include hEk hCt

/-- At every reachable state, the completed chain bounds failure for any continuation
that respects the remaining send budget. -/
private theorem failure_le_completion {ik : InitKey Par EK DK}
    (adv : SCKACorrectnessAdversary (Message Sym)) (b : ℕ) (hb : SendQueryBound adv b)
    (g : CorrectnessState Par EK DK CT K Sym) (s : SamplerState Par EK DK CT K)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt g s b) :
    Pr{let z ← (simulateQ (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run g}[
      z.2.correct = false] ≤
      Pr{let rounds ← completeHistory rkem s}[rounds.any ChainRound.bad = true] := by
  induction adv using OracleComp.inductionOn generalizing b g s with
  | pure a =>
    cases hbad : s.bad with
    | false => simp [h.correct hbad]
    | true => rw [completeHistory_bad rkem s hbad]; exact prEvent_le_one _
  | query_bind t cont ih =>
    obtain ⟨hcan, hcont⟩ := (isQueryBoundP_query_bind_iff
      (fun t => isSendQuery t = true) t cont b).mp hb
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine (samplerGame_step rkem hDet ecEk ecCt leak hEk hCt t h hcan).failure_le _ _ ?_
    exact fun z s' hz => ih z.1 _ (hcont z.1) z.2 s' hz

/-- For at most `q` send queries, the probability of failure is bounded by the probability
of a key disagreement in `q` alternating RKEM rounds with A sending first. -/
theorem correctness_failure_le_chain
    (adv : SCKACorrectnessAdversary (Message Sym)) (q : ℕ) (hq : SendQueryBound adv q) :
    Pr{let x ← correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] ≤
      Pr{let x ← chainExp rkem .A q}[x = true] := by
  rw [correctnessExp_eq_bind_map, chainExp]
  have hinit : chainInitial rkem .A = initKeyGen rkem := rfl
  rw [hinit]
  simp only [map_bind]
  refine prEvent_bind_mono_of_support (initKeyGen rkem) _ _ fun ik _ => ?_
  have h := failure_le_completion rkem hDet ecEk ecCt hEk hCt leak adv q hq _ _
    (samplerGameInv_initial rkem hDet ik ecEk ecCt q)
  rw [completeHistory_initial] at h
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using h

end oppRkemCKA
