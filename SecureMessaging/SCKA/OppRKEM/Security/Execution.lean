/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerGameSend
public import SecureMessaging.SCKA.OppRKEM.Security.SamplerGameBookkeeping
public import SecureMessaging.SCKA.OppRKEM.Security.SamplerError

/-!
# Full security executions and the bounded primitive sampler

For an adversary making at most `q` ordinary and leaking sends, the coin-retaining sampler
projects to the actual security game jointly in the adversary's answer and final protocol
state. The invariant and projection cover every query, including refused leaking sends,
corruptions, and adaptive challenge attempts. Initialization samples the shared public
parameter and B's updated pair exactly as in the construction.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Every permitted security query preserves the control invariant with its send cost. -/
theorem samplerGame_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬sckaSecuritySpec.isSendQuery t = true ∨ 0 < budget)
    (w : (securitySpec leak Sym).Range t ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((samplerGameImpl leak hDet ecEk ecCt b t).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if sckaSecuritySpec.isSendQuery t = true then budget - 1 else budget) := by
  rcases t with (((((t | u) | u) | e) | u) | u)
  · change ¬sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true ∨
        0 < budget at hcan
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)] at hcan
    change SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true
        then budget - 1 else budget)
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)]
    exact samplerGame_base_preserves leak hDet ik ecEk ecCt hEk hCt b t z budget h hcan w hw
  · cases u
    exact samplerGame_leakA_preserves leak hDet b h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) w hw
  · cases u
    exact samplerGame_leakB_preserves leak hDet b h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) w hw
  · exact samplerGame_bookkeeping_preserves leak hDet b (.challenge e) h w hw
  · cases u
    exact samplerGame_bookkeeping_preserves leak hDet b .corruptA h w hw
  · cases u
    exact samplerGame_bookkeeping_preserves leak hDet b .corruptB h w hw

/-- Every permitted security query projects to its actual joint reply/protocol-state law. -/
theorem samplerGame_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬sckaSecuritySpec.isSendQuery t = true ∨ 0 < budget) :
    (fun w => (w.1, w.2.1)) <$> (samplerGameImpl leak hDet ecEk ecCt b t).run z =ᵈ
      (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t).run z.1 := by
  rcases t with (((((t | u) | u) | e) | u) | u)
  · change ¬sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true ∨
        0 < budget at hcan
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)] at hcan
    exact samplerGame_base_projection leak hDet ik ecEk ecCt b t z budget h hcan
  · cases u
    exact samplerGame_leakA_projection leak hDet b h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery]))
  · cases u
    exact samplerGame_leakB_projection leak hDet b h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery]))
  · exact EvalDistEq.of_forall_prEvent_eq fun p => congrArg (fun c => Pr{let x ← c}[p x])
      (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b (.challenge e) z)
  · cases u
    exact EvalDistEq.of_forall_prEvent_eq fun p => congrArg (fun c => Pr{let x ← c}[p x])
      (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b .corruptA z)
  · cases u
    exact EvalDistEq.of_forall_prEvent_eq fun p => congrArg (fun c => Pr{let x ← c}[p x])
      (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b .corruptB z)

/-- Every bounded adaptive security execution projects jointly to the actual security game. -/
theorem samplerGame_run_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    (fun w => (w.1, w.2.1)) <$>
      (simulateQ (samplerGameImpl leak hDet ecEk ecCt b) adv).run
        (initGameState (initialState .A ik) (initialState .B ik),
          initialSamplerState ik.1 ik.2 q) =ᵈ
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initialState .A ik) (initialState .B ik)) :=
  simulateQ_projection_of_queryBound _ _ Prod.fst
    (SamplerGameInv rkem hDet ik ecEk ecCt) (fun t => sckaSecuritySpec.isSendQuery t = true)
    (samplerGame_projection leak hDet ik ecEk ecCt b)
    (samplerGame_preserves leak hDet ik ecEk ecCt hEk hCt b)
    adv q hq _ (samplerGameInv_initial rkem hDet ik ecEk ecCt q)

/-- Run the security game jointly with its primitive sampler, including randomized setup. -/
def sampledSecurityExecution {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) :
    ProbComp (Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) := do
  let ik ← initKeyGen rkem
  (simulateQ (samplerGameImpl leak hDet ecEk ecCt b) adv).run
    (initGameState (initialState .A ik) (initialState .B ik),
      initialSamplerState ik.1 ik.2 q)

/-- The sampled and actual fixed-bit security experiments have identical output distributions. -/
theorem sampledSecurityExecution_eq_actual {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Prod.fst <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  simp only [sampledSecurityExecution, securityExpFixedBit, scheme, initA, initB, init,
    pure_bind, map_bind]
  refine EvalDistEq.bind_right _ fun ik => ?_
  have hp := samplerGame_run_projection leak hDet ik ecEk ecCt hEk hCt b adv q hq
  have hm := EvalDistEq.map hp Prod.fst
  simp only [map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind] at hm ⊢
  exact hm

/-- The joint invariant holds after every possible bounded adaptive security execution. -/
theorem sampledSecurityExecution_invariant {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (z : Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : z ∈ support (sampledSecurityExecution leak hDet ecEk ecCt b adv q)) :
    ∃ ik budget, SamplerGameInv rkem hDet ik ecEk ecCt z.2 budget := by
  rw [sampledSecurityExecution, mem_support_bind_iff] at hz
  obtain ⟨ik, _, hz⟩ := hz
  obtain ⟨budget, hb⟩ := simulateQ_preserves_of_queryBound _
    (SamplerGameInv rkem hDet ik ecEk ecCt) (fun t => sckaSecuritySpec.isSendQuery t = true)
    (samplerGame_preserves leak hDet ik ecEk ecCt hEk hCt b)
    adv q hq _ (samplerGameInv_initial rkem hDet ik ecEk ecCt q) z hz
  exact ⟨ik, budget, hb⟩

end oppRkemCKA.rleakSampler
