/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerGameBase

/-!
# Leaking sends in the security sampler game

A refused exposure conflict leaves both the protocol and the primitive sampler unchanged.
An accepted leaking send preserves the projected control invariant and consumes at most one
canonical round. Its reply, including coins, has the actual security oracle's distribution.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Product-state execution of A's leaking send, with exposure checked before sampling. -/
theorem samplerGame_leakA_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt z.1.stA)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA }, result.2))) := by
  rw [samplerGameImpl_run]
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (samplerFullImpl leak)
      ((sampledOracleSendArleak ecEk ecCt ()).run z.1)).run z.2 = _
  have hrun : (sampledOracleSendArleak (RKey := leak.KeygenRand)
      (REnc := leak.EncRand) ecEk ecCt ()).run z.1 =
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z.1) else do
        let out ← sampledSend ecEk ecCt z.1.stA
        match out with
        | none => pure (none, z.1)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA })) := by
    simp only [sampledOracleSendArleak, StateT.run]
    split
    · rfl
    · apply bind_congr
      intro out
      cases out <;> rfl
  rw [hrun]
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc, simulateQ_pure, StateT.run_pure]
  · simp only [hc, ite_false, simulateQ_bind, StateT.run_bind, map_bind]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> simp [simulateQ_pure, StateT.run_pure]

/-- A's leaking send preserves the invariant with one less send in the budget. -/
theorem samplerGame_leakA_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (b : Bool)
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget)
    (w : (securitySpec leak Sym).Range sckaSecuritySpec.OSendArleak ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support
      ((samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2 (budget - 1) := by
  rw [samplerGame_leakA_run] at hw
  split at hw
  · have heq := (mem_support_pure_iff _ _).mp hw
    subst w
    exact { h with allowance := (Nat.sub_le _ _).trans h.allowance }
  · rw [mem_support_bind_iff] at hw
    obtain ⟨⟨out, sampler⟩, hout, hw⟩ := hw
    have hproj : (eraseSendRand out, sampler.forget) ∈ support
        ((simulateQ (oppRkemCKA.samplerFullImpl rkem)
          (oppRkemCKA.sampledSend ecEk ecCt z.1.stA)).run z.2.forget) := by
      rw [← sampledSend_run_forget leak ecEk ecCt z.1.stA z.2, support_map]
      exact Set.mem_image_of_mem _ hout
    cases out with
    | none =>
      have heq := (mem_support_pure_iff _ _).mp hw
      subst w
      apply oppRkemCKA.samplerGame_sendA_preserves h hb
        (none, (z.1, sampler.forget))
      rw [oppRkemCKA.samplerGame_sendA_run, mem_support_bind_iff]
      exact ⟨(none, sampler.forget), hproj, by simp⟩
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have heq := (mem_support_pure_iff _ _).mp hw
      subst w
      have hp : oppRkemCKA.SamplerGameInv rkem hDet ik ecEk ecCt
          (sendAUpdate z.1 key msg epoch st, sampler.forget) (budget - 1) := by
        apply oppRkemCKA.samplerGame_sendA_preserves h hb
          (some (epoch, key.map Prod.fst, msg),
            (sendAUpdate z.1 key msg epoch st, sampler.forget))
        rw [oppRkemCKA.samplerGame_sendA_run, mem_support_bind_iff]
        exact ⟨(some (key, msg, epoch, st), sampler.forget), hproj, by simp⟩
      exact ⟨hp.control.with_security_bookkeeping _ _, hp.coherent, hp.par, hp.initial,
        hp.allowance⟩

/-- A's indexed leaking send has the actual security oracle's joint reply/state
 distribution, including its returned generation and encapsulation coins. -/
theorem samplerGame_leakA_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (b : Bool)
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget) :
    (fun w => (w.1, w.2.1)) <$>
      (samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =ᵈ
      (oracleSendArleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run z.1 := by
  rw [samplerGame_leakA_run]
  refine EvalDistEq.trans ?_ (oracleSendArleak_run_planned rkem hDet ecEk ecCt leak z.1).symm
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false]
    have hrem : z.2.remaining ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hb h.allowance)
    have hs := sampledSend_marginal leak h.coherent h.control.valid
      h.control.partyA h.control.partyB h.control.parA h.par hrem
    let response := fun out : SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand =>
      match out with
      | none => (none, z.1)
      | some (key, msg, epoch, st, coins) =>
        (some (epoch, key.map Prod.fst, msg, coins),
          { sendAUpdate z.1 key msg epoch st with
            exposed := z.1.exposed ∪ plannedExposure z.1.stA })
    have hm := EvalDistEq.map hs response
    have hleft : (fun w => (w.1, w.2.1)) <$> (do
        let result ← (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt z.1.stA)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA }, result.2))) =
        response <$> (Prod.fst <$> (simulateQ (samplerFullImpl leak)
          (sampledSend ecEk ecCt z.1.stA)).run z.2) := by
      simp only [map_eq_bind_pure_comp, bind_assoc]
      apply bind_congr
      rintro ⟨out, sampler⟩
      cases out <;> simp [response, Function.comp_def]
    refine EvalDistEq.trans
      (EvalDistEq.of_forall_prEvent_eq fun p => congrArg (fun c => Pr{let x ← c}[p x]) hleft)
      (hm.trans ?_)
    simp only [sendRleak, Role.chainRole, chainFreshRleak, encaps, sendArleak,
      map_eq_bind_pure_comp, Function.comp_def]
    refine EvalDistEq.bind_right _ fun out => ?_
    cases out <;> rfl

/-- Product-state execution of B's leaking send, with exposure checked before sampling. -/
theorem samplerGame_leakB_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt z.1.stB)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB }, result.2))) := by
  rw [samplerGameImpl_run]
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (samplerFullImpl leak)
      ((sampledOracleSendBrleak ecEk ecCt ()).run z.1)).run z.2 = _
  have hrun : (sampledOracleSendBrleak (RKey := leak.KeygenRand)
      (REnc := leak.EncRand) ecEk ecCt ()).run z.1 =
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z.1) else do
        let out ← sampledSend ecEk ecCt z.1.stB
        match out with
        | none => pure (none, z.1)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB })) := by
    simp only [sampledOracleSendBrleak, StateT.run]
    split
    · rfl
    · apply bind_congr
      intro out
      cases out <;> rfl
  rw [hrun]
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc, simulateQ_pure, StateT.run_pure]
  · simp only [hc, ite_false, simulateQ_bind, StateT.run_bind, map_bind]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> simp [simulateQ_pure, StateT.run_pure]

/-- B's leaking send preserves the invariant with one less send in the budget. -/
theorem samplerGame_leakB_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (b : Bool)
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget)
    (w : (securitySpec leak Sym).Range sckaSecuritySpec.OSendBrleak ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support
      ((samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2 (budget - 1) := by
  rw [samplerGame_leakB_run] at hw
  split at hw
  · have heq := (mem_support_pure_iff _ _).mp hw
    subst w
    exact { h with allowance := (Nat.sub_le _ _).trans h.allowance }
  · rw [mem_support_bind_iff] at hw
    obtain ⟨⟨out, sampler⟩, hout, hw⟩ := hw
    have hproj : (eraseSendRand out, sampler.forget) ∈ support
        ((simulateQ (oppRkemCKA.samplerFullImpl rkem)
          (oppRkemCKA.sampledSend ecEk ecCt z.1.stB)).run z.2.forget) := by
      rw [← sampledSend_run_forget leak ecEk ecCt z.1.stB z.2, support_map]
      exact Set.mem_image_of_mem _ hout
    cases out with
    | none =>
      have heq := (mem_support_pure_iff _ _).mp hw
      subst w
      apply oppRkemCKA.samplerGame_sendB_preserves h hb
        (none, (z.1, sampler.forget))
      rw [oppRkemCKA.samplerGame_sendB_run, mem_support_bind_iff]
      exact ⟨(none, sampler.forget), hproj, by simp⟩
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have heq := (mem_support_pure_iff _ _).mp hw
      subst w
      have hp : oppRkemCKA.SamplerGameInv rkem hDet ik ecEk ecCt
          (sendBUpdate z.1 key msg epoch st, sampler.forget) (budget - 1) := by
        apply oppRkemCKA.samplerGame_sendB_preserves h hb
          (some (epoch, key.map Prod.fst, msg),
            (sendBUpdate z.1 key msg epoch st, sampler.forget))
        rw [oppRkemCKA.samplerGame_sendB_run, mem_support_bind_iff]
        exact ⟨(some (key, msg, epoch, st), sampler.forget), hproj, by simp⟩
      exact ⟨hp.control.with_security_bookkeeping _ _, hp.coherent, hp.par, hp.initial,
        hp.allowance⟩

/-- B's indexed leaking send has the actual security oracle's joint reply/state
 distribution, including its returned generation and encapsulation coins. -/
theorem samplerGame_leakB_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (b : Bool)
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget) :
    (fun w => (w.1, w.2.1)) <$>
      (samplerGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =ᵈ
      (oracleSendBrleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run z.1 := by
  rw [samplerGame_leakB_run]
  refine EvalDistEq.trans ?_ (oracleSendBrleak_run_planned rkem hDet ecEk ecCt leak z.1).symm
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false]
    have hrem : z.2.remaining ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hb h.allowance)
    have hs := sampledSend_marginal leak h.coherent h.control.valid
      h.control.partyB h.control.partyA h.control.parB h.par hrem
    let response := fun out : SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand =>
      match out with
      | none => (none, z.1)
      | some (key, msg, epoch, st, coins) =>
        (some (epoch, key.map Prod.fst, msg, coins),
          { sendBUpdate z.1 key msg epoch st with
            exposed := z.1.exposed ∪ plannedExposure z.1.stB })
    have hm := EvalDistEq.map hs response
    have hleft : (fun w => (w.1, w.2.1)) <$> (do
        let result ← (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt z.1.stB)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB }, result.2))) =
        response <$> (Prod.fst <$> (simulateQ (samplerFullImpl leak)
          (sampledSend ecEk ecCt z.1.stB)).run z.2) := by
      simp only [map_eq_bind_pure_comp, bind_assoc]
      apply bind_congr
      rintro ⟨out, sampler⟩
      cases out <;> simp [response, Function.comp_def]
    refine EvalDistEq.trans
      (EvalDistEq.of_forall_prEvent_eq fun p => congrArg (fun c => Pr{let x ← c}[p x]) hleft)
      (hm.trans ?_)
    simp only [sendRleak, Role.chainRole, chainFreshRleak, encaps, sendBrleak,
      map_eq_bind_pure_comp, Function.comp_def]
    refine EvalDistEq.bind_right _ fun out => ?_
    cases out <;> rfl

end oppRkemCKA.rleakSampler
