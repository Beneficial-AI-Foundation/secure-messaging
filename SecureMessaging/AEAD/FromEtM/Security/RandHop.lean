/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.AEAD.FromEtM.Security.Games
public import SecureMessaging.AEAD.FromEtM.Construction

/-!
# Encrypt-then-MAC — random-experiment hop (`game3` = random)

`game3_eq_rand`: `game3` equals the random AEAD experiment.
-/

@[expose] public section

namespace EtM

open ToVCVio OracleSpec OracleComp ENNReal PRFScheme AEADScheme

variable {K_e K_m M AD C_e T : Type}
  [DecidableEq AD] [DecidableEq C_e] [DecidableEq T]
  [Inhabited C_e] [Inhabited T]
  [LenSampleable C_e] [SampleableType T]

omit [Inhabited C_e] [Inhabited T] in
/-- `game3` (the final endpoint of the game-hop sequence) coincides with the real
random-ciphertext AEAD experiment (`securityExpFixedBit … true`).

`game3` and the real experiment differ only in that the real experiment generates the scheme's
whole key pair — including the tag key, which sits idle on the random side — while the simplified
`game3` never generates it. That extra key generation leaves the output distribution unchanged
because it cannot fail: every `OracleComp` is lossless. -/
theorem game3_eq_rand
    (se : DetSymmEncAlg M K_e C_e) (prf : PRFScheme K_m (AD × C_e) T) (lenM : M → ℕ) (clen : ℕ → ℕ)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) :
    Pr{let x ← game3 se lenM clen adv}[x = true] =
      Pr{let x ← AEADScheme.securityExpFixedBit (etmAEAD se prf) lenM clen adv true}[x = true] := by
  -- NRS14 Figure 4, right column: ideal nAE experiment.
  have hkg : (etmAEAD se prf).keygen
      = (se.keygen >>= fun ke => prf.keygen >>= fun km =>
          (pure (ke, km) : ProbComp (K_e × K_m))) := rfl
  unfold game3 etmGameSkeleton AEADScheme.securityExpFixedBit
  rw [hkg]
  simp only [bind_assoc, pure_bind]
  simp only [bind_pure_comp, ← StateT.run'_eq]
  -- Both sides start with `se.keygen`; descend it.
  refine prEvent_bind_congr se.keygen _ _ _ _ (fun ke => ?_)
  -- RHS samples a dead `km` (lossless, as every `OracleComp`); its body is the LHS value by
  -- projection (`impl₁` is game3's oracle implementation).
  rw [← OracleComp.prEvent_bind_const prf.keygen, map_bind]
  refine congrArg prEvent (bind_congr fun km => ?_)
  rw [run'_simulateQ_eq_of_query_map_eq _
    (AEADScheme.aeadSecurityImpl (etmAEAD se prf) lenM clen true (ke, km)) Prod.fst ?_ adv]
  · -- per-query projection
    intro t s
    obtain ⟨ch, qc⟩ := s
    rcases t with (n | am) | ac
    · -- uniform-sampling oracle
      simp only [add_apply_inl, gameUnifImpl, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          liftM_map, bind_map_left, Prod.mk.eta, beq_iff_eq, StateT.run_pure, liftM_pure, pure_bind,
          Bool.false_eq_true, ↓reduceIte, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.ofLift_eq_id', QueryImpl.id'_apply, Functor.map_map, Prod.map, id_eq,
          aeadSecurityImpl, oracleUnif]
    · -- encryption oracle: random `(c, t)` vs `$ᵗ (C_e × T)` (product sampling)
      obtain ⟨ad, m⟩ := am
      cases ch <;>
        simp only [add_apply_inl, add_apply_inr, StateT.run_monadLift, monadLift_self,
            bind_pure_comp, liftM_map, bind_map_left, Prod.mk.eta, beq_iff_eq, StateT.run_pure,
            liftM_pure, pure_bind, Bool.false_eq_true, ↓reduceIte, QueryImpl.add_apply_inl,
            QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, StateT.run_map,
            StateT.run_set, map_pure, Functor.map_map, map_bind, Prod.map, id_eq, aeadSecurityImpl,
            oracleEncrypt, LenSampleable.unifOfLen_prod, liftM_bind, bind_assoc, etmAEAD]
    · -- decryption oracle: both always reject
      obtain ⟨ad, c, t⟩ := ac
      cases ch <;>
        simp only [add_apply_inr, StateT.run_monadLift, monadLift_self, bind_pure_comp, liftM_map,
            bind_map_left, Prod.mk.eta, beq_iff_eq, StateT.run_pure, liftM_pure, pure_bind,
            Bool.false_eq_true, ↓reduceIte, QueryImpl.add_apply_inr, StateT.run_bind,
            StateT.run_get, reduceCtorEq, StateT.run_map, StateT.run_set, map_pure, Prod.map, id_eq,
            aeadSecurityImpl, etmAEAD, oracleDecrypt, Bool.true_or,
            LawfulMonadStateOf.get_map_const, Option.some.injEq]
      split_ifs <;> simp only [StateT.run_pure, map_pure, Prod.map, id_eq, StateT.run_map,
          StateT.run_set]

end EtM

