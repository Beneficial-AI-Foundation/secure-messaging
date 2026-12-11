/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.CollisionWeight
public import SecureMessaging.PRFPRNG.Security.SecurityOfPRF

/-!
# PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG

The PRF-PRNG advantage of `fromPRPPRG prp prg` is at most the sum of the PRP advantages of the
reductions `B_{b,j}` against `Π` and the PRG advantages of the reductions `P_{b,j}` against `G`,
over both worlds `b` and the clock positions `j < q`, plus `q(q − 1)/|X|` (`security`). The
adversary makes at most `q` attempts on every path, and `Π` draws its keys uniformly from `S`. The
theorems state the bound for the reductions that draw the random function `F` lazily,
`prfRedLazy` and `prgRedLazy`, which have the same advantages as `prfRed` and `prgRed`. The proof
works with `prfRed` and `prgRed`.

The proof starts from the PRF bound `security_of_prf` and switches each PRF advantage to the PRP
advantage at the cost of the collision probability of `B_{b,j}`
(`PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb`). A collision of `B_{b,j}` needs
the PRF entry at clock `j`, and then costs at most `q(q − 1)/(2|X|)`
(`collisionProb_prfRed_le`). The entry at clock `j` has the same probability in the run of
`B_{b,j}` and in one game `G_b` for all `j`, the lazy hybrid with level `uniformPair` everywhere
(`prEvent_entryAt_eq`). The entries at different clocks are disjoint events of `G_b`, and thus
their probabilities sum to at most one (`sum_prEvent_entryAt_le_one`). Over both worlds, the
collision probabilities sum to at most `q(q − 1)/|X|` (`sum_collisionProb_prfRed_le`).

With uniform bounds `ε_prp` and `ε_prg` on the advantages of the reductions, the advantage is at
most `2q · (ε_prp + ε_prg) + q(q − 1)/|X|` (`security_uniform`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

variable [SampleableType (X → R)]

/-- Let the adversary `A` make at most `q` attempts on every path. Then the collision probability
of `B_{b,j}` is at most `∑_{i < q} i/|X|` times the probability of the PRF entry at clock `j` in
`G_b`, which draws `F` uniformly and runs the lazy hybrid with level `uniformPair` everywhere and
the entry clock in world `b`. -/
theorem collisionProb_prfRed_le [Fintype X] (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R)
    (q : ℕ) (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    PRPScheme.collisionProb (prfRed prp prg j b adversary) ≤
      (∑ i ∈ Finset.range q, ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹) *
        Pr{let z ← (do
          let F ← ($ᵗ (X → R) : ProbComp (X → R))
          (simulateQ (lazyEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
          j < z.2.1.clock ∧ z.2.2 = some j] := by
  simp only [PRPScheme.collisionProb, prfRed, simulateQ_bind, ← liftComp_eq_liftM,
    PRFScheme.simulateQ_prfIdealQueryImpl_liftComp, StateT.run_bind, StateT.run'_eq,
    simulateQ_map, StateT.run_map, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind]
  refine prEvent_bind_le_mul_prEvent_bind_of_support _ _ _ _ _ _ fun F _ => ?_
  rw [prEvent_map, ← prEvent_entryAt_eq prp prg j b F adversary]
  exact (prEvent_cacheCollision_idealEntryImpl_eq prp prg j b F adversary _).symm.trans_le
    (prEvent_cacheCollision_le_mul_prEvent_entryAt prp prg j b F adversary q hq _
      (preEntryInv_init j))

/-- Let `G_b` draw `F` uniformly and run the lazy hybrid with level `uniformPair` everywhere and
the entry clock in world `b`. Then the PRF entries at the clocks `j < q` in `G_b` have total
probability at most one. -/
theorem sum_prEvent_entryAt_le_one (b : Bool) (adversary : PPPAdversary S X R) (q : ℕ) :
    ∑ j ∈ Finset.range q, Pr{let z ← (do
        let F ← ($ᵗ (X → R) : ProbComp (X → R))
        (simulateQ (lazyEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
        j < z.2.1.clock ∧ z.2.2 = some j] ≤ 1 := by
  let toFin : Option ℕ → Option (Fin q) := fun e => e.bind fun j => if h : j < q then some ⟨j, h⟩
    else none
  refine (Finset.sum_le_sum fun j _ => prEvent_mono_of_support _ _
    (fun z : Bool × HybState S X R × Option ℕ => z.2.2 = some j) fun z _ hz => hz.2).trans ?_
  rw [Finset.sum_range]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => prEvent_congr_of_support _ _
    (fun z : Bool × HybState S X R × Option ℕ => toFin z.2.2 = some k) fun z _ => ?_)
    (sum_prEvent_eq_some_le_one _ _)
  obtain ⟨-, -, e⟩ := z
  cases e with
  | none => simp only [reduceCtorEq, toFin, Option.bind_none]
  | some j =>
    by_cases hj : j < q
    · simp only [Option.some.injEq, toFin, Option.bind_some, hj, ↓reduceDIte, Fin.ext_iff]
    · simp only [Option.some.injEq, toFin, Option.bind_some, hj, ↓reduceDIte, reduceCtorEq,
        iff_false]
      exact fun h => hj (h ▸ k.isLt)

variable [Fintype X]

/-- Let the adversary `A` make at most `q` attempts on every path. Then the collision
probabilities of the reductions `B_{b,j}` over both worlds `b` and the clocks `j < q` sum to at
most `q(q − 1)/|X|`. -/
theorem sum_collisionProb_prfRed_le (adversary : PPPAdversary S X R) (q : ℕ)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    ∑ b : Bool, ∑ j ∈ Finset.range q, PRPScheme.collisionProb (prfRed prp prg j b adversary) ≤
      ((q * (q - 1) : ℕ) : ENNReal) / Fintype.card X := by
  set β := ∑ i ∈ Finset.range q, ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹ with hβ
  calc _ ≤ ∑ b : Bool, β := Finset.sum_le_sum fun b _ => by
        refine (Finset.sum_le_sum fun j _ =>
          collisionProb_prfRed_le prp prg j b adversary q hq).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right bot_le (sum_prEvent_entryAt_le_one prp prg b adversary q)
    _ = 2 * β := by rw [Fintype.sum_bool, two_mul]
    _ = _ := by
        rw [hβ, ENNReal.gauss_sum_inv_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
          ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

variable [SampleableType (Equiv.Perm X)]

/-- PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG [ACD19, §4.3.2]. Let `Π` draw its keys
uniformly from `S`, and let the adversary `A` make at most `q` attempts (`process`, `chall-prng`
and `chall-prf` calls) on every path. Then
`Adv^PPP(A) ≤ Σ_{b, j < q} (Adv^prp(B_{b,j}) + Adv^prg(P_{b,j})) + q(q − 1)/|X|`, for the
reductions `B_{b,j} = prfRedLazy` and `P_{b,j} = prgRedLazy`. -/
-- ANCHOR: security
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) +
        ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
-- ANCHOR_END: security
    := by
  simp only [prpAdvantage_prfRedLazy, prgAdvantage_prgRedLazy]
  set coll := fun (b : Bool) (j : ℕ) => PRPScheme.collisionProb (prfRed prp prg j b adversary)
  have hne : ∀ b j, coll b j ≠ ⊤ := fun b j => ne_top_of_le_ne_top ENNReal.one_ne_top
    (prEvent_le_one _)
  have hcard : (Fintype.card X : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ b : Bool, ∑ j ∈ Finset.range q, (coll b j).toReal ≤
      ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hcard)
      (sum_collisionProb_prfRed_le prp prg adversary q hq)
    rwa [ENNReal.toReal_sum fun b _ => ENNReal.sum_ne_top.mpr fun j _ => hne b j,
      Finset.sum_congr rfl fun b _ => ENNReal.toReal_sum fun j _ => hne b j, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
  have hsw : ∀ b j, (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal ≤
      (prp.prpAdvantage (prfRed prp prg j b adversary)).toReal + (coll b j).toReal := fun b j =>
    by linarith [le_abs_self ((prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal -
      (prp.prpAdvantage (prfRed prp prg j b adversary)).toReal),
      PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb prp
        (prfRed prp prg j b adversary)]
  have hprf := security_of_prf prp prg hkey q adversary hq
  simp only [prfAdvantage_prfRedLazy, prgAdvantage_prgRedLazy] at hprf
  refine hprf.trans ?_
  calc _ ≤ ∑ b : Bool, ∑ j ∈ Finset.range q,
        (((prp.prpAdvantage (prfRed prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal) + (coll b j).toReal) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => by linarith [hsw b j]
    _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        linarith [hsum]

/-- PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG, with uniform bounds. Let `Π` draw its
keys uniformly from `S`, let the adversary `A` make at most `q` attempts on every path, and let
`ε_prp` and `ε_prg` bound the advantages of the reductions `B_{b,j} = prfRedLazy` and
`P_{b,j} = prgRedLazy` for every world `b` and position `j < q`. Then
`Adv^PPP(A) ≤ 2q · (ε_prp + ε_prg) + q(q − 1)/|X|`. -/
theorem security_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q)
    (εprp εprg : ℝ)
    (hprp : ∀ b, ∀ j < q, (prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprp)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * (εprp + εprg) + ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X := by
  refine (security prp prg hkey q adversary hq).trans ?_
  have hb : ∀ b, ∑ j ∈ Finset.range q,
      ((prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal +
        (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) ≤ q * (εprp + εprg) := by
    intro b
    refine (Finset.sum_le_sum fun j hj => add_le_add (hprp b j (Finset.mem_range.mp hj))
      (hprg b j (Finset.mem_range.mp hj))).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]
  rw [Fintype.sum_bool]
  linarith [hb true, hb false]

end PRFPRNGScheme
