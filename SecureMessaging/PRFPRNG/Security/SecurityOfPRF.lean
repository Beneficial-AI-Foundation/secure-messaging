/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.EndStep
public import SecureMessaging.PRFPRNG.Security.HybridZero
public import SecureMessaging.PRFPRNG.Security.LazyReductions
public import SecureMessaging.PRFPRNG.Security.PRFReal
public import SecureMessaging.PRFPRNG.Security.PRGHop

/-!
# PRF-PRNG security of `fromPRPPRG` from a PRF and a PRG

The PRF-PRNG advantage of `fromPRPPRG prp prg` is at most the sum of the PRF advantages of the
reductions `B_{b,j}` against `Π` and the PRG advantages of the reductions `P_{b,j}` against `G`,
over both worlds `b` and the clock positions `j < q` (`security_of_prf`). The adversary makes at
most `q` attempts on every path, and `Π` draws its keys uniformly from `S`. The theorems state the
bound for the reductions that draw the random function `F` lazily, `prfRedLazy` and `prgRedLazy`.
The hops use the reductions `prfRed` and `prgRed`, which draw `F` before they run the adversary and
have the same advantages (`SecureMessaging.PRFPRNG.Security.LazyReductions`).

In world `b`, the hybrids go from `H_0`, which is the game `Exp_b` (`hybGame_zero_evalDistEq`), to
`H_q` through `H_j^Π` at every `j < q`. The hop `H_j → H_j^Π` costs `Adv^prf(B_{b,j})`, and the hop
`H_j^Π → H_{j+1}` costs `Adv^prg(P_{b,j})`. `H_q` has the same output distribution in both worlds
(`hybGame_world_evalDistEq`).

With uniform bounds `ε_prf` and `ε_prg` on the advantages of the reductions, the advantage is at
most `2q · (ε_prf + ε_prg)` (`security_of_prf_uniform`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-- Let `Π` draw its keys uniformly from `S`, let `b` be a world and `j` a position. Then
`|Pr[H_j = 1] - Pr[H_{j+1} = 1]| ≤ Adv^prf(B_{b,j}) + Adv^prg(P_{b,j})`. -/
theorem hybGame_sub_hybGame_succ_le (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (b : Bool)
    (j : ℕ) (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg (j + 1) b adversary}[x = true]).toReal| ≤
      (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal +
        (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal :=
  (abs_sub_le _ (Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal _).trans
    (add_le_add (hybGame_sub_hybGamePi_le_prfAdvantage prp prg j b hkey adversary)
      (hybGamePi_sub_hybGame_succ_le_prgAdvantage prp prg j b adversary))

/-- Let `Π` draw its keys uniformly from `S`, let `b` be a world and `q` a position. Then
`|Pr[Exp_b = 1] - Pr[H_q = 1]| ≤ Σ_{j < q} (Adv^prf(B_{b,j}) + Adv^prg(P_{b,j}))`. -/
theorem pppExp_sub_hybGame_le (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (b : Bool) (q : ℕ)
    (adversary : PPPAdversary S X R) :
    |(Pr{let x ← pppExp b (fromPRPPRG prp prg) adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg q b adversary}[x = true]).toReal| ≤
      ∑ j ∈ Finset.range q,
        ((prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal) := by
  rw [← (hybGame_zero_evalDistEq prp prg b adversary).prEvent_eq]
  have h := dist_le_range_sum_of_dist_le
    (f := fun j => (Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal) q
    (d := fun j => (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal +
      (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal)
    fun {j} _ => by
      rw [Real.dist_eq]
      exact hybGame_sub_hybGame_succ_le prp prg hkey b j adversary
  rwa [Real.dist_eq] at h

/-- PRF-PRNG security of `fromPRPPRG` from a PRF and a PRG. Let `Π` draw its keys uniformly from
`S`, and let the adversary `A` make at most `q` attempts (`process`, `chall-prng` and `chall-prf`
calls) on every path. Then
`Adv^PPP(A) ≤ Σ_{b, j < q} (Adv^prf(B_{b,j}) + Adv^prg(P_{b,j}))`, for the reductions
`B_{b,j} = prfRedLazy` and `P_{b,j} = prgRedLazy`. -/
-- ANCHOR: security_of_prf
theorem security_of_prf (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal)
-- ANCHOR_END: security_of_prf
    := by
  simp only [prfAdvantage_prfRedLazy, prgAdvantage_prgRedLazy]
  rw [Fintype.sum_bool, pppAdvantage, pppRealExp, pppIdealExp]
  have hend := (hybGame_world_evalDistEq prp prg q adversary hq).prEvent_eq (fun x => x = true)
  have h₀ := pppExp_sub_hybGame_le prp prg hkey false q adversary
  have h₁ := pppExp_sub_hybGame_le prp prg hkey true q adversary
  rw [hend] at h₀
  rw [abs_sub_comm] at h₁
  linarith [abs_sub_le (Pr{let x ← pppExp false (fromPRPPRG prp prg) adversary}[x = true]).toReal
    (Pr{let x ← hybGame prp prg q true adversary}[x = true]).toReal
    (Pr{let x ← pppExp true (fromPRPPRG prp prg) adversary}[x = true]).toReal]

/-- PRF-PRNG security of `fromPRPPRG` with uniform bounds. Let `Π` draw its keys uniformly from
`S`, let the adversary `A` make at most `q` attempts on every path, and let `ε_prf` and `ε_prg`
bound the advantages of the reductions `B_{b,j} = prfRedLazy` and `P_{b,j} = prgRedLazy` for every
world `b` and position `j < q`. Then `Adv^PPP(A) ≤ 2q · (ε_prf + ε_prg)`. -/
theorem security_of_prf_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q)
    (εprf εprg : ℝ)
    (hprf : ∀ b, ∀ j < q,
      (prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprf)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤ 2 * q * (εprf + εprg) := by
  refine (security_of_prf prp prg hkey q adversary hq).trans ?_
  have hb : ∀ b, ∑ j ∈ Finset.range q,
      ((prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal +
        (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) ≤ q * (εprf + εprg) := by
    intro b
    refine (Finset.sum_le_sum fun j hj => add_le_add (hprf b j (Finset.mem_range.mp hj))
      (hprg b j (Finset.mem_range.mp hj))).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]
  rw [Fintype.sum_bool]
  linarith [hb true, hb false]

end PRFPRNGScheme
