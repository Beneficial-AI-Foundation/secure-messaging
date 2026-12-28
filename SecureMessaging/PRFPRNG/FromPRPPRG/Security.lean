/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.LastHybrid
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.FirstHybrid
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Average
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFReal
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRG
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Switching.Collision

/-!
# PRF-PRNG security of `fromPRPPRG`

For the PRF-PRNG that [ACD19, §4.3.2] builds from a PRP `Π` and a PRG `G`, this module bounds the
advantage of an adversary `A` in the PRF-PRNG game by the advantages of two adversaries
constructed from `A`: `𝓑` against `Π` and `𝓟` against `G`.
[ACD19, §4.3.2] states the result without a proof.

**Setting.**

- `Π` is a PRP on the block space `X` with the key space `S` (`prp : PRPScheme S X`). The PRF
  advantage against `Π` is the PRF advantage against `prp.toPRFScheme`.
- `G : X → S × R` is a PRG (`prg`).
- `P := fromPRPPRG prp prg` is the PRF-PRNG with the state space `S` and
  `P-Up(σ, I) = G(Π_σ(I))`.
- `A` is an adversary in the PRF-PRNG game `Exp_b` of [ACD19, Figure 7] (`pppExp`,
  `SecureMessaging.PRFPRNG.Defs`). The *world* `b` is the challenge bit of the game, and
  `Adv^PPP(P, A) = |Pr[Exp_0(A) = 1] − Pr[Exp_1(A) = 1]|` (`pppAdvantage`).
- A *counted query* is one call of `process`, `chall-prng` or `chall-prf`, accepted or refused
  (`isCountedQuery`). Calls of `corr` and of the uniform oracle are not counted. The counted
  query *at position* `j` is the counted query that follows `j` earlier counted queries. `A` makes
  at most `q` counted queries *on every path* if it does so for every choice of its internal
  randomness and every sequence of oracle answers (`IsQueryBoundP`).
- A *`P-Up` call* of a counted query is its computation of `(σ', R) = P-Up(σ, I) = G(Π_σ(I))`. A
  hybrid of `Security.Hybrids` gives the `P-Up` call at each position an *update rule*, which says
  how the hybrid computes the new state `σ'` and the output `R`. That module says which counted
  queries make a `P-Up` call.
- `B_{b,j} := prfRedLazy prp prg j b A` is an adversary with one function oracle on `X`, which
  makes it a PRF adversary and a PRP adversary against `Π`. It runs `A` in the deferred hybrid of
  world `b` with rule `oracle` at position `j`. In the `P-Up` call at position `j`, the function
  oracle of `B_{b,j}` stands for `I ↦ Π_σ(I)`. If the counted query at position `j` is the first
  accepted `chall-prf`, the function oracle also stands for `Π_σ` in the later counted queries.
- `P_{b,j} := prgRedLazy prp prg j b A` is a PRG adversary against `G`. On the challenge
  `y ∈ S × R`, it runs `A` in the eager hybrid of world `b` with rule `given y` at position
  `j`. The `P-Up` call at position `j` returns the pair `y`.
- `B_{b,j}` and `P_{b,j}` draw the random function `F : X → R` of the game lazily: they draw
  `F(I)` at the first use of `I`.
- `𝓑 := prfRedAvg prp prg q A` draws a world `b ←$ {0, 1}` and a position
  `j ←$ {0, …, q − 1}`, runs `B_{b,j}` and returns its bit, negated if `b = 1`.
  `𝓟 := prgRedAvg prp prg q A` does the same with `P_{b,j}` on its challenge. For `q = 0` both
  use `j = 0`.

**Main results.** If the key generation of `Π` is uniform on `S`, then

```text
Adv^PPP(P, A) ≤ 2q · (Adv^prf(Π, 𝓑) + Adv^prg(G, 𝓟))                   -- security_of_prf
Adv^PPP(P, A) ≤ 2q · (Adv^prp(Π, 𝓑) + Adv^prg(G, 𝓟)) + q(q − 1)/|X|    -- security
```

The second bound is for a finite `X`.

**Proof outline.** The modules are in `SecureMessaging.PRFPRNG.FromPRPPRG.Security`.

1. `Hybrids` defines the hybrids `H_j` (`hybGame`) and `H_j^Π` (`hybGamePi`) of each world `b`.
   `H_j` has rule `uniformPair` below position `j` and rule `real` from `j` on: its `P-Up` call
   draws `(σ', R) ←$ S × R` below `j` and computes `G(Π_σ(I))` from `j` on. `H_j^Π` is `H_j`
   with rule `uniformSeed` at position `j`: its `P-Up` call at `j` computes `G(x)` for `x ←$ X`.
   `FirstHybrid` proves that `H_0` has the output distribution of `Exp_b`
   (`hybGame_zero_evalDistEq`).
2. `Reduction.PRF` defines `prfRed`, which is `B_{b,j}` with `F` drawn at the start.
   `Reduction.PRFReal` proves that the real PRF game of `prfRed` has the output distribution of
   `H_j`, and `Reduction.PRFIdeal` that the ideal PRF game has the output distribution of
   `H_j^Π`.
3. `Reduction.PRG` defines `prgRed`, which is `P_{b,j}` with `F` drawn at the start. It proves
   that the real PRG game of `prgRed` has the output distribution of `H_j^Π`, and the ideal PRG
   game that of `H_{j+1}`. `Reduction.Lazy` proves that `B_{b,j}` and `P_{b,j}` have the same
   output distributions as `prfRed` and `prgRed` in these games.
4. `LastHybrid` proves that `H_q` has the same output distribution in both worlds
   (`hybGame_world_evalDistEq`). With `H_0 = Exp_b`, `Pr[Exp_0 = 1] − Pr[Exp_1 = 1]` is the sum
   of the differences of the hops of world 0 minus those of world 1.
5. `Reduction.Average` proves that `2q` times the difference for `𝓑` between the real and the
   ideal PRF game is the sum of the `Π` steps, and that of `𝓟` the sum of the `G` steps
   (`prfRealExperiment_sub_prfRedAvg`, `prgRealExperiment_sub_prgRedAvg`). The triangle
   inequality on the two sums gives `security_of_prf`.
6. The PRF advantage and the PRP advantage of `𝓑` differ by at most its collision probability
   (`PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb`). The collision probability
   of `𝓑` is the average of those of the reductions `prfRed` (`toReal_collisionProb_prfRedAvg`).
   `Switching.Collision` bounds the collision probability by `q(q − 1)/(2|X|)` times the
   probability that the first accepted `chall-prf` is the counted query at position `j`
   (`prEvent_cacheCollision_le_mul_prEvent_entryAt`). `Switching.Entry` proves that this
   probability is the same in a run that does not depend on `j` (`prEvent_entryAt_eq`). Over the
   positions `j < q` these probabilities sum to at most one. The collision probabilities of the
   reductions `prfRed` of both worlds sum to at most `q(q − 1)/|X|`, and
   `2q · Pr[coll(𝓑)] ≤ q(q − 1)/|X|`.

## References

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.3.2, Figure 7.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-- Let `b` be a world and `q` a natural number. Then `Pr[Exp_b = 1] − Pr[H_q = 1]` is the sum over
the positions `j < q` of `(Pr[H_j = 1] − Pr[H_j^Π = 1]) + (Pr[H_j^Π = 1] − Pr[H_{j+1} = 1])`, for
the hybrids of world `b`. -/
private theorem pppExp_sub_hybGame_eq (b : Bool) (q : ℕ) (adversary : PPPAdversary S X R) :
    (Pr{let x ← pppExp b (fromPRPPRG prp prg) adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg q b adversary}[x = true]).toReal =
      ∑ j ∈ Finset.range q,
        (((Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal -
            (Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal) +
          ((Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal -
            (Pr{let x ← hybGame prp prg (j + 1) b adversary}[x = true]).toReal)) := by
  rw [← (hybGame_zero_evalDistEq prp prg b adversary).prEvent_eq]
  simp only [sub_add_sub_cancel]
  exact (Finset.sum_range_sub'
    (fun j => (Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal) q).symm

/-- Let `q ≠ 0` and `E₀ − E₁ = X + Y`. Then `|E₀ − E₁| ≤ 2q · (|(2q)⁻¹ X| + |(2q)⁻¹ Y|)`. -/
private theorem abs_sub_le_two_mul_of_eq (q : ℕ) (hq : q ≠ 0) (E₀ E₁ X Y : ℝ)
    (h : E₀ - E₁ = X + Y) :
    |E₀ - E₁| ≤ 2 * q * (|(2 * q : ℝ)⁻¹ * X| + |(2 * q : ℝ)⁻¹ * Y|) := by
  have hpos : (0 : ℝ) < 2 * q := by positivity
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_add, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul, one_mul, h]
  exact abs_add_le X Y

/-- **PRF-PRNG security of `fromPRPPRG` from a PRF and a PRG.** Let:

* `Π` be a PRP on `X` with the key space `S` (`prp`), `G : X → S × R` a PRG (`prg`), and
  `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `𝓑 := prfRedAvg prp prg q A` and `𝓟 := prgRedAvg prp prg q A` be the adversaries against `Π`
  and against `G` constructed from `A`. Each draws a world `b` and a position `j < q` (`j = 0`
  if `q = 0`), runs the reduction of that hop and returns its bit, negated if `b = 1`.

Assume:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`).

Then

`Adv^PPP(P, A) ≤ 2q · (Adv^prf(Π, 𝓑) + Adv^prg(G, 𝓟))`,

where `Adv^prf(Π, ·)` is the PRF advantage against `prp.toPRFScheme`. -/
-- ANCHOR: security_of_prf
theorem security_of_prf (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * ((prp.toPRFScheme.prfAdvantage (prfRedAvg prp prg q adversary)).toReal +
        (prg.prgAdvantage (prgRedAvg prp prg q adversary)).toReal)
-- ANCHOR_END: security_of_prf
    := by
  have h₀ := pppExp_sub_hybGame_eq prp prg false q adversary
  have h₁ := pppExp_sub_hybGame_eq prp prg true q adversary
  have hend := congrArg ENNReal.toReal
    ((hybGame_world_evalDistEq prp prg q adversary hq).prEvent_eq (fun x => x = true))
  rw [pppAdvantage, pppRealExp, pppIdealExp]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [Finset.range_zero, Finset.sum_empty] at h₀ h₁
    simp only [Nat.cast_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero]
    linarith
  rw [PRFScheme.toReal_prfAdvantage, PRGScheme.prgAdvantage, ToVCVio.toReal_boolDist_evalDist,
    prfRealExperiment_sub_prfRedAvg prp prg hkey q hq0,
    prgRealExperiment_sub_prgRedAvg prp prg q hq0]
  refine abs_sub_le_two_mul_of_eq q hq0 _ _ _ _ ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h₀ h₁ ⊢
  linarith

/-- Let `X` be finite, and let the adversary `A` make at most `q` counted queries on every path.
Then
```text
Pr[coll(prfRed prp prg j b A)] ≤ (Σ_{i < q} i/|X|) · Pr[E_j]
```
The left side is `PRPScheme.collisionProb`. `E_j` is the event that the first accepted `chall-prf`
is the counted query at position `j`, in the run that draws `F ←$ (X → R)` and runs `A` in the
deferred hybrid of world `b` with rule `uniformPair` at every position (`deferEntryImpl`). -/
private theorem collisionProb_prfRed_le [Fintype X] (j : ℕ) (b : Bool)
    (adversary : PPPAdversary S X R)
    (q : ℕ) (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    PRPScheme.collisionProb (prfRed prp prg j b adversary) ≤
      (∑ i ∈ Finset.range q, ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹) *
        Pr{let z ← (do
          let F ← ($ᵗ (X → R) : ProbComp (X → R))
          (simulateQ (deferEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
          j < z.2.1.queryCount ∧ z.2.2 = some j] := by
  simp only [PRPScheme.collisionProb, prfRed, simulateQ_bind, ← liftComp_eq_liftM,
    PRFScheme.simulateQ_prfIdealQueryImpl_liftComp, StateT.run_bind, StateT.run'_eq,
    simulateQ_map, StateT.run_map, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind]
  refine prEvent_bind_le_mul_prEvent_bind_of_support _ _ _ _ _ _ fun F _ => ?_
  rw [prEvent_map, ← prEvent_entryAt_eq prp prg j b F adversary]
  exact (prEvent_cacheCollision_idealEntryImpl_eq prp prg j b F adversary
    ((HybState.init none, ∅), none)).symm.trans_le
    (prEvent_cacheCollision_le_mul_prEvent_entryAt prp prg j b F adversary q hq _
      (preEntryInv_init j))

/-- Let `E_j` be the event that the first accepted `chall-prf` is the counted query at position `j`,
in the run that draws `F ←$ (X → R)` and runs the adversary `A` in the deferred hybrid of world `b`
with rule `uniformPair` at every position (`deferEntryImpl`). Then `Σ_{j < q} Pr[E_j] ≤ 1`. -/
private theorem sum_prEvent_entryAt_le_one (b : Bool) (adversary : PPPAdversary S X R) (q : ℕ) :
    ∑ j ∈ Finset.range q, Pr{let z ← (do
        let F ← ($ᵗ (X → R) : ProbComp (X → R))
        (simulateQ (deferEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
        j < z.2.1.queryCount ∧ z.2.2 = some j] ≤ 1 := by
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

/-- Let `X` be finite, and let the adversary `A` make at most `q` counted queries on every path.
Then `Σ_{b ∈ {0,1}} Σ_{j < q} Pr[coll(prfRed prp prg j b A)] ≤ q(q − 1)/|X|`, where
`Pr[coll(·)]` is `PRPScheme.collisionProb`. -/
private theorem sum_toReal_collisionProb_prfRed_le (adversary : PPPAdversary S X R) (q : ℕ)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    ∑ b : Bool, ∑ j ∈ Finset.range q,
        (PRPScheme.collisionProb (prfRed prp prg j b adversary)).toReal ≤
      ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X := by
  have hne : ∀ b j, PRPScheme.collisionProb (prfRed prp prg j b adversary) ≠ ⊤ := fun b j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hcard : (Fintype.card X : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ b : Bool, ∑ j ∈ Finset.range q,
      PRPScheme.collisionProb (prfRed prp prg j b adversary) ≤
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
  have h := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hcard) hsum
  rwa [ENNReal.toReal_sum fun b _ => ENNReal.sum_ne_top.mpr fun j _ => hne b j,
    Finset.sum_congr rfl fun b _ => ENNReal.toReal_sum fun j _ => hne b j, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h

variable [SampleableType (Equiv.Perm X)]

/-- **PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG** [ACD19, §4.3.2]. Let:

* `Π` be a PRP on a finite type `X` with the key space `S` (`prp`), `G : X → S × R` a PRG
  (`prg`), and `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `𝓑 := prfRedAvg prp prg q A` and `𝓟 := prgRedAvg prp prg q A` be the adversaries against `Π`
  and against `G` constructed from `A`. Each draws a world `b` and a position `j < q` (`j = 0`
  if `q = 0`), runs the reduction of that hop and returns its bit, negated if `b = 1`.

Assume:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`).

Then

`Adv^PPP(P, A) ≤ 2q · (Adv^prp(Π, 𝓑) + Adv^prg(G, 𝓟)) + q(q − 1)/|X|`. -/
-- ANCHOR: security
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * ((prp.prpAdvantage (prfRedAvg prp prg q adversary)).toReal +
        (prg.prgAdvantage (prgRedAvg prp prg q adversary)).toReal) +
        ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
-- ANCHOR_END: security
    := by
  set 𝓑 := prfRedAvg prp prg q adversary
  have hsw : (prp.toPRFScheme.prfAdvantage 𝓑).toReal ≤
      (prp.prpAdvantage 𝓑).toReal + (PRPScheme.collisionProb 𝓑).toReal := by
    linarith [le_abs_self ((prp.toPRFScheme.prfAdvantage 𝓑).toReal - (prp.prpAdvantage 𝓑).toReal),
      PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb prp 𝓑]
  have hcoll : 2 * q * (PRPScheme.collisionProb 𝓑).toReal ≤
      ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, le_refl]
    have hpos : (0 : ℝ) < 2 * q := by positivity
    rw [toReal_collisionProb_prfRedAvg prp prg q hq0, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul]
    exact sum_toReal_collisionProb_prfRed_le prp prg adversary q hq
  have h2q : (0 : ℝ) ≤ 2 * q := by positivity
  linarith [security_of_prf prp prg hkey q adversary hq, mul_le_mul_of_nonneg_left hsw h2q]

end PRFPRNGScheme
