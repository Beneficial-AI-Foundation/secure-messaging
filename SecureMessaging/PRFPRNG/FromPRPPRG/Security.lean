/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.LastHybrid
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.FirstHybrid
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Lazy
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFReal
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRG
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Switching.Collision

/-!
# PRF-PRNG security of `fromPRPPRG`

For the PRF-PRNG that [ACD19, §4.3.2] builds from a PRP `Π` and a PRG `G`, this module bounds the
advantage of an adversary `A` in the PRF-PRNG game by the advantages of adversaries constructed
from `A`: the adversaries `B_{b,j}` against `Π` and the adversaries `P_{b,j}` against `G`.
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
  hybrid of `Security.Hybrids` gives the `P-Up` call at each position a *level*, which says how
  the hybrid computes the new state `σ'` and the output `R`. That module says which counted queries
  make a `P-Up` call.
- `B_{b,j} := prfRedLazy prp prg j b A` is an adversary with one function oracle on `X`, which
  makes it a PRF adversary and a PRP adversary against `Π`. It runs `A` in the deferred hybrid of
  world `b` with level `oracle` at position `j`. In the `P-Up` call at position `j`, the function
  oracle of `B_{b,j}` stands for `I ↦ Π_σ(I)`. If the counted query at position `j` is the first
  accepted `chall-prf`, the function oracle also stands for `Π_σ` in the later counted queries.
- `P_{b,j} := prgRedLazy prp prg j b A` is a PRG adversary against `G`. On the challenge
  `y ∈ S × R`, it runs `A` in the eager hybrid of world `b` with level `given y` at position
  `j`. The `P-Up` call at position `j` returns the pair `y`.
- `B_{b,j}` and `P_{b,j}` draw the random function `F : X → R` of the game lazily: they draw
  `F(I)` at the first use of `I`.

**Main results.** If the key generation of `Π` is uniform on `S`, then

```text
Adv^PPP(P, A) ≤ Σ_{b ∈ {0,1}} Σ_{j < q} (Adv^prf(Π, B_{b,j}) + Adv^prg(G, P_{b,j}))
                                                                    -- security_of_prf
Adv^PPP(P, A) ≤ Σ_{b ∈ {0,1}} Σ_{j < q} (Adv^prp(Π, B_{b,j}) + Adv^prg(G, P_{b,j}))
                  + q(q − 1)/|X|                                    -- security
```

The second bound is for a finite `X`. If `ε_prf`, `ε_prp` and `ε_prg` bound the advantages of
`B_{b,j}` and `P_{b,j}` for every world `b` and every position `j < q`, then

```text
Adv^PPP(P, A) ≤ 2q · (ε_prf + ε_prg)                     -- security_of_prf_uniform
Adv^PPP(P, A) ≤ 2q · (ε_prp + ε_prg) + q(q − 1)/|X|      -- security_uniform
```

**Proof outline.** The modules are in `SecureMessaging.PRFPRNG.FromPRPPRG.Security`.

1. `Hybrids` defines the hybrids `H_j` (`hybGame`) and `H_j^Π` (`hybGamePi`) of each world `b`.
   `H_j` has level `uniformPair` below position `j` and level `real` from `j` on: its `P-Up` call
   draws `(σ', R) ←$ S × R` below `j` and computes `G(Π_σ(I))` from `j` on. `H_j^Π` is `H_j`
   with level `uniformSeed` at position `j`: its `P-Up` call at `j` computes `G(x)` for `x ←$ X`.
   `FirstHybrid` proves that `H_0` has the output distribution of `Exp_b`
   (`hybGame_zero_evalDistEq`).
2. `Reduction.PRF` defines `prfRed`, which is `B_{b,j}` with `F` drawn at the start.
   `Reduction.PRFReal` proves that the real PRF game of `prfRed` has the output distribution of
   `H_j`, and `Reduction.PRFIdeal` that the ideal PRF game has the output distribution of
   `H_j^Π`. Thus `|Pr[H_j = 1] − Pr[H_j^Π = 1]| ≤ Adv^prf(Π, prfRed)`
   (`hybGame_sub_hybGamePi_le_prfAdvantage`).
3. `Reduction.PRG` defines `prgRed`, which is `P_{b,j}` with `F` drawn at the start, and proves
   `|Pr[H_j^Π = 1] − Pr[H_{j+1} = 1]| ≤ Adv^prg(G, prgRed)`
   (`hybGamePi_sub_hybGame_succ_le_prgAdvantage`).
4. `LastHybrid` proves that `H_q` has the same output distribution in both worlds
   (`hybGame_world_evalDistEq`). The triangle inequality along `Exp_0, H_0, …, H_q` of world 0
   and back along `H_q, …, H_0, Exp_1` of world 1 gives the first bound for `prfRed` and `prgRed`.
   `Reduction.Lazy` proves that `B_{b,j}` and `P_{b,j}` have the same advantages as `prfRed` and
   `prgRed` (`prfAdvantage_prfRedLazy`, `prpAdvantage_prfRedLazy`, `prgAdvantage_prgRedLazy`).
5. The PRF advantage and the PRP advantage of `prfRed` differ by at most its collision
   probability (`PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb`).
   `Switching.Collision` bounds the collision probability by `q(q − 1)/(2|X|)` times the
   probability that the first accepted `chall-prf` is the counted query at position `j`
   (`prEvent_cacheCollision_le_mul_prEvent_entryAt`). `Switching.Entry` proves that this
   probability is the same in a run that does not depend on `j` (`prEvent_entryAt_eq`). Over the
   positions `j < q` these probabilities sum to at most one, which gives `q(q − 1)/|X|` over
   both worlds.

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

/-- Let the key generation of `Π` be uniform on `S`, let `b` be a world and `j` a position. Then
`|Pr[H_j = 1] − Pr[H_{j+1} = 1]| ≤ Adv^prf(Π, prfRed) + Adv^prg(G, prgRed)` for the hybrids of
world `b` and the adversaries `prfRed prp prg j b A` and `prgRed prp prg j b A`. -/
private theorem hybGame_sub_hybGame_succ_le (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (b : Bool)
    (j : ℕ) (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg (j + 1) b adversary}[x = true]).toReal| ≤
      (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal +
        (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal :=
  (abs_sub_le _ (Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal _).trans
    (add_le_add (hybGame_sub_hybGamePi_le_prfAdvantage prp prg j b hkey adversary)
      (hybGamePi_sub_hybGame_succ_le_prgAdvantage prp prg j b adversary))

/-- Let the key generation of `Π` be uniform on `S`, let `b` be a world and `q` a natural number.
Then `|Pr[Exp_b = 1] − Pr[H_q = 1]| ≤ Σ_{j < q} (Adv^prf(Π, prfRed_j) + Adv^prg(G, prgRed_j))`
for the hybrid `H_q` of world `b` and the adversaries `prfRed_j := prfRed prp prg j b A` and
`prgRed_j := prgRed prp prg j b A`. -/
private theorem pppExp_sub_hybGame_le (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (b : Bool) (q : ℕ)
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

/-- **PRF-PRNG security of `fromPRPPRG` from a PRF and a PRG.** Let:

* `Π` be a PRP on `X` with the key space `S` (`prp`), `G : X → S × R` a PRG (`prg`), and
  `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `B_{b,j} := prfRedLazy prp prg j b A` and `P_{b,j} := prgRedLazy prp prg j b A` be the
  adversaries against `Π` and against `G` constructed from `A`, for a world `b` and a
  position `j`.

Assume:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`).

Then

`Adv^PPP(P, A) ≤ Σ_{b ∈ {0,1}} Σ_{j < q} (Adv^prf(Π, B_{b,j}) + Adv^prg(G, P_{b,j}))`,

where `Adv^prf(Π, ·)` is the PRF advantage against `prp.toPRFScheme`. -/
-- ANCHOR: security_of_prf
theorem security_of_prf (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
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

/-- Let `f b j ≤ a` and `g b j ≤ c` for every `b` and every `j < q`. Then
`∑_b ∑_{j < q} (f b j + g b j) ≤ 2q · (a + c)`. -/
private theorem sum_bool_sum_range_add_le (q : ℕ) (f g : Bool → ℕ → ℝ) (a c : ℝ)
    (hf : ∀ b, ∀ j < q, f b j ≤ a) (hg : ∀ b, ∀ j < q, g b j ≤ c) :
    ∑ b, ∑ j ∈ Finset.range q, (f b j + g b j) ≤ 2 * q * (a + c) := by
  have hb : ∀ b, ∑ j ∈ Finset.range q, (f b j + g b j) ≤ q * (a + c) := by
    intro b
    refine (Finset.sum_le_sum fun j hj => add_le_add (hf b j (Finset.mem_range.mp hj))
      (hg b j (Finset.mem_range.mp hj))).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]
  rw [Fintype.sum_bool]
  linarith [hb true, hb false]

/-- **PRF-PRNG security of `fromPRPPRG` from a PRF and a PRG, with uniform bounds.** Let:

* `Π` be a PRP on `X` with the key space `S` (`prp`), `G : X → S × R` a PRG (`prg`), and
  `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `B_{b,j} := prfRedLazy prp prg j b A` and `P_{b,j} := prgRedLazy prp prg j b A` be the
  adversaries against `Π` and against `G` constructed from `A`, for a world `b` and a
  position `j`.

Assume, for real numbers `ε_prf` and `ε_prg`:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`);
* `hprf`: `Adv^prf(Π, B_{b,j}) ≤ ε_prf` for every world `b` and every position `j < q`, where
  `Adv^prf(Π, ·)` is the PRF advantage against `prp.toPRFScheme`;
* `hprg`: `Adv^prg(G, P_{b,j}) ≤ ε_prg` for every world `b` and every position `j < q`.

Then

`Adv^PPP(P, A) ≤ 2q · (ε_prf + ε_prg)`. -/
-- ANCHOR: security_of_prf_uniform
theorem security_of_prf_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q)
    (εprf εprg : ℝ)
    (hprf : ∀ b, ∀ j < q,
      (prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprf)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤ 2 * q * (εprf + εprg)
-- ANCHOR_END: security_of_prf_uniform
    := by
  refine (security_of_prf prp prg hkey q adversary hq).trans ?_
  exact sum_bool_sum_range_add_le q
    (fun b j => (prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal)
    (fun b j => (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) εprf εprg hprf hprg

/-- Let `X` be finite, and let the adversary `A` make at most `q` counted queries on every path.
Then
```text
Pr[coll(prfRed prp prg j b A)] ≤ (Σ_{i < q} i/|X|) · Pr[E_j]
```
The left side is `PRPScheme.collisionProb`. `E_j` is the event that the first accepted `chall-prf`
is the counted query at position `j`, in the run that draws `F ←$ (X → R)` and runs `A` in the
deferred hybrid of world `b` with level `uniformPair` at every position (`deferEntryImpl`). -/
private theorem collisionProb_prfRed_le [Fintype X] (j : ℕ) (b : Bool)
    (adversary : PPPAdversary S X R)
    (q : ℕ) (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    PRPScheme.collisionProb (prfRed prp prg j b adversary) ≤
      (∑ i ∈ Finset.range q, ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹) *
        Pr{let z ← (do
          let F ← ($ᵗ (X → R) : ProbComp (X → R))
          (simulateQ (deferEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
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

/-- Let `E_j` be the event that the first accepted `chall-prf` is the counted query at position `j`,
in the run that draws `F ←$ (X → R)` and runs the adversary `A` in the deferred hybrid of world `b`
with level `uniformPair` at every position (`deferEntryImpl`). Then `Σ_{j < q} Pr[E_j] ≤ 1`. -/
private theorem sum_prEvent_entryAt_le_one (b : Bool) (adversary : PPPAdversary S X R) (q : ℕ) :
    ∑ j ∈ Finset.range q, Pr{let z ← (do
        let F ← ($ᵗ (X → R) : ProbComp (X → R))
        (simulateQ (deferEntryImpl prp prg b F) adversary).run (HybState.init none, none))}[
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

/-- Let `X` be finite, and let the adversary `A` make at most `q` counted queries on every path.
Then `Σ_{b ∈ {0,1}} Σ_{j < q} Pr[coll(prfRed prp prg j b A)] ≤ q(q − 1)/|X|`, where `Pr[coll(·)]` is
`PRPScheme.collisionProb`. -/
private theorem sum_collisionProb_prfRed_le (adversary : PPPAdversary S X R) (q : ℕ)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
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

/-- **PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG** [ACD19, §4.3.2]. Let:

* `Π` be a PRP on a finite type `X` with the key space `S` (`prp`), `G : X → S × R` a PRG
  (`prg`), and `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `B_{b,j} := prfRedLazy prp prg j b A` and `P_{b,j} := prgRedLazy prp prg j b A` be the
  adversaries against `Π` and against `G` constructed from `A`, for a world `b` and a
  position `j`.

Assume:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`).

Then

`Adv^PPP(P, A) ≤ Σ_{b ∈ {0,1}} Σ_{j < q} (Adv^prp(Π, B_{b,j}) + Adv^prg(G, P_{b,j}))
  + q(q − 1)/|X|`. -/
-- ANCHOR: security
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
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

/-- **PRF-PRNG security of `fromPRPPRG` from a PRP and a PRG, with uniform bounds.** Let:

* `Π` be a PRP on a finite type `X` with the key space `S` (`prp`), `G : X → S × R` a PRG
  (`prg`), and `P := fromPRPPRG prp prg` the PRF-PRNG with `P-Up(σ, I) = G(Π_σ(I))`;
* `A` be an adversary in the PRF-PRNG game of `P`, and `q` a natural number;
* `B_{b,j} := prfRedLazy prp prg j b A` and `P_{b,j} := prgRedLazy prp prg j b A` be the
  adversaries against `Π` and against `G` constructed from `A`, for a world `b` and a
  position `j`.

Assume, for real numbers `ε_prp` and `ε_prg`:

* `hkey`: the key generation of `Π` has the uniform distribution on `S`;
* `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call of
  `process`, `chall-prng` or `chall-prf` (`isCountedQuery`);
* `hprp`: `Adv^prp(Π, B_{b,j}) ≤ ε_prp` for every world `b` and every position `j < q`;
* `hprg`: `Adv^prg(G, P_{b,j}) ≤ ε_prg` for every world `b` and every position `j < q`.

Then

`Adv^PPP(P, A) ≤ 2q · (ε_prp + ε_prg) + q(q − 1)/|X|`. -/
-- ANCHOR: security_uniform
theorem security_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q)
    (εprp εprg : ℝ)
    (hprp : ∀ b, ∀ j < q, (prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprp)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * (εprp + εprg) + ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
-- ANCHOR_END: security_uniform
    := by
  refine (security prp prg hkey q adversary hq).trans ?_
  linarith [sum_bool_sum_range_add_le q
    (fun b j => (prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal)
    (fun b j => (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) εprp εprg hprp hprg]

end PRFPRNGScheme
