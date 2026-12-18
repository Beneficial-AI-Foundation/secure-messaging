/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Invariant
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine

/-!
# The PRG step of a hybrid hop

This module proves the `G` step of the hop from the hybrid `H_j` to the hybrid `H_{j+1}` of the
PRF-PRNG security proof of `fromPRPPRG prp prg`: the step from `H_j^Π` to `H_{j+1}`. The two
hybrids differ by at most the PRG advantage of the reduction `prgRed`.

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`), `A` is a PRF-PRNG adversary,
`b` is a world and `j` is a position. The counted queries, the clock, the levels and the eager
hybrid are those of `Security.Hybrids`. Every hybrid of this module is eager and runs `A` in world
`b`.

- The *hybrid with level `ℓ` at position `j`* has the level function `hybLevelAt j ℓ`: the level
  `uniformPair` below position `j`, the level `ℓ` at `j`, and the level `real` above `j`.
- `H_j^Π` (`hybGamePi`) is the hybrid with level `uniformSeed` at position `j`: a fresh update or
  a cache miss at position `j` computes `G(x)` for `x ←$ X`.
- `H_{j+1}` (`hybGame prp prg (j + 1)`) is the hybrid with level `uniformPair` at position `j`: a
  fresh update or a cache miss at position `j` draws `(σ', R) ←$ S × R`.
- The *PRG reduction* `prgRed prp prg j b A` is a PRG adversary for `G`. On the challenge
  `y ∈ S × R` it runs the hybrid with level `given y` at position `j`: a fresh update or a cache
  miss at position `j` returns the pair `y`.
- A *slot* is a value of `Option (S × R)`: it is empty, or it holds a pair `y`. The *slot hybrid*
  (`hybSlotImpl`) for a distribution `d` on `S × R` and a level `ℓ` runs on a hybrid state with a
  slot. A call at clock `j` takes `y` from the slot, or draws `y ← d` if the slot is empty, and
  answers as the hybrid with level `given y` at position `j`. If the call is a counted query, it
  stores `y` in the slot. A call at another clock answers as the hybrid with level `ℓ` at position
  `j` and keeps the slot.

**Main result.** For every PRF-PRNG adversary `A`, every world `b` and every position `j`
(`hybGamePi_sub_hybGame_succ_le_prgAdvantage`):

```text
|Pr[H_j^Π = 1] - Pr[H_{j+1} = 1]| ≤ Adv^prg(G, prgRed prp prg j b A)
```

The real PRG experiment of `prgRed prp prg j b A` has the output distribution of `H_j^Π`, and its
ideal PRG experiment has the output distribution of `H_{j+1}`. The PRG experiment draws `y` before
the run, and the hybrid draws at the counted query at position `j`. The slot hybrid relates the two:

1. The slot hybrid from an empty slot has the output distribution of a draw `y ← d` followed by
   the hybrid with level `given y` at position `j` (`hybSlot_run'_evalDistEq_given`).
2. Assume that, at clock `j`, a draw `y ← d` followed by one call of the hybrid with level
   `given y` at position `j` has the law of the call of the hybrid with level `ℓ` at position `j`
   (`SlotMatch`). Then the slot hybrid from an empty slot has the output distribution of the
   hybrid with level `ℓ` at position `j` (`hybSlot_run'_evalDistEq_level`).
3. The assumption of 2 holds for the distribution of `G(x)`, `x ←$ X`, with `ℓ = uniformSeed`,
   and for the uniform distribution on `S × R` with `ℓ = uniformPair` (`slotMatch_uniformSeed`,
   `slotMatch_uniformPair`).

`FromPRPPRG.Security` uses the main result for the hop from `H_j` to `H_{j+1}`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

/-! ## The slot hybrid -/

/-- The *slot hybrid* for the position `j`, the distribution `d` on `S × R` and the level `ℓ`. Its
state is a hybrid state with a slot, which is empty or holds a pair `y`. A call at clock `j` takes
`y` from the slot, or draws `y ← d` if the slot is empty, and answers as the eager hybrid with
level `given y` at position `j`. If the call is a counted query, it stores `y` in the slot. A call
at another clock answers as the eager hybrid with level `ℓ` at position `j` and keeps the slot. -/
def hybSlotImpl (d : ProbComp (S × R)) (ℓ : UpLevel S R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × Option (S × R)) ProbComp) :=
  fun t => StateT.mk fun p =>
    if p.1.clock = j then do
      let y ← p.2.elim d pure
      let z ← (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F t).run p.1
      pure (z.1, (z.2, if isCountedQuery t then some y else p.2))
    else do
      let z ← (hybImpl prp prg pure false (hybLevelAt j ℓ) b F t).run p.1
      pure (z.1, (z.2, p.2))

/-- The eager hybrid with level `given y` at position `j`, on the states `(h, y)`. Each call reads
the pair `y` from the state and keeps it. -/
def hybGivenImpl :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × (S × R)) ProbComp) :=
  fun t => StateT.mk fun p =>
    (fun z => (z.1, (z.2, p.2))) <$>
      (hybImpl prp prg pure false (hybLevelAt j (.given p.2)) b F t).run p.1

/-- Let `y` be a pair and `s` a hybrid state. Then a run of `hybGivenImpl` from `(s, y)` is the run
of the eager hybrid with level `given y` at position `j` from `s`, with `y` paired to the final
state. -/
private theorem hybGivenImpl_run (y : S × R) {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α)
    (s : HybState S X R) :
    (simulateQ (hybGivenImpl prp prg j b F) oa).run (s, y) =
      (fun z => (z.1, (z.2, y))) <$>
        (simulateQ (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F) oa).run s := by
  have hfix : QueryImpl.fixSndStateT (hybGivenImpl prp prg j b F) y =
      hybImpl prp prg pure false (hybLevelAt j (.given y)) b F := by
    funext t
    refine StateT.ext fun s => ?_
    simp only [QueryImpl.fixSndStateT, hybGivenImpl, StateT.run_mk, Functor.map_map, Prod.map,
      id_eq, Prod.mk.eta, id_map']
  rw [simulateQ_run_eq_of_snd_invariant _ y (fun t s x hx => ?_) oa s, hfix]
  simp only [hybGivenImpl, StateT.run_mk, support_map, Set.mem_image] at hx
  obtain ⟨z, -, rfl⟩ := hx
  rfl

/-- Let `t` be an oracle query and `p` a state of the slot hybrid. To *fill* a slot is to return
the pair that the slot holds, or a draw `y ← d` if the slot is empty. Then the call of `t` in the
slot hybrid from `p`, followed by filling the slot of the new state, has the joint law of answer
and state of filling the slot of `p`, followed by the call of `t` in `hybGivenImpl`. -/
private theorem hybSlotImpl_given_step (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (t : (pppSecuritySpec S X R).Domain) (p : HybState S X R × Option (S × R)) :
    (hybSlotImpl prp prg j b F d ℓ t).run p >>=
        (fun z => ((fun y => (z.2.1, y)) <$> z.2.2.elim d pure) >>= fun s => pure (z.1, s)) =ᵈ
      ((fun y => (p.1, y)) <$> p.2.elim d pure) >>=
        fun s => (hybGivenImpl prp prg j b F t).run s := by
  obtain ⟨h, o⟩ := p
  by_cases hj : h.clock = j
  · cases ht : isCountedQuery t
    · have hg : ∀ y, (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F t).run h =
          (hybImpl prp prg pure false (hybLevelAt j ℓ) b F t).run h := fun y =>
        hybImpl_run_of_not_countedQuery prp prg b F (pure : X → ProbComp X) false _ _ ht h
      cases o with
      | some y₀ =>
        simp only [hybSlotImpl, hybGivenImpl, StateT.run_mk, hj, ↓reduceIte, ht,
          Bool.false_eq_true, Option.elim_some, pure_bind, bind_map_left, map_pure,
          bind_pure_comp, Functor.map_map, EvalDistEq.refl]
      | none =>
        simp only [hybSlotImpl, hybGivenImpl, StateT.run_mk, hj, ↓reduceIte, ht,
          Bool.false_eq_true, Option.elim_none, bind_assoc, bind_map_left,
          Functor.map_map, bind_pure_comp, hg]
        refine (EvalDistEq.bind_const _ _).trans ?_
        simp only [map_eq_bind_pure_comp, Function.comp_def]
        exact EvalDistEq.bind_bind_swap _ _ _
    · simp only [hybSlotImpl, hybGivenImpl, StateT.run_mk, hj, ↓reduceIte, ht, Option.elim_some,
        bind_assoc, map_pure, bind_map_left, bind_pure_comp, Functor.map_map, EvalDistEq.refl]
  · have hg : ∀ y, (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F t).run h =
        (hybImpl prp prg pure false (hybLevelAt j ℓ) b F t).run h := fun y =>
      hybImpl_run_congr_lvl prp prg (pure : X → ProbComp X) false b F t h
        (by simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte])
    simp only [hybSlotImpl, hybGivenImpl, StateT.run_mk, hj, ↓reduceIte, hg,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact EvalDistEq.bind_bind_swap _ _ _

/-- Let `A` be a PRF-PRNG adversary and `s` a hybrid state. Then the slot hybrid from `s` with an
empty slot has the output distribution of a draw `y ← d` followed by the eager hybrid with level
`given y` at position `j` from `s`. -/
private theorem hybSlot_run'_evalDistEq_given (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (adversary : PPPAdversary S X R) (s : HybState S X R) :
    (simulateQ (hybSlotImpl prp prg j b F d ℓ) adversary).run' (s, none) =ᵈ
      (do
        let y ← d
        (simulateQ (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F)
          adversary).run' s) := by
  refine (simulateQ_run'_evalDistEq_of_intertwine (hybSlotImpl prp prg j b F d ℓ)
    (hybGivenImpl prp prg j b F) (fun p => (fun y => (p.1, y)) <$> p.2.elim d pure)
    (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun t p _ => hybSlotImpl_given_step prp prg j b F d ℓ t p) adversary (s, none)
    trivial).trans ?_
  simp only [Option.elim_none, bind_map_left, StateT.run'_eq, hybGivenImpl_run, Functor.map_map]
  exact EvalDistEq.refl _

/-- The *slot match* of the distribution `d` on `S × R` and the level `ℓ`: for every oracle query
`t` and every hybrid state `h` at clock `j` that satisfies `ModeInv j`, a draw `y ← d` followed by
the call of `t` from `h` in the eager hybrid with level `given y` at position `j` has the joint
law of answer and state of the call of `t` from `h` in the eager hybrid with level `ℓ` at position
`j`. The invariant `ModeInv j` of `Security.Invariant` says that the evaluator is `freshSeed` if the
PRF entry is in the past and the clock is at most `j`. -/
def SlotMatch (d : ProbComp (S × R)) (ℓ : UpLevel S R) : Prop :=
  ∀ (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R), h.clock = j → ModeInv j h →
    (do
      let y ← d
      (hybImpl prp prg (pure : X → ProbComp X) false (hybLevelAt j (.given y)) b F t).run h) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) false (hybLevelAt j ℓ) b F t).run h

/-- The invariant of the slot hybrid on a state `(h, o)`: the slot `o` is empty if the clock of `h`
is at most `j`, and `h` satisfies `ModeInv j`. -/
def SlotInv (p : HybState S X R × Option (S × R)) : Prop :=
  (p.1.clock ≤ j → p.2 = none) ∧ ModeInv j p.1

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The initial hybrid state on any `σ₀`, with an empty slot, satisfies `SlotInv`. -/
private theorem slotInv_init (σ₀ : Option S) :
    SlotInv j (HybState.init (X := X) (R := R) σ₀, none) :=
  ⟨fun _ => rfl, fun hp => absurd hp (by simp only [HybState.init, initGameState,
    Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `p` satisfy `SlotInv`. Then every state that one call of the slot hybrid reaches from `p`
satisfies `SlotInv`. -/
private theorem hybSlotImpl_slotInv (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (t : (pppSecuritySpec S X R).Domain) (p : HybState S X R × Option (S × R))
    (hp : SlotInv j p) (z : (pppSecuritySpec S X R).Range t × (HybState S X R × Option (S × R)))
    (hz : z ∈ support ((hybSlotImpl prp prg j b F d ℓ t).run p)) : SlotInv j z.2 := by
  obtain ⟨h, o⟩ := p
  obtain ⟨hslot, hmode⟩ := hp
  dsimp only at hslot hmode
  by_cases hj : h.clock = j
  · simp only [hybSlotImpl, StateT.run_mk, hj, ↓reduceIte, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨y, -, z', hz', rfl⟩ := hz
    obtain ⟨hcl, -⟩ := hybImpl_support prp prg pure false _ b F t h hz'
    refine ⟨fun hle => ?_, hybImpl_modeInv prp prg pure false _ b F
      (fun k hk => hybLevelAt_entryMode_of_lt _ hk) t hmode hz'⟩
    dsimp only at hle ⊢
    cases ht : isCountedQuery t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hslot hj.le
    · simp only [ht, ↓reduceIte] at hcl
      omega
  · simp only [hybSlotImpl, StateT.run_mk, hj, ↓reduceIte, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨hcl, -⟩ := hybImpl_support prp prg pure false _ b F t h hz'
    refine ⟨fun hle => hslot ?_, hybImpl_modeInv prp prg pure false _ b F
      (fun k hk => hybLevelAt_entryMode_of_lt _ hk) t hmode hz'⟩
    dsimp only at hle
    have : h.clock ≤ z'.2.clock := by rw [hcl]; exact Nat.le_add_right _ _
    omega

/-- Let `SlotMatch` hold for `d` and `ℓ`, let `A` be a PRF-PRNG adversary and `σ₀` a value of the
current state. Then the slot hybrid from the initial hybrid state on `σ₀` with an empty slot has
the output distribution of the eager hybrid with level `ℓ` at position `j` from the initial hybrid
state on `σ₀`. -/
private theorem hybSlot_run'_evalDistEq_level (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (hmatch : SlotMatch prp prg j b F d ℓ) (adversary : PPPAdversary S X R) (σ₀ : Option S) :
    (simulateQ (hybSlotImpl prp prg j b F d ℓ) adversary).run' (HybState.init σ₀, none) =ᵈ
      (simulateQ (hybImpl prp prg (pure : X → ProbComp X) false (hybLevelAt j ℓ) b F)
        adversary).run' (HybState.init σ₀) := by
  refine (simulateQ_run'_evalDistEq_of_intertwine (hybSlotImpl prp prg j b F d ℓ)
    (hybImpl prp prg pure false (hybLevelAt j ℓ) b F)
    (fun p => (pure p.1 : ProbComp (HybState S X R))) (SlotInv j)
    (fun t p hp z hz => hybSlotImpl_slotInv prp prg j b F d ℓ t p hp z hz)
    (fun t p hp => ?_) adversary (HybState.init σ₀, none) (slotInv_init j σ₀)).trans
    (by simp only [pure_bind]; exact EvalDistEq.refl _)
  · obtain ⟨h, o⟩ := p
    obtain ⟨hslot, hmode⟩ := hp
    dsimp only at hslot hmode
    simp only [pure_bind]
    by_cases hj : h.clock = j
    · rw [hslot hj.le]
      simp only [hybSlotImpl, StateT.run_mk, hj, ↓reduceIte, Option.elim_none, bind_assoc,
        pure_bind, Prod.mk.eta, bind_pure]
      exact hmatch t h hj hmode
    · simp only [hybSlotImpl, StateT.run_mk, hj, ↓reduceIte, bind_assoc, pure_bind, Prod.mk.eta,
        bind_pure, EvalDistEq.refl]

/-! ## Matching the `P-Up` call at position `j` -/

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The update at level `given y` returns the new state `y.1` and the output `y.2`. -/
private theorem hybUp_given {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (ev : X → m X) (defer : Bool)
    (y : S × R) (σ : Option S) (i : Option X) :
    hybUp prp prg ev defer (.given y) σ i = pure (some y.1, y.2) :=
  rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- A cache miss at level `given y` returns the pair `y` and keeps the terminal state, for every
evaluator. -/
private theorem hybUpMiss_given {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (ev : X → m X) (y : S × R)
    (mode : EvalMode) (σ : Option S) (i : X) :
    hybUpMiss prp prg ev (.given y) mode σ i = pure (y, σ) := by
  cases mode <;> rfl

/-- Let `d` be a distribution on `S × R`, and let `ℓ` be a level that selects the fresh-seed
evaluator at a PRF entry (`ℓ.entryMode = freshSeed`). Assume that, for every state `σ` and every
input `I`:
- the update of the eager hybrid at level `ℓ` on `σ` and `I` has the law of the new state `σ'` and
  the output `R` for `(σ', R) ← d`;
- the cache miss at level `ℓ` with the fresh-seed evaluator on `σ` and `I` has the law of a pair
  `y ← d` with the terminal state `σ` kept.

Then `SlotMatch` holds for `d` and `ℓ`. -/
private theorem slotMatch_of (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (hE : ℓ.entryMode = .freshSeed)
    (hU : ∀ (σ : Option S) (i : Option X),
      (fun y : S × R => (some y.1, y.2)) <$> d =ᵈ
        hybUp prp prg (pure : X → ProbComp X) false ℓ σ i)
    (hM : ∀ (σ : Option S) (i : X),
      (fun y : S × R => (y, σ)) <$> d =ᵈ
        hybUpMiss prp prg (pure : X → ProbComp X) ℓ .freshSeed σ i) :
    SlotMatch prp prg j b F d ℓ := by
  intro t h hj hmode
  have hlG : ∀ y : S × R, hybLevelAt j (.given y) h.clock = .given y := fun y => by
    simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
  have hlℓ : hybLevelAt j ℓ h.clock = ℓ := by simp only [hybLevelAt, Function.update_apply, hj,
      ↓reduceIte]
  rcases t with ((((n | i) | i) | i) | u)
  · exact EvalDistEq.bind_const _ _
  · change (d >>= fun y => (hybProcess prp prg pure false (hybLevelAt j (.given y)) i).run h) =ᵈ
      (hybProcess prp prg pure false (hybLevelAt j ℓ) i).run h
    simp only [hybProcess_run]
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte]
      exact EvalDistEq.bind_const _ _
    · by_cases hc : (i.isSome && h.game.corr) = true
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte]
        exact EvalDistEq.bind_const _ _
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, hybUp_given, pure_bind]
        refine EvalDistEq.trans ?_ ((hU _ _).bind_left _)
        rw [bind_map_left]
  · change (d >>= fun y => (hybChallPrf prp prg pure (hybLevelAt j (.given y)) b F i).run h) =ᵈ
      (hybChallPrf prp prg pure (hybLevelAt j ℓ) b F i).run h
    simp only [hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte]
      exact EvalDistEq.bind_const _ _
    · have hm : ∀ ℓ' : UpLevel S R, ℓ'.entryMode = .freshSeed →
          (if h.game.prf = true then h.mode else ℓ'.entryMode) = .freshSeed := fun ℓ' h' => by
        by_cases hp : h.game.prf = true
        · simp only [hp, ↓reduceIte]
          exact hmode hp hj.le
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, h']
      cases hk : h.cache i
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, hm _ hE,
          hm (.given _) rfl, hybUpMiss_given, pure_bind]
        refine EvalDistEq.trans ?_ ((hM _ _).bind_left _)
        rw [bind_map_left]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, hm _ hE, hm (.given _) rfl]
        exact EvalDistEq.bind_const _ _
  · change (d >>= fun y => (hybChallPrng prp prg pure false (hybLevelAt j (.given y)) b i).run h) =ᵈ
      (hybChallPrng prp prg pure false (hybLevelAt j ℓ) b i).run h
    simp only [hybChallPrng_run]
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte]
      exact EvalDistEq.bind_const _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, hybUp_given, pure_bind]
      refine EvalDistEq.trans ?_ ((hU _ _).bind_left _)
      rw [bind_map_left]
  · exact EvalDistEq.bind_const _ _

/-- `SlotMatch` holds for the distribution of `G(x)`, `x ←$ X`, and the level `uniformSeed`. -/
private theorem slotMatch_uniformSeed :
    SlotMatch prp prg j b F (prg.gen <$> ($ᵗ X : ProbComp X)) .uniformSeed :=
  slotMatch_of prp prg j b F _ _ rfl
    (fun σ i => by
      simp only [hybUp, monadLift_self, Functor.map_map]
      exact EvalDistEq.refl _)
    (fun σ i => by simp only [hybUpMiss, monadLift_self, Functor.map_map, EvalDistEq.refl])

/-- `SlotMatch` holds for the uniform distribution on `S × R` and the level `uniformPair`. -/
private theorem slotMatch_uniformPair :
    SlotMatch prp prg j b F ($ᵗ (S × R) : ProbComp (S × R)) .uniformPair :=
  slotMatch_of prp prg j b F _ _ rfl
    (fun σ i => by simp only [hybUp, monadLift_self, Bool.false_eq_true, ↓reduceIte,
      EvalDistEq.refl])
    (fun σ i => by simp only [hybUpMiss, monadLift_self, EvalDistEq.refl])

variable [SampleableType (X → R)]

/-- Let `SlotMatch` hold for the distribution `d` and the level `ℓ` for every function `F`, and let
`A` be a PRF-PRNG adversary. Then a draw `y ← d` followed by the eager hybrid experiment with
level `given y` at position `j` has the output distribution of the eager hybrid experiment with
level `ℓ` at position `j`. -/
private theorem hybExp_given_evalDistEq (d : ProbComp (S × R)) (ℓ : UpLevel S R)
    (hmatch : ∀ F, SlotMatch prp prg j b F d ℓ) (adversary : PPPAdversary S X R) :
    (do
      let y ← d
      hybExp prp prg pure false (hybLevelAt j (.given y)) b adversary) =ᵈ
      hybExp prp prg pure false (hybLevelAt j ℓ) b adversary := by
  simp only [hybExp, Bool.false_eq_true, ↓reduceIte]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun σ₀ => ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun F => ?_)
  exact (hybSlot_run'_evalDistEq_given prp prg j b F d ℓ adversary _).symm.trans
    (hybSlot_run'_evalDistEq_level prp prg j b F d ℓ (hmatch F) adversary _)

/-- The *PRG reduction* for the world `b` and the position `j`, in the form that draws the random
function at the start. It is a PRG adversary for `G`. On the challenge `y ∈ S × R` it draws the
initial state `σ₀ ←$ S` and the function `F ←$ (X → R)`, runs the adversary against the eager
hybrid in world `b` with level `given y` at position `j`, and returns the bit of the adversary.

The reduction `prgRedLazy` of `Security.Reduction.Lazy` draws `F(I)` at the first use of `I` and
has the same PRG advantage. -/
def prgRed (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => hybExp prp prg pure false (hybLevelAt j (.given y)) b adversary

/-- Let `A` be a PRF-PRNG adversary. Then the real PRG experiment of `prgRed prp prg j b A` has the
output distribution of `H_j^Π`. -/
private theorem prgRealExperiment_prgRed_evalDistEq (adversary : PPPAdversary S X R) :
    prg.prgRealExperiment (prgRed prp prg j b adversary) =ᵈ
      hybGamePi prp prg j b adversary := by
  have h := hybExp_given_evalDistEq prp prg j b _ _ (fun F => slotMatch_uniformSeed prp prg j b F)
    adversary
  rw [bind_map_left] at h
  exact h

/-- Let `A` be a PRF-PRNG adversary. Then the ideal PRG experiment of `prgRed prp prg j b A` has
the output distribution of `H_{j+1}`. -/
private theorem prgIdealExperiment_prgRed_evalDistEq (adversary : PPPAdversary S X R) :
    PRGScheme.prgIdealExperiment (prgRed prp prg j b adversary) =ᵈ
      hybGame prp prg (j + 1) b adversary := by
  rw [hybGame, ← hybLevelAt_uniformPair]
  exact hybExp_given_evalDistEq prp prg j b _ _ (fun F => slotMatch_uniformPair prp prg j b F)
    adversary

/-- The `G` step of the hop from `H_j` to `H_{j+1}`. Let `A` be a PRF-PRNG adversary, `b` a world
and `j` a position, and let the hybrids `H_j^Π` and `H_{j+1}` run `A` in world `b`. Then

```text
|Pr[H_j^Π = 1] - Pr[H_{j+1} = 1]| ≤ Adv^prg(G, prgRed prp prg j b A)
```
-/
theorem hybGamePi_sub_hybGame_succ_le_prgAdvantage (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg (j + 1) b adversary}[x = true]).toReal| ≤
      (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal := by
  rw [PRGScheme.prgAdvantage, ToVCVio.toReal_boolDist_evalDist,
    ← (prgRealExperiment_prgRed_evalDistEq prp prg j b adversary).prEvent_eq,
    ← (prgIdealExperiment_prgRed_evalDistEq prp prg j b adversary).prEvent_eq]

end PRFPRNGScheme
