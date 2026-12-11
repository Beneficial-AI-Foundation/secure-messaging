/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.HybridSupport
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine

/-!
# PRF-PRNG security of `fromPRPPRG` — the `G` step

The `G` step of the hop `H_j → H_{j+1}` replaces the work at clock position `j` at level
`uniformSeed` (`H_j^Π`) with level `uniformPair` (`H_{j+1}`). The PRG reduction `P_{b,j}` (`prgRed`)
runs the eager hybrid with its challenge `y` at position `j` (level `given y`). Its real PRG run is
`H_j^Π` (`prgRealExperiment_prgRed_evalDistEq`), and its ideal run is `H_{j+1}`
(`prgIdealExperiment_prgRed_evalDistEq`).

[DEFERRAL]
The PRG game draws `y` before the run. The hybrid at a level `ℓ` draws the work at position `j`
when the attempt at `j` runs. The slot hybrid (`hybSlotImpl`) is in between: it holds `y` in a slot,
draws it at clock `j` if the slot is empty, and stores it after the attempt at `j`. Two
simulations relate it to the two runs.
- The slot hybrid followed by a draw of an empty slot has the law of a draw of `y` followed by the
  hybrid with `given y` (`hybSlot_run'_evalDistEq_given`). A call away from `j` does not read
  `y`. A call at `j` takes `y` from the slot, or draws it if the slot is empty, before it tests for
  an attempt. If the call is no attempt, it is a uniform or `corr` query, which does not use the
  level `given y`, and the slot stays as it was.
- The slot hybrid has the law of the hybrid at level `ℓ` (`hybSlot_run'_evalDistEq_level`) if the
  draw of `y` followed by the work at level `given y` has the law of the work at level `ℓ`
  (`SlotMatch`). The slot is empty at clock `j`, because only the attempt at `j` fills it.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

/-! ## The slot hybrid -/

/-- The slot hybrid for position `j`, the draw `d` and the level `ℓ`. At clock `j` it takes `y` from
the slot, or draws `y ← d` if the slot is empty, runs the eager hybrid with `given y`, and stores
`y` after an attempt. Away from clock `j` it runs the eager hybrid with the level function
`hybLevelAt j ℓ` and keeps the slot. -/
def hybSlotImpl (d : ProbComp (S × R)) (ℓ : WorkLevel S R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × Option (S × R)) ProbComp) :=
  fun t => StateT.mk fun p =>
    if p.1.clock = j then do
      let y ← p.2.elim d pure
      let z ← (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F t).run p.1
      pure (z.1, (z.2, if isAttempt t then some y else p.2))
    else do
      let z ← (hybImpl prp prg pure false (hybLevelAt j ℓ) b F t).run p.1
      pure (z.1, (z.2, p.2))

/-- The eager hybrid with `given y`, with `y` kept in the state. -/
def hybGivenImpl :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × (S × R)) ProbComp) :=
  fun t => StateT.mk fun p =>
    (fun z => (z.1, (z.2, p.2))) <$>
      (hybImpl prp prg pure false (hybLevelAt j (.given p.2)) b F t).run p.1

/-- Let `y` be a pair. Then the run of the hybrid with `y` in the state is the run of the eager
hybrid with `given y`, with `y` attached. -/
theorem hybGivenImpl_run (y : S × R) {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α)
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

/-- Let `t` be an oracle and `p` a state of the slot hybrid. Then one call of `t` followed by a
draw of an empty slot has the law of a draw of an empty slot followed by one call of `t` in the
hybrid with `y` in the state. -/
theorem hybSlotImpl_given_step (d : ProbComp (S × R)) (ℓ : WorkLevel S R)
    (t : (pppSecuritySpec S X R).Domain) (p : HybState S X R × Option (S × R)) :
    (hybSlotImpl prp prg j b F d ℓ t).run p >>=
        (fun z => ((fun y => (z.2.1, y)) <$> z.2.2.elim d pure) >>= fun s => pure (z.1, s)) =ᵈ
      ((fun y => (p.1, y)) <$> p.2.elim d pure) >>=
        fun s => (hybGivenImpl prp prg j b F t).run s := by
  obtain ⟨h, o⟩ := p
  by_cases hj : h.clock = j
  · cases ht : isAttempt t
    · have hg : ∀ y, (hybImpl prp prg pure false (hybLevelAt j (.given y)) b F t).run h =
          (hybImpl prp prg pure false (hybLevelAt j ℓ) b F t).run h := fun y =>
        hybImpl_run_of_not_attempt prp prg b F (pure : X → ProbComp X) false _ _ ht h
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
empty slot has the output distribution of a draw `y ← d` followed by the eager hybrid with
`given y` from `s`. -/
theorem hybSlot_run'_evalDistEq_given (d : ProbComp (S × R)) (ℓ : WorkLevel S R)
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

/-- The step hypothesis of the slot hybrid for the level `ℓ` and the draw `d`: at clock `j`, from a
state with `ModeInv j`, a draw `y ← d` followed by an oracle of the hybrid with `given y` has the
law of the oracle of the hybrid at level `ℓ`. -/
def SlotMatch (d : ProbComp (S × R)) (ℓ : WorkLevel S R) : Prop :=
  ∀ (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R), h.clock = j → ModeInv j h →
    (do
      let y ← d
      (hybImpl prp prg (pure : X → ProbComp X) false (hybLevelAt j (.given y)) b F t).run h) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) false (hybLevelAt j ℓ) b F t).run h

/-- The invariant of the slot hybrid: the slot is empty up to clock `j`, and `ModeInv j` holds. -/
def SlotInv (p : HybState S X R × Option (S × R)) : Prop :=
  (p.1.clock ≤ j → p.2 = none) ∧ ModeInv j p.1

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `σ₀` be an initial state slot. Then the initial state with an empty slot satisfies
`SlotInv`. -/
theorem slotInv_init (σ₀ : Option S) : SlotInv j (HybState.init (X := X) (R := R) σ₀, none) :=
  ⟨fun _ => rfl, fun hp => absurd hp (by simp only [HybState.init, initGameState,
    Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `p` satisfy `SlotInv`. Then every state that an oracle of the slot hybrid reaches from `p`
satisfies `SlotInv`. -/
theorem hybSlotImpl_slotInv (d : ProbComp (S × R)) (ℓ : WorkLevel S R)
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
    cases ht : isAttempt t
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

/-- Let `SlotMatch` hold for `d` and `ℓ`, and let `A` be a PRF-PRNG adversary. Then the slot
hybrid from the initial state with an empty slot has the output distribution of the eager hybrid
at level `ℓ`. -/
theorem hybSlot_run'_evalDistEq_level (d : ProbComp (S × R)) (ℓ : WorkLevel S R)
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

/-! ## Matching the work at position `j` -/

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `y` be a pair. Then the update at level `given y` returns `y`. -/
theorem updateWork_given {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (ev : X → m X) (lazy : Bool)
    (y : S × R) (σ : Option S) (i : Option X) :
    updateWork prp prg ev lazy (.given y) σ i = pure (some y.1, y.2) :=
  rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `y` be a pair. Then the cache miss at level `given y` returns `y`. -/
theorem missWork_given {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (ev : X → m X) (y : S × R)
    (mode : EvalMode) (σ : Option S) (i : X) :
    missWork prp prg ev (.given y) mode σ i = pure (y, σ) := by
  cases mode <;> rfl

/-- Let the level `ℓ` select `ρ` at a PRF entry, and let a draw `y ← d` followed by the pair `y`
have the law of the update and of the cache miss with `ρ` at level `ℓ`. Then `SlotMatch` holds for
`d` and `ℓ`. -/
theorem slotMatch_of (d : ProbComp (S × R)) (ℓ : WorkLevel S R) (hE : ℓ.entryMode = .rho)
    (hU : ∀ (σ : Option S) (i : Option X),
      (fun y : S × R => (some y.1, y.2)) <$> d =ᵈ
        updateWork prp prg (pure : X → ProbComp X) false ℓ σ i)
    (hM : ∀ (σ : Option S) (i : X),
      (fun y : S × R => (y, σ)) <$> d =ᵈ
        missWork prp prg (pure : X → ProbComp X) ℓ .rho σ i) :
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
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, updateWork_given, pure_bind]
        refine EvalDistEq.trans ?_ ((hU _ _).bind_left _)
        rw [bind_map_left]
  · change (d >>= fun y => (hybChallPrf prp prg pure (hybLevelAt j (.given y)) b F i).run h) =ᵈ
      (hybChallPrf prp prg pure (hybLevelAt j ℓ) b F i).run h
    simp only [hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte]
      exact EvalDistEq.bind_const _ _
    · have hm : ∀ ℓ' : WorkLevel S R, ℓ'.entryMode = .rho →
          (if h.game.prf = true then h.mode else ℓ'.entryMode) = .rho := fun ℓ' h' => by
        by_cases hp : h.game.prf = true
        · simp only [hp, ↓reduceIte]
          exact hmode hp hj.le
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, h']
      cases hk : h.cache i
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, hm _ hE,
          hm (.given _) rfl, missWork_given, pure_bind]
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
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, hlG, hlℓ, updateWork_given, pure_bind]
      refine EvalDistEq.trans ?_ ((hU _ _).bind_left _)
      rw [bind_map_left]
  · exact EvalDistEq.bind_const _ _

/-- Let `F` be a function. Then `SlotMatch` holds for the draw `G(x)`, `x ←$ X`, and the level
`uniformSeed`. -/
theorem slotMatch_uniformSeed :
    SlotMatch prp prg j b F (prg.gen <$> ($ᵗ X : ProbComp X)) .uniformSeed :=
  slotMatch_of prp prg j b F _ _ rfl
    (fun σ i => by
      simp only [updateWork, monadLift_self, Functor.map_map]
      exact EvalDistEq.refl _)
    (fun σ i => by simp only [missWork, monadLift_self, Functor.map_map, EvalDistEq.refl])

/-- Let `F` be a function. Then `SlotMatch` holds for the draw `(σ', R) ←$ S × R` and the level
`uniformPair`. -/
theorem slotMatch_uniformPair :
    SlotMatch prp prg j b F ($ᵗ (S × R) : ProbComp (S × R)) .uniformPair :=
  slotMatch_of prp prg j b F _ _ rfl
    (fun σ i => by simp only [updateWork, monadLift_self, Bool.false_eq_true, ↓reduceIte,
      EvalDistEq.refl])
    (fun σ i => by simp only [missWork, monadLift_self, EvalDistEq.refl])

variable [SampleableType (X → R)]

/-- Let `SlotMatch` hold for the draw `d` and the level `ℓ` for every function `F`. Then a draw
`y ← d` followed by the eager hybrid with `given y` has the output distribution of the eager
hybrid at level `ℓ`. -/
theorem hybExp_given_evalDistEq (d : ProbComp (S × R)) (ℓ : WorkLevel S R)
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

/-- The PRG reduction `P_{b,j}` for world `b` and position `j`, with an eager random function: on
the challenge `y`, it runs the eager hybrid with the level `given y` at position `j`, which draws
`F ←$ (X → R)`. The hops use this form. The security theorems use `prgRedLazy`, which draws `F(I)`
at the first query of `I` and has the same PRG advantage. -/
def prgRed (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => hybExp prp prg pure false (hybLevelAt j (.given y)) b adversary

/-- Let `A` be a PRF-PRNG adversary. Then the real PRG run of `P_{b,j}` has the output
distribution of `H_j^Π`. -/
theorem prgRealExperiment_prgRed_evalDistEq (adversary : PPPAdversary S X R) :
    prg.prgRealExperiment (prgRed prp prg j b adversary) =ᵈ
      hybGamePi prp prg j b adversary := by
  have h := hybExp_given_evalDistEq prp prg j b _ _ (fun F => slotMatch_uniformSeed prp prg j b F)
    adversary
  rw [bind_map_left] at h
  exact h

/-- Let `A` be a PRF-PRNG adversary. Then the ideal PRG run of `P_{b,j}` has the output
distribution of `H_{j+1}`. -/
theorem prgIdealExperiment_prgRed_evalDistEq (adversary : PPPAdversary S X R) :
    PRGScheme.prgIdealExperiment (prgRed prp prg j b adversary) =ᵈ
      hybGame prp prg (j + 1) b adversary := by
  rw [hybGame, ← hybLevelAt_uniformPair]
  exact hybExp_given_evalDistEq prp prg j b _ _ (fun F => slotMatch_uniformPair prp prg j b F)
    adversary

/-- The `G` step of the hop `H_j → H_{j+1}`. Let `A` be a PRF-PRNG adversary, `b` a world and `j`
a position. Then `|Pr[H_j^Π = 1] - Pr[H_{j+1} = 1]| ≤ Adv^prg(P_{b,j})`. -/
theorem hybGamePi_sub_hybGame_succ_le_prgAdvantage (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGame prp prg (j + 1) b adversary}[x = true]).toReal| ≤
      (prg.prgAdvantage (prgRed prp prg j b adversary)).toReal := by
  rw [PRGScheme.prgAdvantage, ToVCVio.toReal_boolDist_evalDist,
    ← (prgRealExperiment_prgRed_evalDistEq prp prg j b adversary).prEvent_eq,
    ← (prgIdealExperiment_prgRed_evalDistEq prp prg j b adversary).prEvent_eq]

end PRFPRNGScheme
