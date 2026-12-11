/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.Hybrids
public import ToVCVio.OracleComp.Constructions.SampleableType

/-!
# PRF-PRNG security of `fromPRPPRG` — Fact C and the level congruence

Fact C (`updateWork_real_none_evalDistEq`): on input `⊥`, the update at level `real` has the
distribution of the update at level `uniformSeed`, for every current state `σ`. The update draws
`x ←$ X` and computes `G(Π_σ(x))`, and `Π_σ` is a bijection of `X`. The fact needs no assumption on
`Π`.

The level congruence (`hybImpl_run_congr_lvl`): an oracle of the hybrid reads the level function
only at the current clock position. Two level functions that agree at the clock give the same
step.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type}

variable [SampleableType S] [SampleableType X] [SampleableType R]

/-- Fact C. Let `σ` be a state slot and `k` a continuation. Then the update at level `real` on input
`⊥` followed by `k` has the distribution of the update at level `uniformSeed` followed by `k`. -/
theorem updateWork_real_none_evalDistEq (prp : PRPScheme S X) (prg : PRGScheme X (S × R))
    (ev : X → ProbComp X) (lazy : Bool) (σ : Option S) {γ : Type}
    (k : Option S × R → ProbComp γ) :
    (updateWork prp prg ev lazy .real σ none >>= k) =ᵈ
      (updateWork prp prg ev lazy .uniformSeed σ none >>= k) := by
  simp only [updateWork, monadLift_self, Option.elim_none, bind_assoc, pure_bind, bind_map_left]
  refine (EvalDistEq.bind_right _ fun s =>
    ToVCVio.bind_uniformSample_evalDistEq_of_bijective (prp.toBlockCipher.perm_bijective s)
      fun y => k (seedPair prg y)).trans ?_
  exact EvalDistEq.bind_const _ _

/-! ## Level congruence -/

section Congr

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (lazy : Bool)

/-- Let `lvl₁` and `lvl₂` agree at the clock of the hybrid state `h`. Then every oracle of the
hybrid with `lvl₁` runs from `h` as the oracle with `lvl₂`. -/
theorem hybImpl_run_congr_lvl {lvl₁ lvl₂ : ℕ → WorkLevel S R} (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (hl : lvl₁ h.clock = lvl₂ h.clock) :
    (hybImpl prp prg ev lazy lvl₁ b F t).run h = (hybImpl prp prg ev lazy lvl₂ b F t).run h := by
  rcases t with ((((n | i) | i) | i) | u)
  · rfl
  · change hybProcess prp prg ev lazy lvl₁ i h = hybProcess prp prg ev lazy lvl₂ i h
    simp only [hybProcess, hl]
  · change hybChallPrf prp prg ev lvl₁ b F i h = hybChallPrf prp prg ev lvl₂ b F i h
    simp only [hybChallPrf, hl]
  · change hybChallPrng prp prg ev lazy lvl₁ b i h = hybChallPrng prp prg ev lazy lvl₂ b i h
    simp only [hybChallPrng, hl]
  · rfl

end Congr

end PRFPRNGScheme
