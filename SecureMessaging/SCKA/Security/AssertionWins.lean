/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Defs

/-!
# SCKA security with assertion wins

In Figure 1 of [SCKA], the keyword `assert` marks winning conditions: the adversary also wins when
a correctness assertion fails. `securityExp` returns only whether the adversary guesses the
challenge bit, and the game state records the assertions in its flag `correct`.

**Definitions.**

- `securityExpWithAssertions`: the security experiment that also accepts when `correct` is false at
  the end of the run.
- `sckaSecAdvantage`: its advantage `Adv^sec = |Pr[win] - 1/2|`, beside the guessing advantage
  `Adv^guess` of `securityExp` (`sckaGuessAdvantage`).

**Main result.** `sckaSecAdvantage_le_add`: if, for every challenge bit and every possible pair of
initial party states, an assertion fails with probability at most `δ`, then
`Adv^sec ≤ Adv^guess + δ`.

## References

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace SCKAScheme

variable {IK StA StB I Rho Rand : Type}

/-- **Security experiment with assertion wins** (Fig. 1 of [SCKA]): as `securityExp`, except that
the adversary also wins when a correctness assertion fails during the run, that is, when the final
game state has `correct = false`. -/
-- ANCHOR: securityExpWithAssertions
def securityExpWithAssertions [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    ProbComp Bool := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  let b ← $ᵗ Bool
  let (b', state) ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
    (initGameState stA stB)
  return (b == b' || !state.correct)
-- ANCHOR_END: securityExpWithAssertions

/-- Security advantage `Adv^sec`, the guessing advantage in the game with assertion wins:
`|Pr[securityExpWithAssertions = true] - 1/2|`. -/
-- ANCHOR: sckaSecAdvantage
noncomputable def sckaSecAdvantage [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) : ℝ :=
  |(Pr{let x ← securityExpWithAssertions scka adversary vulnA vulnB}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: sckaSecAdvantage

/-- One run of the security experiment: the challenge bit, the adversary's guess, and the final
game state. -/
private def securityRun [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    ProbComp (Bool × Bool × GameState StA StB I Rho) := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  let b ← $ᵗ Bool
  let z ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
    (initGameState stA stB)
  return (b, z)

/-- `securityExp` checks the guess of a run. -/
private theorem securityExp_eq_map_securityRun [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    securityExp scka adversary vulnA vulnB =
      (fun r => r.1 == r.2.1) <$> securityRun scka adversary vulnA vulnB := by
  simp only [securityExp, securityRun, map_bind, map_pure]

/-- `securityExpWithAssertions` checks the guess and the correctness flag of a run. -/
private theorem securityExpWithAssertions_eq_map_securityRun [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    securityExpWithAssertions scka adversary vulnA vulnB =
      (fun r => r.1 == r.2.1 || !r.2.2.correct) <$> securityRun scka adversary vulnA vulnB := by
  simp only [securityExpWithAssertions, securityRun, map_bind, map_pure]

/-- Assume that, for every challenge bit `b`, every initial key `ik`, and every possible pair of
initial party states `stA`, `stB` for `ik`, a correctness assertion fails in the run of
`adversary` against the oracles of `G_b` from `initGameState stA stB` with probability at most
`δ < ∞`. Then `Adv^sec ≤ Adv^guess + δ`: a run accepted by `securityExpWithAssertions` is
accepted by `securityExp` or ends with a failed assertion. -/
-- ANCHOR: sckaSecAdvantage_le_add
theorem sckaSecAdvantage_le_add [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand)
    {δ : ℝ≥0∞} (hδ : δ ≠ ∞)
    (h : ∀ ik, ∀ stA ∈ support (scka.initA ik), ∀ stB ∈ support (scka.initB ik), ∀ b,
      Pr{let z ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
          (initGameState stA stB)}[z.2.correct = false] ≤ δ) :
    sckaSecAdvantage scka adversary vulnA vulnB ≤
      sckaGuessAdvantage scka adversary vulnA vulnB + δ.toReal
-- ANCHOR_END: sckaSecAdvantage_le_add
    := by
  have hg : Pr{let x ← securityExp scka adversary vulnA vulnB}[x = true] =
      Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true] := by
    rw [securityExp_eq_map_securityRun, prEvent_map]
  have ha : Pr{let x ← securityExpWithAssertions scka adversary vulnA vulnB}[x = true] =
      Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true ∨
        r.2.2.correct = false] := by
    rw [securityExpWithAssertions_eq_map_securityRun, prEvent_map]
    congr 2
    funext r
    simp
  have hf : Pr{let r ← securityRun scka adversary vulnA vulnB}[r.2.2.correct = false] ≤ δ := by
    simp only [securityRun]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun ik _ => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun stA hA => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun stB hB => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b _ => ?_
    simpa [bind_pure_comp, prEvent_map, Function.comp_def] using h ik stA hA stB hB b
  have hle : Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true] ≤
      Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true ∨
        r.2.2.correct = false] :=
    prEvent_mono_of_support _ _ _ fun _ _ hr => Or.inl hr
  have hor := prEvent_or_le (securityRun scka adversary vulnA vulnB)
    (fun r => (r.1 == r.2.1) = true) (fun r => r.2.2.correct = false)
  have hne : ∀ p : Bool × Bool × GameState StA StB I Rho → Prop,
      Pr{let r ← securityRun scka adversary vulnA vulnB}[p r] ≠ ∞ :=
    fun p => ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  have h1 := ENNReal.toReal_mono (hne _) hle
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne _, hne _⟩) hor
  rw [ENNReal.toReal_add (hne _) (hne _)] at h2
  have h3 := ENNReal.toReal_mono hδ hf
  unfold sckaSecAdvantage sckaGuessAdvantage
  rw [ha, hg]
  set g := (Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true]).toReal
  set a := (Pr{let r ← securityRun scka adversary vulnA vulnB}[(r.1 == r.2.1) = true ∨
    r.2.2.correct = false]).toReal
  rcases le_total (1 / 2 : ℝ) a with hpos | hneg
  · rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (g - 1 / 2)]
  · rw [abs_of_nonpos (by linarith)]
    linarith [neg_abs_le (g - 1 / 2)]

end SCKAScheme
