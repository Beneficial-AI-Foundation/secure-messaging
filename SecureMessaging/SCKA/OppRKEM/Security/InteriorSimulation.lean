/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.InteriorView
public import SecureMessaging.RKEM.Security.PrefixBound

/-!
# Prefix simulation at an interior epoch

An interior target follows a simulated prefix of `n` rounds and one preceding round. Replacing
the prefix costs at most `2 * εbase + 2 * n * εupd` in each fixed challenge branch. The preceding
round, challenged round, future rounds, and fresh lookahead are sampled honestly under the
same public parameter.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)

private theorem simulatedPrefix_length (role : ChainRole) (par : Par) (n : ℕ)
    (boundary : SimulatedKey EK DK leak.KeygenRand sim.Aux)
    (history : (EK × DK) × List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
    (h : history ∈ support (simulatedPrefix sim role par n boundary)) : history.2.length = n := by
  induction n generalizing role boundary history with
  | zero =>
    simp only [simulatedPrefix, mem_support_pure_iff] at h
    subst history
    rfl
  | succ n ih =>
    simp only [simulatedPrefix, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨peer, _, prev, hp, round, _, rfl⟩ := h
    simp [ih role.other peer prev hp]

variable [SampleableType K]

/-- Observe a normalized masked tape, choosing the target's shared key independently when
`b = true`. The key is sampled after the tape supplied to this distinguisher. -/
def selectedChainObserver (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand :=
  fun par initial rounds lookahead => do
    let key ← $ᵗ K
    observe (maskTape t fill (selectedTape b t key
      (⟨par, initial, rounds, lookahead⟩ :
        ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand).agree))

/-- Sample a simulated prefix and two honest rounds, then expose the interior masked view.
`role` sends the preceding round; its peer boundary closes the `n` simulated rounds. -/
def interiorPrefixExp (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let par ← rkem.rsetup
  let boundary ← simulatedKey sim role.other par
  let history ← simulatedPrefix sim role.other par n boundary
  let prev ← chainRoundRleak leak role par boundary.updated
  let target ← chainRoundRleak leak role.other par prev.updated
  let rest ← chainRleak leak role par target.updated q
  let lookahead ← chainFreshRleak leak (role.advance q) par
  let key ← $ᵗ K
  observe (interiorViewTape fill par history.1 history.2 prev.ciphertext prev.fresh.1
    prev.senderKey ⟨target.fresh.1, target.updated, prev.updated.1, target.ciphertext,
      if b then key else target.senderKey, rest, lookahead⟩)

/-- The explicit interior-prefix experiment is the general prefix simulation hybrid with
its normalized target-masked observer. -/
theorem interiorPrefixExp_eq (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    interiorPrefixExp sim role n q fill observe b =
      prefixTailExp sim role n (q + 2) (selectedChainObserver (n + 2) fill observe b) := by
  simp only [interiorPrefixExp, prefixTailExp, chainRleak, bind_assoc, pure_bind,
    ChainRole.other_other, ChainRole.advance, selectedChainObserver]
  apply bind_congr
  intro par
  apply bind_congr
  intro boundary
  apply bind_congr_of_forall_mem_support
  intro history hh
  have hl := simulatedPrefix_length sim role.other par n boundary history hh
  apply bind_congr
  intro prev
  apply bind_congr
  intro target
  apply bind_congr
  intro rest
  apply bind_congr
  intro lookahead
  apply bind_congr
  intro key
  rw [← hl, interiorViewTape_eq_mask]

/-- An interior target's simulated prefix costs one base-key simulation error and one
updated-key simulation error per replaced round, in each fixed challenge branch. -/
theorem interiorPrefixExp_dist_le (rec : leak.KeygenReconstruction) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) (εbase εupd εctxt : ℝ)
    (h : rkem.SimulationBounds sim εbase εupd εctxt) :
    (interiorPrefixExp sim (ChainRole.A.advance n) n q fill observe b).boolDistAdvantage
      (honestChainExp leak .A (n + (q + 2))
        (selectedChainObserver (n + 2) fill observe b)) ≤ 2 * εbase + 2 * (n : ℝ) * εupd := by
  rw [interiorPrefixExp_eq]
  exact honestChain_prefix_simulation_le sim rec .A n (q + 2) _ εbase εupd εctxt h

variable {Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Sampling the selected key before the tape or inside its observer gives the same
initialized adaptive experiment. -/
theorem selectedMaskedExp_eq_honestChain (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (b : Bool) :
    selectedMaskedExp leak hDet ecEk ecCt mode t fill adv q b =ᵈ
      honestChainExp leak .A q (selectedChainObserver t fill
        (recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t false) t adv) b) := by
  simp only [selectedMaskedExp, honestChainExp, selectedChainObserver]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Replacing the first `n` rounds before an adaptive challenge at epoch `n + 2` costs at
most `2 * εbase + 2 * n * εupd` in each selected masked experiment. -/
theorem selectedMaskedExp_interior_prefix_dist_le (rec : leak.KeygenReconstruction)
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (b : Bool) (εbase εupd εctxt : ℝ)
    (h : rkem.SimulationBounds sim εbase εupd εctxt) :
    (interiorPrefixExp sim (ChainRole.A.advance n) n q fill
      (recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update mode (n + 2) false) (n + 2) adv) b).boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) b) ≤
        2 * εbase + 2 * (n : ℝ) * εupd := by
  have he := (selectedMaskedExp_eq_honestChain hDet ecEk ecCt mode (n + 2) fill adv
    (n + (q + 2)) b).prEvent_eq (· = true)
  simpa only [ProbComp.boolDistAdvantage, he] using
    interiorPrefixExp_dist_le sim rec n q fill
      (recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update mode (n + 2) false) (n + 2) adv) b εbase εupd εctxt h

end oppRkemCKA.rleakSampler
