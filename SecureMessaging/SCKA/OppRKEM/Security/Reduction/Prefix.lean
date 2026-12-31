/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Reduction.Bootstrap
public import SecureMessaging.RKEM.Security.Prefix

/-!
# Simulating the rounds before an interior challenge

For a target at epoch `n + 2`, `interiorViewTape` combines the first `n` rounds, the
preceding round, the target challenge and the subsequent rounds.

Assume fresh-key reconstruction and joint ratchet simulation. For either challenge bit,
simulating the first `n` rounds changes the acceptance probability by at most
`2 · εbase + 2 · n · εupd` (`selectedMaskedExp_interior_prefix_dist_le`).
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

/-- Masking leaves a history unchanged when all its receiving epochs precede the target. -/
theorem maskRoundsFrom_eq_before (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) (h : e + rounds.length < t) :
    maskRoundsFrom t fill e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    have hf : ¬masksFresh t e := by unfold masksFresh; simp only [List.length_cons] at h; omega
    have hu : t ≠ e + 1 := by simp only [List.length_cons] at h; omega
    simp only [maskRoundsFrom, maskRound, maskFresh, maskUpdated, hf, hu, ite_false]
    rw [ih (e + 1) (by simp only [List.length_cons] at h; omega)]

/-- Shared-key replacement leaves all rounds strictly before the selected epoch unchanged. -/
theorem replaceRoundsKeys_eq_before (t e : ℕ) (key : K)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) (h : e + rounds.length ≤ t) :
    replaceRoundsKeys t key e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    have he : e ≠ t := by simp only [List.length_cons] at h; omega
    simp only [replaceRoundsKeys, replaceRoundKeys, he, ite_false]
    rw [ih (e + 1) (by simp only [List.length_cons] at h; omega)]

/-- Reconstruct an interior target's masked tape from its earlier history, the preceding
round's public fields and shared key, and its forward-security view. -/
def interiorViewTape (fill : MaskFillers DK RKey REnc) (par : Par) (initial : EK × DK)
    (history : List (ChainRoundRleak EK DK CT K RKey REnc)) (ct : CT) (ek : EK) (key : K)
    (view : ForwardSuffixView EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  ⟨par, initial, history.map ChainRoundRleak.agree ++
    ⟨⟨(ek, fill.secret), ct, key, key, (view.peerEK, fill.secret)⟩,
      fill.keygen, fill.encaps⟩ :: (bootstrapViewTape fill par view).rounds, view.lookahead⟩

/-- The reconstructed interior view equals agreement normalization, target-key selection,
and masking of the complete tape. The target follows the history and one preceding round. -/
theorem interiorViewTape_eq_mask (fill : MaskFillers DK RKey REnc) (par : Par)
    (initial : EK × DK) (history : List (ChainRoundRleak EK DK CT K RKey REnc))
    (prev target : ChainRoundRleak EK DK CT K RKey REnc)
    (rest : List (ChainRoundRleak EK DK CT K RKey REnc)) (lookahead : (EK × DK) × RKey)
    (b : Bool) (key : K) :
    maskTape (history.length + 2) fill
      (selectedTape b (history.length + 2) key
        (⟨par, initial, history ++ prev :: target :: rest, lookahead⟩ :
          ChainTapeRleak Par EK DK CT K RKey REnc).agree) =
      interiorViewTape fill par initial history prev.ciphertext prev.fresh.1 prev.senderKey
        ⟨target.fresh.1, target.updated, prev.updated.1, target.ciphertext,
          if b then key else target.senderKey, rest, lookahead⟩ := by
  have hr : replaceRoundsKeys (history.length + 2) key 1
      ((history ++ prev :: target :: rest).map ChainRoundRleak.agree) =
      history.map ChainRoundRleak.agree ++ prev.agree ::
        replaceRoundKeys (history.length + 2) key (history.length + 2) target.agree ::
        rest.map ChainRoundRleak.agree := by
    simp only [List.map_append, List.map_cons, replaceRoundsKeys_append]
    rw [replaceRoundsKeys_eq_before _ _ _ _ (by simp only [List.length_map]; omega)]
    simp only [List.length_map, replaceRoundsKeys,
      show 1 + history.length + 1 = history.length + 2 by omega]
    rw [replaceRoundsKeys_eq_of_lt _ _ _ (by omega)]
    simp [replaceRoundKeys, show 1 + history.length ≠ history.length + 2 by omega]
  cases b <;>
    simp only [selectedTape, Bool.false_eq_true, ite_false, ite_true,
      ChainTapeRleak.agree, replaceTapeKeys] <;>
    try rw [hr]
  all_goals
    simp only [List.map_append, List.map_cons, maskTape, List.length_append, List.length_cons,
      List.length_map, maskRoundsFrom_append]
    rw [maskRoundsFrom_eq_before _ _ _ _ (by
      simpa only [List.length_map] using (show 1 + history.length < history.length + 2 by omega))]
    simp only [maskRoundsFrom]
    rw [maskRoundsFrom_eq_of_lt _ _ _ (by omega)]
    simp (disch := omega) [interiorViewTape, bootstrapViewTape, ChainRoundRleak.agree,
      maskRound, maskFresh, maskUpdated, masksFresh]
    simp [replaceRoundKeys, Nat.add_comm]

/-! ## Simulation of the first `n` rounds -/

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)

private theorem simulatedPrefix_length (role : Role) (par : Par) (n : ℕ)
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
    simp [ih role.peer peer prev hp]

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

/-- Simulate `n` rounds, then sample the rest of the chain. Party `role` sends at epoch
`n + 1` and its peer sends at the target epoch `n + 2`. -/
def interiorPrefixExp (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let par ← rkem.rsetup
  let boundary ← simulatedKey sim role.peer par
  let history ← simulatedPrefix sim role.peer par n boundary
  let prev ← chainRoundRleak leak role par boundary.updated
  let target ← chainRoundRleak leak role.peer par prev.updated
  let rest ← chainRleak leak role par target.updated q
  let lookahead ← (role.advance q).keygenRleak leak par
  let key ← $ᵗ K
  observe (interiorViewTape fill par history.1 history.2 prev.ciphertext prev.fresh.1
    prev.senderKey ⟨target.fresh.1, target.updated, prev.updated.1, target.ciphertext,
      if b then key else target.senderKey, rest, lookahead⟩)

/-- The explicit interior-prefix experiment is the general prefix simulation hybrid with
its normalized target-masked observer. -/
theorem interiorPrefixExp_eq (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    interiorPrefixExp sim role n q fill observe b =
      prefixTailExp sim role n (q + 2) (selectedChainObserver (n + 2) fill observe b) := by
  simp only [interiorPrefixExp, prefixTailExp, chainRleak, bind_assoc, pure_bind,
    Role.peer_peer, Role.advance, selectedChainObserver]
  apply bind_congr
  intro par
  apply bind_congr
  intro boundary
  apply bind_congr_of_forall_mem_support
  intro history hh
  have hl := simulatedPrefix_length sim role.peer par n boundary history hh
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
    (interiorPrefixExp sim (Role.A.advance n) n q fill observe b).boolDistAdvantage
      (honestChainExp leak .A (n + (q + 2))
        (selectedChainObserver (n + 2) fill observe b)) ≤ 2 * εbase + 2 * (n : ℝ) * εupd := by
  rw [interiorPrefixExp_eq]
  exact honestChain_prefix_simulation_le sim rec .A n (q + 2) _ εbase εupd εctxt h

variable [DecidableEq K] [DecidableEq Sym]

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
    (interiorPrefixExp sim (Role.A.advance n) n q fill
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

end rleakSampler

end oppRkemCKA
