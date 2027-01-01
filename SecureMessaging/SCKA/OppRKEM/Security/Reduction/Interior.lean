/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Reduction.Prefix
public import SecureMessaging.RKEM.Security.Suffix

/-!
# Reduction for an interior epoch

`interiorSecurityReduction` embeds an RKEM forward-security challenge at epoch `n + 2`.
It simulates the first `n` rounds and the preceding ciphertext.

Assume fresh-key reconstruction, simulation bounds `(εbase, εupd, εctxt)` and FS-IND-CPA
advantage at most `εFS` for this reduction. The difference in acceptance probabilities
at this epoch is at most `2 · εFS + 4 · (εbase + n · εupd + εctxt)`
(`selectedMaskedExp_interior_dist_le`).
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

namespace Security

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
variable (rec : leak.KeygenReconstruction)

private theorem simulatedKey_reconstruct (role : Role) (par : Par)
    (key : SimulatedKey EK DK leak.KeygenRand sim.Aux)
    (h : key ∈ support (simulatedKey sim role par)) :
    (⟨rec.forRole role par key.coins, key.coins, key.updated, key.aux⟩ :
      SimulatedKey EK DK leak.KeygenRand sim.Aux) = key := by
  simp only [simulatedKey, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨fresh, hf, out, _, rfl⟩ := h
  simp only [rec.forRole_eq role par fresh hf]

variable [SampleableType K]

/-- Reconstruct the first `n` rounds from the joint ciphertext view and mask the decapsulation
keys and coins of epoch `n + 2`. Return `false` if the suffix contains no target round. -/
def interiorJointObserver (role : Role) (n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) (par : Par) (view : CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand)
    (rounds : List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
    (lookahead : (EK × DK) × leak.KeygenRand) : ProbComp Bool := do
  let (aux, coins, peer, ct, (ek, ownEK), (key, _)) := view.1
  let history ← simulatedPrefix sim role.peer par n
    ⟨rec.forRole role.peer par coins, coins, peer, aux⟩
  let randomKey ← $ᵗ K
  match rounds with
  | [] => pure false
  | target :: rest =>
    observe (interiorViewTape fill par history.1 history.2 ct ek key
      ⟨target.fresh.1, target.updated, ownEK, target.ciphertext,
        if b then randomKey else target.senderKey, rest, lookahead⟩)

/-- The real joint-ciphertext branch has the distribution of the interior prefix hybrid,
including every later decapsulation key and coin and the fresh lookahead pair. -/
theorem interiorJointObserver_real (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    jointSuffixExp sim role (q + 1) (interiorJointObserver sim rec role n fill observe b) false =ᵈ
      interiorPrefixExp sim role n q fill observe b := by
  rw [jointSuffixExp_real]
  simp only [interiorPrefixExp]
  refine EvalDistEq.bind_right _ fun par => ?_
  refine EvalDistEq.bind_congr_of_support _ fun peer hp => ?_
  rw [← chainRoundRleak_forget leak role par peer.updated, bind_map_left]
  simp only [chainRleak, bind_assoc, pure_bind, Role.peer_peer, Role.advance,
    interiorJointObserver, simulatedKey_reconstruct sim rec role.peer par peer hp]
  have hs := EvalDistEq.bind_bind_swap
    (do
      let prev ← chainRoundRleak leak role par peer.updated
      let target ← chainRoundRleak leak role.peer par prev.updated
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← (role.advance q).keygenRleak leak par
      pure (prev, target, rest, lookahead))
    (simulatedPrefix sim role.peer par n peer)
    (fun data history => do
      let randomKey ← $ᵗ K
      observe (interiorViewTape fill par history.1 history.2 data.1.ciphertext data.1.fresh.1
        data.1.senderKey ⟨data.2.1.fresh.1, data.2.1.updated, data.1.updated.1,
          data.2.1.ciphertext, if b then randomKey else data.2.1.senderKey,
          data.2.2.1, data.2.2.2⟩))
  simpa only [bind_assoc, pure_bind] using hs

/-- Replacing the preceding ciphertext costs at most twice the joint ciphertext-simulation
bound, in each fixed target-key branch. -/
theorem interiorJointObserver_dist_le (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) (εbase εupd εctxt : ℝ)
    (h : rkem.SimulationBounds sim εbase εupd εctxt) :
    (jointSuffixExp sim role (q + 1)
      (interiorJointObserver sim rec role n fill observe b) true).boolDistAdvantage
      (interiorPrefixExp sim role n q fill observe b) ≤ 2 * εctxt := by
  have he := (interiorJointObserver_real sim rec role n q fill observe b).prEvent_eq (· = true)
  simpa only [ProbComp.boolDistAdvantage, he] using
    jointSuffixExp_dist_le sim role (q + 1)
      (interiorJointObserver sim rec role n fill observe b) εbase εupd εctxt h

/-- Sample the preceding updated pair directly, simulate its ciphertext and past, and then
sample an honest target and future chain. -/
def interiorSimulatedExp (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let par ← rkem.rsetup
  let own ← role.keygenUpdated rkem par
  let peer ← simulatedKey sim role.peer par
  let history ← simulatedPrefix sim role.peer par n peer
  let (ct, ek, key, _) ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
  let target ← chainRoundRleak leak role.peer par own
  let rest ← chainRleak leak role par target.updated q
  let lookahead ← (role.advance q).keygenRleak leak par
  let randomKey ← $ᵗ K
  observe (interiorViewTape fill par history.1 history.2 ct ek key
    ⟨target.fresh.1, target.updated, own.1, target.ciphertext,
      if b then randomKey else target.senderKey, rest, lookahead⟩)

/-- The simulated joint branch samples the preceding updated pair directly, preserving its
correlation with the target and the full future chain. -/
theorem interiorJointObserver_simulated (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    jointSuffixExp sim role (q + 1) (interiorJointObserver sim rec role n fill observe b) true =ᵈ
      interiorSimulatedExp sim role n q fill observe b := by
  rw [jointSuffixExp_simulated]
  simp only [interiorSimulatedExp]
  refine EvalDistEq.bind_right _ fun par => ?_
  refine (EvalDistEq.bind_bind_swap (simulatedKey sim role.peer par)
    (role.keygenUpdated rkem par) _).trans ?_
  refine EvalDistEq.bind_right _ fun own => ?_
  refine EvalDistEq.bind_congr_of_support _ fun peer hp => ?_
  simp only [chainRleak, bind_assoc, pure_bind, Role.peer_peer, Role.advance,
    interiorJointObserver, simulatedKey_reconstruct sim rec role.peer par peer hp]
  have hs := EvalDistEq.bind_bind_swap
    (do
      let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      let target ← chainRoundRleak leak role.peer par own
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← (role.advance q).keygenRleak leak par
      pure (ctxt, target, rest, lookahead))
    (simulatedPrefix sim role.peer par n peer)
    (fun data history => do
      let randomKey ← $ᵗ K
      observe (interiorViewTape fill par history.1 history.2 data.1.1 data.1.2.1 data.1.2.2.1
        ⟨data.2.1.fresh.1, data.2.1.updated, own.1, data.2.1.ciphertext,
          if b then randomKey else data.2.1.senderKey, data.2.2.1, data.2.2.2⟩))
  simpa only [bind_assoc, pure_bind] using hs

/-- Generate the simulated preceding ciphertext and earlier prefix from the target's
forward-security view. Only the encapsulation key of the preceding updated pair is needed. -/
def interiorForwardObserver (role : Role) (n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (par : Par) (view : ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let peer ← simulatedKey sim role.peer par
  let history ← simulatedPrefix sim role.peer par n peer
  let (ct, ek, key, _) ← sim.ctxt role par view.peerEK peer.updated.1 peer.updated.2
  observe (interiorViewTape fill par history.1 history.2 ct ek key view)

/-- After joint ciphertext simulation, the target is a forward-security challenge. The
simulated prefix and preceding ciphertext use only fields available to that reduction. -/
theorem interiorSimulatedExp_eq_forwardSuffix (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    interiorSimulatedExp sim role n q fill observe b =ᵈ
      forwardSuffixExp leak role.peer q (interiorForwardObserver sim role n fill observe) b := by
  let sample := do
    let par ← rkem.rsetup
    let own ← role.keygenUpdated rkem par
    let peer ← simulatedKey sim role.peer par
    let history ← simulatedPrefix sim role.peer par n peer
    let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
    let target ← chainRoundRleak leak role.peer par own
    let rest ← chainRleak leak role par target.updated q
    let lookahead ← (role.advance q).keygenRleak leak par
    pure (par, own, history, ctxt, target, rest, lookahead)
  have hs := EvalDistEq.bind_bind_swap sample ($ᵗ K : ProbComp K)
    (fun data randomKey =>
      let (par, own, history, ctxt, target, rest, lookahead) := data
      observe (interiorViewTape fill par history.1 history.2 ctxt.1 ctxt.2.1 ctxt.2.2.1
        ⟨target.fresh.1, target.updated, own.1, target.ciphertext,
          if b then randomKey else target.senderKey, rest, lookahead⟩))
  simp only [sample, bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [forwardSuffixExp, chainInitial, Role.peer_peer, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun randomKey => ?_
  refine EvalDistEq.bind_right _ fun par => ?_
  refine EvalDistEq.bind_right _ fun own => ?_
  rw [← chainRoundRleak_forget leak role.peer par own, bind_map_left]
  have hc := EvalDistEq.bind_bind_swap
    (do
      let peer ← simulatedKey sim role.peer par
      let history ← simulatedPrefix sim role.peer par n peer
      let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      pure (history, ctxt))
    (do
      let target ← chainRoundRleak leak role.peer par own
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← (role.advance q).keygenRleak leak par
      pure (target, rest, lookahead))
    (fun past future => observe (interiorViewTape fill par past.1.1 past.1.2
      past.2.1 past.2.2.1 past.2.2.2.1
      ⟨future.1.fresh.1, future.1.updated, own.1, future.1.ciphertext,
        if b then randomKey else future.1.senderKey, future.2.1, future.2.2⟩))
  simpa only [bind_assoc, pure_bind, interiorForwardObserver] using hc

/-- The two simulated interior branches differ by at most twice the guessing advantage of
the explicit forward-security reduction. -/
theorem interiorSimulatedExp_dist_le (role : Role) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (ε : ℝ)
    (h : rkem.FSINDCPASecure
      (forwardSuffixReduction leak role.peer q (interiorForwardObserver sim role n fill observe))
      (forwardSuffixReduction leak role.peer q (interiorForwardObserver sim role n fill observe))
      ε) :
    (interiorSimulatedExp sim role n q fill observe true).boolDistAdvantage
      (interiorSimulatedExp sim role n q fill observe false) ≤ 2 * ε := by
  have he (b : Bool) :=
    (interiorSimulatedExp_eq_forwardSuffix sim role n q fill observe b).prEvent_eq (· = true)
  simpa only [ProbComp.boolDistAdvantage, he] using
    forwardSuffixExp_dist_le leak role.peer q (interiorForwardObserver sim role n fill observe) ε h

end Security

/-! ## The forward-security reduction -/

namespace Security

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The forward-security reduction for an adaptive challenge at epoch `n + 2`, after prefix
and joint ciphertext simulation. `q` is the number of rounds following the target. -/
def interiorSecurityReduction (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) : FSINDCPAAdversary Par EK DK CT K :=
  forwardSuffixReduction leak (Role.A.advance n).peer q
    (interiorForwardObserver sim (Role.A.advance n) n fill
      (recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update mode (n + 2) false) (n + 2) adv))

/-- The gap for one interior adaptive challenge is bounded by prefix simulation in both
branches, joint ciphertext simulation in both branches, and one forward-security reduction. -/
theorem selectedMaskedExp_interior_dist_le (rec : leak.KeygenReconstruction)
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (εbase εupd εctxt εFS : ℝ)
    (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : rkem.FSINDCPASecure
      (interiorSecurityReduction sim hDet ecEk ecCt mode n q fill adv)
      (interiorSecurityReduction sim hDet ecEk ecCt mode n q fill adv) εFS) :
    ProbComp.boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) true)
      (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) false) ≤
        2 * εFS + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt := by
  let observe := recordedStoppedTapeRun leak hDet ecEk ecCt
    (Function.update mode (n + 2) false) (n + 2) adv
  let role := Role.A.advance n
  let T b := selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) b
  let P b := interiorPrefixExp sim role n q fill observe b
  let S b := interiorSimulatedExp sim role n q fill observe b
  have hp (b : Bool) : (P b).boolDistAdvantage (T b) ≤
      2 * εbase + 2 * (n : ℝ) * εupd :=
    selectedMaskedExp_interior_prefix_dist_le sim rec hDet ecEk ecCt mode n q fill adv b
      εbase εupd εctxt hSim
  have hs (b : Bool) : (S b).boolDistAdvantage (P b) ≤ 2 * εctxt := by
    have he :=
      (interiorJointObserver_simulated sim rec role n q fill observe b).prEvent_eq (· = true)
    simpa only [S, P, ProbComp.boolDistAdvantage, he] using
      interiorJointObserver_dist_le sim rec role n q fill observe b εbase εupd εctxt hSim
  have hst (b : Bool) : (S b).boolDistAdvantage (T b) ≤
      2 * εctxt + (2 * εbase + 2 * (n : ℝ) * εupd) :=
    (ProbComp.boolDistAdvantage_triangle (S b) (P b) (T b)).trans (add_le_add (hs b) (hp b))
  have hsf : (S true).boolDistAdvantage (S false) ≤ 2 * εFS :=
    interiorSimulatedExp_dist_le sim role n q fill observe εFS hFS
  have hleft : (T true).boolDistAdvantage (S true) =
      (S true).boolDistAdvantage (T true) := abs_sub_comm _ _
  have htri := ProbComp.boolDistAdvantage_triangle (T true) (S true) (T false)
  have htail := ProbComp.boolDistAdvantage_triangle (S true) (S false) (T false)
  rw [hleft] at htri
  change (T true).boolDistAdvantage (T false) ≤ _
  linarith [hst true, hst false]

end Security

end oppRkemCKA
