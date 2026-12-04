/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.InteriorSimulation
public import SecureMessaging.RKEM.Security.JointSuffix

/-!
# Joint ciphertext simulation before an interior challenge

The joint ciphertext view determines a simulated earlier boundary through its generation coins
and auxiliary state. Its retained updated secret generates the target and the complete future
chain. Observing this continuation after reconstructing the earlier prefix has the distribution
of the interior-prefix experiment in the real branch.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
variable (rec : leak.KeygenReconstruction)

private theorem simulatedKey_reconstruct (role : ChainRole) (par : Par)
    (key : SimulatedKey EK DK leak.KeygenRand sim.Aux)
    (h : key ∈ support (simulatedKey sim role par)) :
    (⟨rec.forRole role par key.coins, key.coins, key.updated, key.aux⟩ :
      SimulatedKey EK DK leak.KeygenRand sim.Aux) = key := by
  simp only [simulatedKey, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨fresh, hf, out, _, rfl⟩ := h
  simp only [rec.forRole_eq role par fresh hf]

variable [SampleableType K]

/-- Reconstruct the earlier prefix from the joint view and observe its masked interior target.
An empty suffix is refused; the joint experiment samples at least the target round. -/
def interiorJointObserver (role : ChainRole) (n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) (par : Par) (view : CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand)
    (rounds : List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
    (lookahead : (EK × DK) × leak.KeygenRand) : ProbComp Bool := do
  let (aux, coins, peer, ct, (ek, ownEK), (key, _)) := view.1
  let history ← simulatedPrefix sim role.other par n
    ⟨rec.forRole role.other par coins, coins, peer, aux⟩
  let randomKey ← $ᵗ K
  match rounds with
  | [] => pure false
  | target :: rest =>
    observe (interiorViewTape fill par history.1 history.2 ct ek key
      ⟨target.fresh.1, target.updated, ownEK, target.ciphertext,
        if b then randomKey else target.senderKey, rest, lookahead⟩)

/-- The real joint-ciphertext branch has the distribution of the interior prefix hybrid,
including every future secret and coin and the fresh lookahead pair. -/
theorem interiorJointObserver_real (role : ChainRole) (n q : ℕ)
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
  simp only [chainRleak, bind_assoc, pure_bind, ChainRole.other_other, ChainRole.advance,
    interiorJointObserver, simulatedKey_reconstruct sim rec role.other par peer hp]
  have hs := EvalDistEq.bind_bind_swap
    (do
      let prev ← chainRoundRleak leak role par peer.updated
      let target ← chainRoundRleak leak role.other par prev.updated
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← chainFreshRleak leak (role.advance q) par
      pure (prev, target, rest, lookahead))
    (simulatedPrefix sim role.other par n peer)
    (fun data history => do
      let randomKey ← $ᵗ K
      observe (interiorViewTape fill par history.1 history.2 data.1.ciphertext data.1.fresh.1
        data.1.senderKey ⟨data.2.1.fresh.1, data.2.1.updated, data.1.updated.1,
          data.2.1.ciphertext, if b then randomKey else data.2.1.senderKey,
          data.2.2.1, data.2.2.2⟩))
  simpa only [bind_assoc, pure_bind] using hs

/-- Replacing the preceding ciphertext costs at most twice the joint ciphertext-simulation
bound, in each fixed target-key branch. -/
theorem interiorJointObserver_dist_le (role : ChainRole) (n q : ℕ)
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
def interiorSimulatedExp (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let par ← rkem.rsetup
  let own ← chainUpdated rkem role par
  let peer ← simulatedKey sim role.other par
  let history ← simulatedPrefix sim role.other par n peer
  let (ct, ek, key, _) ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
  let target ← chainRoundRleak leak role.other par own
  let rest ← chainRleak leak role par target.updated q
  let lookahead ← chainFreshRleak leak (role.advance q) par
  let randomKey ← $ᵗ K
  observe (interiorViewTape fill par history.1 history.2 ct ek key
    ⟨target.fresh.1, target.updated, own.1, target.ciphertext,
      if b then randomKey else target.senderKey, rest, lookahead⟩)

/-- The simulated joint branch samples the preceding updated pair directly, preserving its
correlation with the target and the full future chain. -/
theorem interiorJointObserver_simulated (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    jointSuffixExp sim role (q + 1) (interiorJointObserver sim rec role n fill observe b) true =ᵈ
      interiorSimulatedExp sim role n q fill observe b := by
  rw [jointSuffixExp_simulated]
  simp only [interiorSimulatedExp]
  refine EvalDistEq.bind_right _ fun par => ?_
  refine (EvalDistEq.bind_bind_swap (simulatedKey sim role.other par)
    (chainUpdated rkem role par) _).trans ?_
  refine EvalDistEq.bind_right _ fun own => ?_
  refine EvalDistEq.bind_congr_of_support _ fun peer hp => ?_
  simp only [chainRleak, bind_assoc, pure_bind, ChainRole.other_other, ChainRole.advance,
    interiorJointObserver, simulatedKey_reconstruct sim rec role.other par peer hp]
  have hs := EvalDistEq.bind_bind_swap
    (do
      let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      let target ← chainRoundRleak leak role.other par own
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← chainFreshRleak leak (role.advance q) par
      pure (ctxt, target, rest, lookahead))
    (simulatedPrefix sim role.other par n peer)
    (fun data history => do
      let randomKey ← $ᵗ K
      observe (interiorViewTape fill par history.1 history.2 data.1.1 data.1.2.1 data.1.2.2.1
        ⟨data.2.1.fresh.1, data.2.1.updated, own.1, data.2.1.ciphertext,
          if b then randomKey else data.2.1.senderKey, data.2.2.1, data.2.2.2⟩))
  simpa only [bind_assoc, pure_bind] using hs

/-- Generate the simulated preceding ciphertext and earlier prefix from the target's
forward-security view. Only the receiving public key is needed from the preceding pair. -/
def interiorForwardObserver (role : ChainRole) (n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (par : Par) (view : ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let peer ← simulatedKey sim role.other par
  let history ← simulatedPrefix sim role.other par n peer
  let (ct, ek, key, _) ← sim.ctxt role par view.peerEK peer.updated.1 peer.updated.2
  observe (interiorViewTape fill par history.1 history.2 ct ek key view)

/-- After joint ciphertext simulation, the target is a forward-security challenge. The
simulated prefix and preceding ciphertext use only fields available to that reduction. -/
theorem interiorSimulatedExp_eq_forwardSuffix (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    interiorSimulatedExp sim role n q fill observe b =ᵈ
      forwardSuffixExp leak role.other q (interiorForwardObserver sim role n fill observe) b := by
  let sample := do
    let par ← rkem.rsetup
    let own ← chainUpdated rkem role par
    let peer ← simulatedKey sim role.other par
    let history ← simulatedPrefix sim role.other par n peer
    let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
    let target ← chainRoundRleak leak role.other par own
    let rest ← chainRleak leak role par target.updated q
    let lookahead ← chainFreshRleak leak (role.advance q) par
    pure (par, own, history, ctxt, target, rest, lookahead)
  have hs := EvalDistEq.bind_bind_swap sample ($ᵗ K : ProbComp K)
    (fun data randomKey =>
      let (par, own, history, ctxt, target, rest, lookahead) := data
      observe (interiorViewTape fill par history.1 history.2 ctxt.1 ctxt.2.1 ctxt.2.2.1
        ⟨target.fresh.1, target.updated, own.1, target.ciphertext,
          if b then randomKey else target.senderKey, rest, lookahead⟩))
  simp only [sample, bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [forwardSuffixExp, chainInitial, ChainRole.other_other, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun randomKey => ?_
  refine EvalDistEq.bind_right _ fun par => ?_
  refine EvalDistEq.bind_right _ fun own => ?_
  rw [← chainRoundRleak_forget leak role.other par own, bind_map_left]
  have hc := EvalDistEq.bind_bind_swap
    (do
      let peer ← simulatedKey sim role.other par
      let history ← simulatedPrefix sim role.other par n peer
      let ctxt ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      pure (history, ctxt))
    (do
      let target ← chainRoundRleak leak role.other par own
      let rest ← chainRleak leak role par target.updated q
      let lookahead ← chainFreshRleak leak (role.advance q) par
      pure (target, rest, lookahead))
    (fun past future => observe (interiorViewTape fill par past.1.1 past.1.2
      past.2.1 past.2.2.1 past.2.2.2.1
      ⟨future.1.fresh.1, future.1.updated, own.1, future.1.ciphertext,
        if b then randomKey else future.1.senderKey, future.2.1, future.2.2⟩))
  simpa only [bind_assoc, pure_bind, interiorForwardObserver] using hc

/-- The two simulated interior branches differ by at most twice the guessing advantage of
the explicit forward-security reduction. -/
theorem interiorSimulatedExp_dist_le (role : ChainRole) (n q : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (ε : ℝ)
    (h : rkem.FSINDCPASecure
      (forwardSuffixReduction leak role.other q (interiorForwardObserver sim role n fill observe))
      (forwardSuffixReduction leak role.other q (interiorForwardObserver sim role n fill observe))
      ε) :
    (interiorSimulatedExp sim role n q fill observe true).boolDistAdvantage
      (interiorSimulatedExp sim role n q fill observe false) ≤ 2 * ε := by
  have he (b : Bool) :=
    (interiorSimulatedExp_eq_forwardSuffix sim role n q fill observe b).prEvent_eq (· = true)
  simpa only [ProbComp.boolDistAdvantage, he] using
    forwardSuffixExp_dist_le leak role.other q (interiorForwardObserver sim role n fill observe) ε h

end oppRkemCKA.rleakSampler
