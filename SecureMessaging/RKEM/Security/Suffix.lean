/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Prefix
public import ToVCVio.OracleComp.Constructions.EpochChoice

/-!
# RKEM challenges followed by honest rounds

Both experiments give the distinguisher the challenge view followed by `q` honest rounds
with their coins and the next sender's fresh pair with its coins.

* `forwardSuffixExp` gives the sender's shared key or an independent uniform key. For either
  choice it has the distribution of the FS-IND-CPA experiment of `forwardSuffixReduction`
  with that challenge key (`forwardSuffixExp_evalDistEq`).
* `jointSuffixExp` gives a real or simulated ciphertext together with the sender's updated
  decapsulation key. The acceptance gap is at most twice the joint ciphertext simulation
  bound (`jointSuffixExp_dist_le`).

`mixedAdversary n adv` draws `j` uniformly from `1, …, n` and runs `adv j`. The differences
between the uniform-key and real-key acceptance probabilities of `adv 1, …, adv n` sum to `n`
times that of the mixture. In absolute value this is `2n` times the guessing advantage of
the mixture (`abs_sum_fsFixedBit_gap`).
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}

/-! ## Forward security -/

/-- The adversary's guess in the FS-IND-CPA experiment. The challenge key is uniform
for `b = true` and the sender's encapsulated key for `b = false`. -/
def fsFixedBit (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : Role) (adv : FSINDCPAAdversary Par EK DK CT K) (b : Bool) : ProbComp Bool := do
  let randomKey ← $ᵗ K
  let par ← rkem.rsetup
  let fresh ← role.keygen rkem par
  let peer ← role.peer.keygenUpdated rkem par
  let (ct, key, dk) ← role.encaps rkem par peer.1 fresh.2
  let (_, ek) ← role.peer.decapsM rkem par peer.2 ct fresh.1
  adv par fresh.1 ek peer.1 ct dk (if b then randomKey else key)

/-- The FS-IND-CPA guessing advantage `|Pr[win] - 1/2|` against the party `role`. -/
noncomputable def Role.fsIndCpaAdvantage (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (adv : FSINDCPAAdversary Par EK DK CT K) : ℝ :=
  match role with
  | .A => rkem.fsIndCpaAdvantageA adv
  | .B => rkem.fsIndCpaAdvantageB adv

/-- The fixed-bit FS-IND-CPA gap is twice the corresponding guessing advantage. -/
theorem fsFixedBit_dist_eq (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : Role) (adv : FSINDCPAAdversary Par EK DK CT K) :
    (fsFixedBit rkem role adv true).boolDistAdvantage (fsFixedBit rkem role adv false) =
      2 * role.fsIndCpaAdvantage rkem adv := by
  have h := simulationFixedBit_dist_eq (pure ())
    (fun _ b => fsFixedBit rkem role adv b) (fun _ bit => pure bit)
  simp only [simulationFixedBit, simulationGuess, pure_bind, bind_pure] at h
  cases role <;>
    simpa only [fsFixedBit, Role.keygen, Role.keygenUpdated, Role.peer,
      Role.encaps, Role.decapsM, securityExpA, securityExpB, viewA, viewB,
      Role.fsIndCpaAdvantage, fsIndCpaAdvantageA, fsIndCpaAdvantageB, bind_assoc, pure_bind]
      using h

/-! ## Drawing the adversary at random -/

/-- The adversary that draws `j` uniformly from `1, …, n` and runs `adv j`. -/
def mixedAdversary (n : ℕ) (adv : ℕ → FSINDCPAAdversary Par EK DK CT K) :
    FSINDCPAAdversary Par EK DK CT K :=
  fun par ek ek' peer ct dk k => do
    let j ← ToVCVio.epochChoice n
    adv j par ek ek' peer ct dk k

/-- For either challenge bit, the acceptance probability of `mixedAdversary n adv` is the
average of the acceptance probabilities of `adv 1, …, adv n`. -/
theorem fsFixedBit_mixedAdversary (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : Role) (n : ℕ) (hn : n ≠ 0) (adv : ℕ → FSINDCPAAdversary Par EK DK CT K) (b : Bool) :
    (Pr{let x ← fsFixedBit rkem role (mixedAdversary n adv) b}[x = true]).toReal =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (Pr{let x ← fsFixedBit rkem role (adv (j.val + 1)) b}[x = true]).toReal := by
  have h : fsFixedBit rkem role (mixedAdversary n adv) b =ᵈ
      ToVCVio.epochChoice n >>= fun j => fsFixedBit rkem role (adv j) b := by
    simp only [fsFixedBit, mixedAdversary]
    refine (EvalDistEq.bind_right _ fun randomKey => ?_).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    refine (EvalDistEq.bind_right _ fun par => ?_).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    refine (EvalDistEq.bind_right _ fun fresh => ?_).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    refine (EvalDistEq.bind_right _ fun peer => ?_).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    refine (EvalDistEq.bind_right _ fun enc => ?_).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [h.prEvent_eq, ToVCVio.toReal_prEvent_epochChoice_bind n hn]

/-- The signed gaps of `adv 1, …, adv n` sum to `n` times the signed gap of their mixture.
In absolute value, the sum is `2 · n` times the guessing advantage of the mixture. -/
theorem abs_sum_fsFixedBit_gap (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : Role) (n : ℕ) (adv : ℕ → FSINDCPAAdversary Par EK DK CT K) :
    |∑ j ∈ Finset.range n,
      ((Pr{let x ← fsFixedBit rkem role (adv (j + 1)) true}[x = true]).toReal -
        (Pr{let x ← fsFixedBit rkem role (adv (j + 1)) false}[x = true]).toReal)| =
      2 * (n : ℝ) * role.fsIndCpaAdvantage rkem (mixedAdversary n adv) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn : n ≠ 0 := hpos.ne'
  have hgap := fsFixedBit_dist_eq rkem role (mixedAdversary n adv)
  rw [ProbComp.boolDistAdvantage, fsFixedBit_mixedAdversary rkem role n hn adv true,
    fsFixedBit_mixedAdversary rkem role n hn adv false, ← mul_sub, ← Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (Pr{let x ← fsFixedBit rkem role (adv (j + 1)) true}[x = true]).toReal -
        (Pr{let x ← fsFixedBit rkem role (adv (j + 1)) false}[x = true]).toReal) n,
    abs_mul, abs_inv, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] at hgap
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp at hgap
  linarith

/-- The challenged round's forward-security view and the fully exposed subsequent rounds. -/
structure ForwardSuffixView (EK DK CT K RKey REnc : Type) where
  /-- Sender's fresh encapsulation key in the challenged round. -/
  freshEK : EK
  /-- Sender's updated pair, used by the following round. -/
  updated : EK × DK
  /-- Receiver's encapsulation key in the challenged round. -/
  peerEK : EK
  /-- Ciphertext of the challenged round. -/
  ciphertext : CT
  /-- Real sender key or independent uniform challenge key. -/
  challenge : K
  /-- Complete subsequent rounds, including their decapsulation keys and coins. -/
  rounds : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Fresh pair and coins for the next uncompleted round. -/
  lookahead : (EK × DK) × RKey

section Forward

variable [SampleableType K] (leak : rkem.RandLeak) (role : Role) (q : ℕ)
  (adv : Par → ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)

/-- Reduce a continuation observing the full future chain to one FS-IND-CPA challenge. -/
def forwardSuffixReduction : FSINDCPAAdversary Par EK DK CT K :=
  fun par ek ek' peer ct dk' challenge => do
    let rounds ← chainRleak leak role.peer par (ek', dk') q
    let lookahead ← (role.peer.advance q).keygenRleak leak par
    adv par ⟨ek, (ek', dk'), peer, ct, challenge, rounds, lookahead⟩

/-- Run one challenge round, expose the next `q` rounds and sample the following fresh pair. -/
def forwardSuffixExp (b : Bool) : ProbComp Bool := do
  let randomKey ← $ᵗ K
  let (par, peer) ← chainInitial rkem role
  let round ← chainRound rkem role par peer
  let rounds ← chainRleak leak role.peer par round.updated q
  let lookahead ← (role.peer.advance q).keygenRleak leak par
  adv par ⟨round.fresh.1, round.updated, peer.1, round.ciphertext,
    if b then randomKey else round.senderKey, rounds, lookahead⟩

/-- The explicit chain experiment has the distribution of the one-shot reduction. -/
theorem forwardSuffixExp_evalDistEq (b : Bool) :
    forwardSuffixExp leak role q adv b =ᵈ
      fsFixedBit rkem role (forwardSuffixReduction leak role q adv) b := by
  simp only [forwardSuffixExp, chainInitial, chainRound, roundWithFresh, fsFixedBit,
    forwardSuffixReduction, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun randomKey => EvalDistEq.bind_right _ fun par => ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

end Forward

/-! ## Joint ciphertext simulation -/

variable {leak : rkem.RandLeak}

/-- Recover the sender's updated pair from the strengthened ciphertext-simulation view. -/
def jointUpdatedPair {Aux RKey : Type} (view : CtxtSimJointView EK DK CT K Aux RKey) :
    EK × DK :=
  let ((_, _, _, _, (_, ek), _), dk) := view
  (ek, dk)

/-- The ciphertext simulator for the indicated sender. -/
def RatchetSimulator.ctxt
    (sim : rkem.RatchetSimulator leak) :
    Role → Par → EK → EK → DK → ProbComp (CT × EK × K × K)
  | .A => sim.rsimCtxtA
  | .B => sim.rsimCtxtB

variable (sim : rkem.RatchetSimulator leak) (role : Role) (q : ℕ)
  (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
    List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
    (EK × DK) × leak.KeygenRand → ProbComp Bool)

/-- An adversary for the joint ciphertext experiment that samples the next `q` rounds
before invoking `adv`. -/
def jointSuffixContinuation : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand :=
  fun par view => do
    let rounds ← chainRleak leak role.peer par (jointUpdatedPair view) q
    let lookahead ← (role.peer.advance q).keygenRleak leak par
    adv par view rounds lookahead

/-- The joint simulation experiment followed by `q` complete rounds and one lookahead pair. -/
def jointSuffixExp (b : Bool) : ProbComp Bool :=
  simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role)
    (jointSuffixContinuation sim role q adv) b

/-- The real branch samples the remaining rounds from the honest round's updated pair. -/
theorem jointSuffixExp_real :
    jointSuffixExp sim role q adv false = (do
      let par ← rkem.rsetup
      let peer ← simulatedKey sim role.peer par
      let round ← chainRound rkem role par peer.updated
      let rounds ← chainRleak leak role.peer par round.updated q
      let lookahead ← (role.peer.advance q).keygenRleak leak par
      adv par ((peer.aux, peer.coins, peer.updated, round.ciphertext,
        (round.fresh.1, round.updated.1), (round.senderKey, round.receiverKey)),
        round.updated.2) rounds lookahead) := by
  cases role <;>
    simp [jointSuffixExp, simulationFixedBit, jointSimDist, ctxtSimJointDistA,
      ctxtSimJointDistB, jointSuffixContinuation, simulatedKey, RatchetSimulator.key1,
      Role.keygenRleak, Role.peer, chainRound, roundWithFresh, Role.keygen,
      Role.encaps, Role.decapsM, jointUpdatedPair]

/-- The simulated branch uses a directly generated updated pair for both ciphertext
simulation and the next round. -/
theorem jointSuffixExp_simulated :
    jointSuffixExp sim role q adv true = (do
      let par ← rkem.rsetup
      let peer ← simulatedKey sim role.peer par
      let own ← role.keygenUpdated rkem par
      let (ct, ek, key, key') ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      let rounds ← chainRleak leak role.peer par own q
      let lookahead ← (role.peer.advance q).keygenRleak leak par
      adv par ((peer.aux, peer.coins, peer.updated, ct, (ek, own.1), (key, key')),
        own.2) rounds lookahead) := by
  cases role <;>
    simp [jointSuffixExp, simulationFixedBit, jointSimDist, ctxtSimJointDistA,
      ctxtSimJointDistB, jointSuffixContinuation, simulatedKey, RatchetSimulator.key1,
      RatchetSimulator.ctxt, Role.keygenRleak, Role.peer, Role.keygenUpdated, jointUpdatedPair]

/-- Under `SimulationBounds`, the acceptance probabilities for the real and simulated
ciphertext views followed by `q` rounds differ by at most `2 · εctxt`. -/
theorem jointSuffixExp_dist_le (εbase εupd εctxt : ℝ)
    (h : rkem.SimulationBounds sim εbase εupd εctxt) :
    (jointSuffixExp sim role q adv true).boolDistAdvantage
      (jointSuffixExp sim role q adv false) ≤ 2 * εctxt :=
  h.ciphertext_context role (jointSuffixContinuation sim role q adv)

end RKEMScheme
