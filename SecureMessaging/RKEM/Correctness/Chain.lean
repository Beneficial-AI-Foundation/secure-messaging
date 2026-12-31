/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Role
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Correctness of an alternating RKEM chain

## Definitions

* A *chain* consists of `q ∈ ℕ` RKEM rounds starting with sender `P ∈ {A, B}`. All rounds
  share the public parameter `par`. The first receiver samples its pair in updated mode.
  Each sender becomes the next receiver with its updated pair.
* The Boolean test `ChainRound.bad` detects unequal sender and receiver keys in one round.
* The randomized experiment `chainExp(P, q)` samples a chain and returns `true` iff the test
  detects a disagreement in at least one round.
* The agreement error `δcorr` bounds the probability of disagreement in one round starting
  from a directly generated receiver pair.
* The distribution error `δdist` bounds the statistical distance between directly generated
  and updated key pairs, each taken jointly with `par`.

## Results

Assume the RKEM satisfies both bounds for each party (the correctness predicate `deltaCorrect`).

* For either first sender `P` and every round count `q ∈ ℕ`,
  `Pr[chainExp(P, q) = true] ≤ q · δcorr + max(q - 1, 0) · δdist`
  (`chainExp_error_le`).
* If `δcorr = δdist = 0`, every round starting from a directly generated receiver pair yields
  equal keys and a pair the sender could generate in updated mode with the same public
  parameter `par` (`chainRound_correct_of_perfect`).
-/

@[expose] public section

open OracleComp ENNReal

namespace RKEMScheme

variable {Par EK DK CT K : Type}

/-- Record of one RKEM round, including both parties' shared keys and the sender's key pairs. -/
structure ChainRound (EK DK CT K : Type) where
  /-- The sender's fresh key pair. -/
  fresh : EK × DK
  /-- Ciphertext produced by encapsulation. -/
  ciphertext : CT
  /-- Key produced by encapsulation. -/
  senderKey : K
  /-- Key produced by decapsulation. -/
  receiverKey : K
  /-- Sender's updated pair, used by the next round. -/
  updated : EK × DK

/-- Round sampler given the receiver's key pair `peer` and the sender's fresh key pair `fresh`. -/
def roundWithFresh (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) (par : Par) (peer fresh : EK × DK) : ProbComp (ChainRound EK DK CT K) := do
  let (ct, key, dk) ← role.encaps rkem par peer.1 fresh.2
  let (key', ek) ← role.peer.decapsM rkem par peer.2 ct fresh.1
  return ⟨fresh, ct, key, key', (ek, dk)⟩

/-- Round sampler that generates a fresh pair for the sender `role` given the receiver's
key pair `peer`. -/
def chainRound (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) (par : Par) (peer : EK × DK) : ProbComp (ChainRound EK DK CT K) := do
  let fresh ← role.keygen rkem par
  roundWithFresh rkem role par peer fresh

/-- Initialization algorithm that samples the public parameter and generates the first
receiver's key pair in updated mode. -/
def chainInitial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) : ProbComp (Par × (EK × DK)) := do
  let par ← rkem.rsetup
  let peer ← role.peer.keygenUpdated rkem par
  return (par, peer)

/-- Sampler for a chain of RKEM rounds given the first sender `role`, the public parameter
`par` and the first receiver's key pair `peer`. -/
def chain (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) (par : Par) (peer : EK × DK) : ℕ → ProbComp (List (ChainRound EK DK CT K))
  | 0 => pure []
  | q + 1 => do
      let round ← chainRound rkem role par peer
      let rest ← chain rkem role.peer par round.updated q
      return round :: rest

/-- Boolean test for disagreement between the sender's and receiver's keys in one round. -/
def ChainRound.bad [DecidableEq K] (round : ChainRound EK DK CT K) : Bool :=
  decide (round.senderKey ≠ round.receiverKey)

/-- Randomized experiment with first sender `role` and round count `q`. It returns `true`
iff the sender and receiver derive different keys in at least one round. -/
def chainExp (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K]
    (role : Role) (q : ℕ) : ProbComp Bool := do
  let (par, peer) ← chainInitial rkem role
  let rounds ← chain rkem role par peer q
  return rounds.any ChainRound.bad

/-! ## The first round -/

/-- Sampler for the public parameter and first round using a directly generated receiver pair. -/
def chainHead (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) : ProbComp (Par × ChainRound EK DK CT K) := do
  let (par, peer) ← chainInitial rkem role
  let round ← chainRound rkem role par peer
  return (par, round)

/-- The first-round disagreement probability is bounded by RKEM correctness. -/
theorem chainHead_bad_le (rkem : RKEMScheme ProbComp Par EK DK CT K)
    [DecidableEq K] (role : Role) (δcorr : ℝ≥0∞)
    (h : rkem.deltaCorrectUpdatedKeys ProbCompRuntime.probComp δcorr) :
    Pr{let x ← (fun out => out.2.bad) <$> chainHead rkem role}[x = true] ≤ δcorr := by
  let agree := match role with | .A => rkem.keysAgreeA | .B => rkem.keysAgreeB
  -- The fresh and updated pairs are independent given the public parameter.
  have hd : (fun out => out.2.bad) <$> chainHead rkem role =ᵈ Bool.not <$> agree := by
    cases role <;>
      simp only [agree, chainHead, chainInitial, chainRound, roundWithFresh, Role.keygen,
        Role.keygenUpdated, Role.encaps, Role.decapsM, Role.peer, keysAgreeA, keysAgreeB,
        map_bind, map_pure, bind_assoc, pure_bind, ChainRound.bad, ne_eq, decide_not] <;>
      refine EvalDistEq.bind_right _ fun par => ?_ <;>
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hd.prEvent_eq, prEvent_map]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true,
    OracleComp.prEvent_not_eq_one_sub, prEvent_eq_evalDist_singleton]
  cases role with
  | A => exact h.1
  | B => exact h.2

/-- For first sender `P`, the public parameter and `P`'s updated key pair have the joint
distribution `UpdPair_P`. -/
private theorem chainHead_updated_evalDistEq (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) :
    (fun out => (out.1, out.2.updated)) <$> chainHead rkem role =ᵈ
      match role with | .A => rkem.updPairA | .B => rkem.updPairB := by
  cases role <;>
    simp only [chainHead, chainInitial, chainRound, roundWithFresh, Role.keygen,
      Role.keygenUpdated, Role.encaps, Role.decapsM, Role.peer, updPairA, updPairB,
      map_bind, map_pure, bind_assoc, pure_bind] <;>
    refine EvalDistEq.bind_right _ fun par => ?_ <;>
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- Replacing the first round's updated pair by a directly generated pair changes the
joint distribution of parameter and pair by at most `δdist`. -/
theorem chainHead_updated_measureETVDist_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (role : Role) (δdist : ℝ≥0∞)
    (h : rkem.deltaCloseUpdateKeyDist ProbCompRuntime.probComp δdist) :
    letI : MeasurableSpace (Par × (EK × DK)) := ⊤
    measureETVDist ((fun out => (out.1, out.2.updated)) <$> chainHead rkem role)
      (chainInitial rkem role.peer) ≤ δdist := by
  let : MeasurableSpace (Par × (EK × DK)) := ⊤
  rw [measureETVDist, (chainHead_updated_evalDistEq rkem role).evalDist_eq]
  cases role with
  | A => exact h.1
  | B => exact h.2

/-! ## Disagreement in a chain -/

/-- The first round contributes at most `δcorr`. Starting the remaining rounds from a
directly generated pair changes their disagreement probability by at most `δdist`. -/
private theorem chainExp_succ_le (rkem : RKEMScheme ProbComp Par EK DK CT K)
    [DecidableEq K] (role : Role) (q : ℕ) (δcorr δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let x ← chainExp rkem role (q + 1)}[x = true] ≤
      δcorr + δdist + Pr{let x ← chainExp rkem role.peer q}[x = true] := by
  let nextPair := (fun out => (out.1, out.2.updated)) <$> chainHead rkem role
  let tail : Par × (EK × DK) → ProbComp Bool :=
    fun seed => do
      let rounds ← chain rkem role.peer seed.1 seed.2 q
      return rounds.any ChainRound.bad
  have hsplit : Pr{let x ← chainExp rkem role (q + 1)}[x = true] ≤
      Pr{let x ← (fun out => out.2.bad) <$> chainHead rkem role}[x = true] +
      Pr{let x ← nextPair >>= tail}[x = true] := by
    have hform : chainExp rkem role (q + 1) = (do
        let out ← chainHead rkem role
        let bad ← tail (out.1, out.2.updated)
        pure (out.2.bad || bad)) := by
      simp [chainExp, chain, chainHead, tail, bind_assoc]
    rw [hform]
    have hunion := prEvent_bind_le_add_of_forall_le (m := ProbComp) (chainHead rkem role)
      (fun out => tail (out.1, out.2.updated) >>= fun bad => pure (out.2.bad || bad))
      (fun out => (pure out.2.bad : ProbComp Bool)) (fun out => tail (out.1, out.2.updated))
      (· = true) (· = true) (· = true) (fun out => by cases out.2.bad <;> simp)
    simpa only [nextPair, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      using hunion
  have htail : Pr{let x ← nextPair >>= tail}[x = true] ≤
      Pr{let x ← chainExp rkem role.peer q}[x = true] + δdist := by
    let : MeasurableSpace (Par × (EK × DK)) := ⊤
    refine (prEvent_le_prEvent_add_measureETVDist _ (chainInitial rkem role.peer >>= tail)
      _ .of_discrete).trans
      (add_le_add le_rfl ?_)
    exact (OracleComp.measureETVDist_bind_right_le _ _ tail).trans
      (chainHead_updated_measureETVDist_le rkem role δdist h.2)
  refine hsplit.trans ((add_le_add (chainHead_bad_le rkem role δcorr h.1) htail).trans ?_)
  exact le_of_eq (by ac_rfl)

/-- With RKEM correctness errors `δcorr` and `δdist`, each round contributes at most `δcorr`
to the disagreement bound and each transition at most `δdist`. -/
theorem chainExp_error_le (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K]
    (role : Role) (q : ℕ) (δcorr δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let x ← chainExp rkem role q}[x = true] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  induction q generalizing role with
  | zero => simp [chainExp, chain]
  | succ q ih =>
      cases q with
      | zero =>
          simpa [chainExp, chain, chainHead, map_eq_bind_pure_comp, bind_assoc]
            using chainHead_bad_le rkem role δcorr h.1
      | succ q =>
          refine (chainExp_succ_le rkem role (q + 1) δcorr δdist h).trans ?_
          refine (add_le_add le_rfl (ih role.peer)).trans (le_of_eq ?_)
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          ac_rfl

/-! ## Perfect correctness of a round -/

section Perfect

variable [DecidableEq K]

/-- For every possible public parameter and directly generated receiver pair, the round
outputs equal keys and a possible directly generated pair for the sender. -/
theorem chainRound_correct_of_perfect
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (role : Role) {par : Par} {peer : EK × DK} {round : ChainRound EK DK CT K}
    (hpar : par ∈ support rkem.rsetup)
    (hpeer : peer ∈ support (role.peer.keygenUpdated rkem par))
    (hround : round ∈ support (chainRound rkem role par peer)) :
    round.senderKey = round.receiverKey ∧
      round.updated ∈ support (role.keygenUpdated rkem par) := by
  have hhead : (par, round) ∈ support (chainHead rkem role) := by
    simp only [chainHead, chainInitial, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    exact ⟨(par, peer), ⟨par, hpar, peer, hpeer, rfl⟩, round, hround, rfl⟩
  constructor
  · have hbad := nonpos_iff_eq_zero.mp (chainHead_bad_le rkem role 0 hcorr.1)
    rw [prEvent_map, prEvent_eq_zero_iff] at hbad
    simpa [ChainRound.bad] using hbad (par, round) hhead
  · let : MeasurableSpace (Par × EK × DK) := ⊤
    have hdist := nonpos_iff_eq_zero.mp (chainHead_updated_measureETVDist_le rkem role 0 hcorr.2)
    rw [measureETVDist_eq_zero_iff] at hdist
    have hnext : (par, round.updated) ∈ support (chainInitial rkem role.peer) := by
      rw [← support_eq_of_evalDistEq (.of_evalDist_eq hdist), support_map]
      exact ⟨(par, round), hhead, rfl⟩
    have hpair : round.updated ∈ support (role.keygenUpdated rkem par) ∧
        par ∈ support rkem.rsetup := by simpa [chainInitial] using hnext
    exact hpair.1

end Perfect

end RKEMScheme
