/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.RKEM.Security.Simulation

/-!
# Forward security with a fully exposed future chain

An FS-IND-CPA challenge includes the sender's updated pair, which suffices to sample every
subsequent round. `forwardSuffixReduction` gives the distinguisher all future fresh and updated
secret keys, shared keys, generation and encapsulation coins, and one fresh lookahead pair.
The fixed-bit acceptance gap is still bounded by twice the one-shot FS-IND-CPA guessing bound.
The challenged round's fresh secret key and coins are excluded from this view.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K RKey REnc : Type}

/-- The one-shot forward-security experiment with its challenge bit fixed. -/
def fsFixedBit (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : ChainRole) (adv : FSINDCPAAdversary Par EK DK CT K) (b : Bool) : ProbComp Bool := do
  let randomKey ← $ᵗ K
  let par ← rkem.rsetup
  let fresh ← chainFresh rkem role par
  let peer ← chainUpdated rkem role.other par
  let (ct, key, dk) ← match role with
    | .A => rkem.rencA par peer.1 fresh.2
    | .B => rkem.rencB par peer.1 fresh.2
  let (_, ek) ← match role with
    | .A => rkem.rdecB par peer.2 ct fresh.1
    | .B => rkem.rdecA par peer.2 ct fresh.1
  adv par fresh.1 ek peer.1 ct dk (if b then randomKey else key)

/-- The fixed-bit FS-IND-CPA gap is twice the corresponding guessing advantage. -/
theorem fsFixedBit_dist_eq (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : ChainRole) (adv : FSINDCPAAdversary Par EK DK CT K) :
    (fsFixedBit rkem role adv true).boolDistAdvantage (fsFixedBit rkem role adv false) =
      2 * (match role with
        | .A => rkem.fsIndCpaAdvantageA adv
        | .B => rkem.fsIndCpaAdvantageB adv) := by
  have h := simulationFixedBit_dist_eq (pure ())
    (fun _ b => fsFixedBit rkem role adv b) (fun _ bit => pure bit)
  simp only [simulationFixedBit, simulationGuess, pure_bind, bind_pure] at h
  cases role <;>
    simpa only [fsFixedBit, chainFresh, chainUpdated, ChainRole.other, securityExpA,
      securityExpB, fsIndCpaAdvantageA, fsIndCpaAdvantageB, bind_assoc] using h

/-- Forward security bounds every fixed-bit continuation gap. -/
theorem fsFixedBit_dist_le (rkem : RKEMScheme ProbComp Par EK DK CT K) [SampleableType K]
    (role : ChainRole) (adv : FSINDCPAAdversary Par EK DK CT K) (ε : ℝ)
    (h : rkem.FSINDCPASecure adv adv ε) :
    (fsFixedBit rkem role adv true).boolDistAdvantage (fsFixedBit rkem role adv false) ≤ 2 * ε := by
  rw [fsFixedBit_dist_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  cases role with
  | A => exact (le_max_left _ _).trans h
  | B => exact (le_max_right _ _).trans h

/-- The challenged round's forward-security view and the fully exposed subsequent rounds. -/
structure ForwardSuffixView (EK DK CT K RKey REnc : Type) where
  /-- Sender's fresh public key in the challenged round. -/
  freshEK : EK
  /-- Sender's updated pair, used by the following round. -/
  updated : EK × DK
  /-- Receiver's public key in the challenged round. -/
  peerEK : EK
  /-- Ciphertext of the challenged round. -/
  ciphertext : CT
  /-- Real sender key or independent uniform challenge key. -/
  challenge : K
  /-- Complete subsequent rounds, including their secret keys and coins. -/
  rounds : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Fresh pair and coins for the next uncompleted round. -/
  lookahead : (EK × DK) × RKey

/-- Reduce a continuation observing the full future chain to one FS-IND-CPA challenge. -/
def forwardSuffixReduction {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : Par → ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool) :
    FSINDCPAAdversary Par EK DK CT K := fun par ek ek' peer ct dk' challenge => do
  let rounds ← chainRleak leak role.other par (ek', dk') q
  let lookahead ← chainFreshRleak leak (role.other.advance q) par
  adv par ⟨ek, (ek', dk'), peer, ct, challenge, rounds, lookahead⟩

/-- Run one honest challenged round followed by `q` fully exposed rounds and one lookahead. -/
def forwardSuffixExp {rkem : RKEMScheme ProbComp Par EK DK CT K} [SampleableType K]
    (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : Par → ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let randomKey ← $ᵗ K
  let (par, peer) ← chainInitial rkem role
  let round ← chainRound rkem role par peer
  let rounds ← chainRleak leak role.other par round.updated q
  let lookahead ← chainFreshRleak leak (role.other.advance q) par
  adv par ⟨round.fresh.1, round.updated, peer.1, round.ciphertext,
    if b then randomKey else round.senderKey, rounds, lookahead⟩

/-- The explicit chain experiment has the distribution of the one-shot reduction. -/
theorem forwardSuffixExp_evalDistEq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [SampleableType K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : Par → ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    forwardSuffixExp leak role q adv b =ᵈ
      fsFixedBit rkem role (forwardSuffixReduction leak role q adv) b := by
  cases role <;>
    simp only [forwardSuffixExp, chainInitial, chainRound, fsFixedBit, forwardSuffixReduction,
      chainFresh, chainUpdated, ChainRole.other, bind_assoc, pure_bind] <;>
    refine EvalDistEq.bind_right _ fun randomKey => ?_ <;>
    refine EvalDistEq.bind_right _ fun par => ?_ <;>
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- Revealing all subsequent rounds costs no additional forward-security advantage. -/
theorem forwardSuffixExp_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [SampleableType K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : Par → ForwardSuffixView EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (ε : ℝ)
    (h : rkem.FSINDCPASecure (forwardSuffixReduction leak role q adv)
      (forwardSuffixReduction leak role q adv) ε) :
    (forwardSuffixExp leak role q adv true).boolDistAdvantage
      (forwardSuffixExp leak role q adv false) ≤ 2 * ε := by
  have heq (b : Bool) : Pr{let x ← forwardSuffixExp leak role q adv b}[x = true] =
      Pr{let x ← fsFixedBit rkem role (forwardSuffixReduction leak role q adv) b}[x = true] := by
    exact (forwardSuffixExp_evalDistEq leak role q adv b).prEvent_eq (· = true)
  simpa only [ProbComp.boolDistAdvantage, heq] using
    fsFixedBit_dist_le rkem role (forwardSuffixReduction leak role q adv) ε h

end RKEMScheme
