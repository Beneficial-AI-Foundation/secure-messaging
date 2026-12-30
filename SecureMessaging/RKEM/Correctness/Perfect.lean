/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Correctness.Chain

/-!
# Perfect correctness of an RKEM round

Assume both RKEM correctness errors are zero. The sender and receiver agree in every
possible round, and the sender's updated pair is a possible input to the next round at
the same public parameter.
-/

@[expose] public section

open OracleComp

namespace RKEMScheme

variable {Par EK DK CT K : Type} [DecidableEq K]

/-- For every possible public parameter and directly generated receiver pair, the round
outputs equal keys and a possible directly generated pair for the sender. -/
theorem chainRound_correct_of_perfect
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (role : ChainRole) {par : Par} {peer : EK × DK} {round : ChainRound EK DK CT K}
    (hpar : par ∈ support rkem.rsetup)
    (hpeer : peer ∈ support (chainUpdated rkem role.other par))
    (hround : round ∈ support (chainRound rkem role par peer)) :
    round.senderKey = round.receiverKey ∧
      round.updated ∈ support (chainUpdated rkem role par) := by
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
    have hnext : (par, round.updated) ∈ support (chainInitial rkem role.other) := by
      rw [← support_eq_of_evalDistEq (.of_evalDist_eq hdist), support_map]
      exact ⟨(par, round), hhead, rfl⟩
    have hpair : round.updated ∈ support (chainUpdated rkem role par) ∧ par ∈ support rkem.rsetup :=
      by simpa [chainInitial] using hnext
    exact hpair.1

end RKEMScheme
