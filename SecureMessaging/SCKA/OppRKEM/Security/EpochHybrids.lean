/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RealChallenge
public import SecureMessaging.SCKA.OppRKEM.Security.Normalized

/-!
# Adaptive challenge hybrids

Hybrid `i` makes challenges at epochs at most `i` random and leaves later challenges real.
On a normalized tape containing `q` rounds, hybrid zero is the real game and hybrid `q` is
the random game. Challenges outside the positive tape interval are unavailable, even when
requested adaptively. The distance between these endpoints is bounded by the sum of the
`q` adjacent hybrid distances.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal NNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Challenge mode making precisely the epochs at most `i` random. -/
def epochMode (i : ℕ) : ℕ → Bool := fun e => decide (e ≤ i)

/-- Adjacent modes differ only at the next positive epoch. -/
theorem epochMode_succ (i : ℕ) :
    epochMode (i + 1) = Function.update (epochMode i) (i + 1) true := by
  funext e
  by_cases he : e = i + 1
  · subst e
    simp [epochMode]
  · simp only [Function.update_of_ne he, epochMode]
    simp only [show (e ≤ i + 1) ↔ (e ≤ i) by omega]

/-- The next epoch is real in the preceding hybrid. -/
theorem epochMode_next_real (i : ℕ) :
    Function.update (epochMode i) (i + 1) false = epochMode i := by
  apply Function.update_eq_self_iff.mpr
  simp [epochMode]

/-- Hybrid zero on an agreeing tape is the all-real game, including queries at epoch zero. -/
theorem recordedTapeRun_epochMode_zero {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    recordedTapeRun leak hDet ecEk ecCt (epochMode 0) adv tape =
      recordedTapeRun leak hDet ecEk ecCt (fun _ => false) adv tape := by
  apply recordedTapeRun_eq_on_tape leak hDet ecEk ecCt _ _ adv tape ha
  intro e he _
  simp [epochMode, show ¬e ≤ 0 by omega]

/-- A cutoff at least the tape length gives the all-random game. -/
theorem recordedTapeRun_epochMode_end {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (q : ℕ) (hq : tape.rounds.length ≤ q) :
    recordedTapeRun leak hDet ecEk ecCt (epochMode q) adv tape =
      recordedTapeRun leak hDet ecEk ecCt (fun _ => true) adv tape := by
  apply recordedTapeRun_eq_on_tape leak hDet ecEk ecCt _ _ adv tape ha
  intro e _ he
  simp [epochMode, he.trans hq]

/-- Normalized hybrid zero is exactly the normalized all-real game. -/
theorem normalizedSecurityExp_epochMode_zero {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    normalizedSecurityExp leak hDet ecEk ecCt (epochMode 0) adv q =
      normalizedSecurityExp leak hDet ecEk ecCt (fun _ => false) adv q := by
  apply bind_congr
  intro tape
  exact recordedTapeRun_epochMode_zero leak hDet ecEk ecCt adv tape.agree (agree_round_keys tape)

/-- Normalized hybrid `q` has the output distribution of the normalized all-random game. -/
theorem normalizedSecurityExp_epochMode_end {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    normalizedSecurityExp leak hDet ecEk ecCt (epochMode q) adv q =ᵈ
      normalizedSecurityExp leak hDet ecEk ecCt (fun _ => true) adv q := by
  apply EvalDistEq.bind_congr_of_support
  intro tape ht
  rw [recordedTapeRun_epochMode_end leak hDet ecEk ecCt adv tape.agree
    (agree_round_keys tape) q (by
      simpa [ChainTapeRleak.agree] using (chainTapeRleak_length leak .A q tape ht).le)]

/-- The normalized adaptive secrecy gap is at most the sum of its adjacent epoch gaps. -/
theorem normalizedSecurityExp_dist_le_sum {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    ProbComp.boolDistAdvantage
      (normalizedSecurityExp leak hDet ecEk ecCt (fun _ => true) adv q)
      (normalizedSecurityExp leak hDet ecEk ecCt (fun _ => false) adv q) ≤
    ∑ i ∈ Finset.range q, ProbComp.boolDistAdvantage
      (normalizedSecurityExp leak hDet ecEk ecCt (epochMode (i + 1)) adv q)
      (normalizedSecurityExp leak hDet ecEk ecCt (epochMode i) adv q) := by
  let H i := normalizedSecurityExp leak hDet ecEk ecCt (epochMode i) adv q
  have hsum (n : ℕ) : (H n).boolDistAdvantage (H 0) ≤
      ∑ i ∈ Finset.range n, (H (i + 1)).boolDistAdvantage (H i) := by
    induction n with
    | zero => simp [ProbComp.boolDistAdvantage]
    | succ n ih =>
      have htri := ProbComp.boolDistAdvantage_triangle (H (n + 1)) (H n) (H 0)
      rw [Finset.sum_range_succ]
      linarith
  have h := hsum q
  dsimp only [H] at h
  rw [normalizedSecurityExp_epochMode_zero] at h
  have he := (normalizedSecurityExp_epochMode_end leak hDet ecEk ecCt adv q).prEvent_eq
    (· = true)
  simpa only [ProbComp.boolDistAdvantage, he] using h

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The standard guessing advantage is bounded by half the sum of adjacent normalized
challenge gaps plus one chain correctness error. Primitive bounds on these gaps are separate. -/
theorem security_advantage_le_epoch_hybrids
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (∑ i ∈ Finset.range q, ProbComp.boolDistAdvantage
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt
          (rleakSampler.epochMode (i + 1)) adv q)
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt
          (rleakSampler.epochMode i) adv q)) / 2 +
      (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  have h := security_advantage_le_normalized rkem hDet ecEk ecCt hEk hCt leak adv q hq
    δcorr δdist hcorr
  have hg := rleakSampler.normalizedSecurityExp_dist_le_sum leak hDet ecEk ecCt adv q
  linarith

end oppRkemCKA
