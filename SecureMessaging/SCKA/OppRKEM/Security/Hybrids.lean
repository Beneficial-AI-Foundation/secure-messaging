/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Challenge
public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.SCKA.OppRKEM.Security.Tape.Keys

/-!
# Hybrid games for the SCKA challenge oracles

`normalizedSecurityExp` replaces each receiver key by the sender key of the same round.
For an adversary making at most `q` sends, `indistinguishability_le_normalized` bounds its
advantage by half the difference in acceptance probability between the two normalized games
plus the probability bound for disagreement in a `q`-round RKEM chain.

Hybrid `i` uses uniform challenge keys through epoch `i` and recorded keys thereafter
(`epochMode`). Hybrid `0` is the normalized game with real challenge keys, and hybrid `q` has
the output distribution of the one with uniform keys (`normalizedSecurityExp_epochMode_zero`,
`normalizedSecurityExp_epochMode_end`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

namespace Security

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The initialized security game on a tape with all recorded receiver keys normalized. -/
def normalizedSecurityExp
    (mode : ℕ → Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) : ProbComp Bool :=
  chainTapeRleak leak .A q >>= fun tape =>
    recordedTapeRun leak hDet ecEk ecCt mode adv tape.agree

/-- Normalizing one fixed-bit game costs at most the complete-chain correctness error. -/
theorem normalizedSecurityExp_dist_le
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist) :
    (normalizedSecurityExp leak hDet ecEk ecCt (fun _ => b) adv q).boolDistAdvantage
      (indExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure) ≤
        (q : ℝ) * δagree + ((q - 1 : ℕ) : ℝ) * δdist := by
  have he := (recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq).prEvent_eq
    (· = true)
  have hb := agreement_observation_bound leak .A q
    (recordedTapeRun leak hDet ecEk ecCt (fun _ => b) adv) δagree δdist hcorr
  simpa only [normalizedSecurityExp, ProbComp.boolDistAdvantage, he] using hb

end Security

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The indistinguishability advantage is at most half the gap between normalized games
plus the chain disagreement bound. -/
theorem indistinguishability_le_normalized
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      ProbComp.boolDistAdvantage
        (Security.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => true) adv q)
        (Security.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => false) adv q) / 2 +
      (q : ℝ) * δagree + ((q - 1 : ℕ) : ℝ) * δdist := by
  let game (b : Bool) := Security.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => b) adv q
  let p (b : Bool) := (Pr{let x ← game b}[x = true]).toReal
  rw [add_assoc]
  apply sckaIndAdvantage_le_of_abs_sub_le _ _ _ _ p
  intro b
  rw [abs_sub_comm]
  exact Security.normalizedSecurityExp_dist_le
    leak hDet ecEk ecCt hEk hCt b adv q hq δagree δdist hcorr

/-! ## Replacing challenge keys in epoch order -/

namespace Security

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
theorem recordedTapeRun_epochMode_zero
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    recordedTapeRun leak hDet ecEk ecCt (epochMode 0) adv tape =
      recordedTapeRun leak hDet ecEk ecCt (fun _ => false) adv tape := by
  apply recordedTapeRun_eq_on_tape leak hDet ecEk ecCt _ _ adv tape ha
  intro e he _
  simp [epochMode, show ¬e ≤ 0 by omega]

/-- A cutoff at least the tape length gives the all-random game. -/
theorem recordedTapeRun_epochMode_end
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
theorem normalizedSecurityExp_epochMode_zero
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    normalizedSecurityExp leak hDet ecEk ecCt (epochMode 0) adv q =
      normalizedSecurityExp leak hDet ecEk ecCt (fun _ => false) adv q := by
  apply bind_congr
  intro tape
  exact recordedTapeRun_epochMode_zero leak hDet ecEk ecCt adv tape.agree (agree_round_keys tape)

/-- Normalized hybrid `q` has the output distribution of the normalized all-random game. -/
theorem normalizedSecurityExp_epochMode_end
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    normalizedSecurityExp leak hDet ecEk ecCt (epochMode q) adv q =ᵈ
      normalizedSecurityExp leak hDet ecEk ecCt (fun _ => true) adv q := by
  apply EvalDistEq.bind_congr_of_support
  intro tape ht
  rw [recordedTapeRun_epochMode_end leak hDet ecEk ecCt adv tape.agree
    (agree_round_keys tape) q (by
      simpa [ChainTapeRleak.agree] using (chainTapeRleak_length leak .A q tape ht).le)]

end Security

end oppRkemCKA
