/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppBiKEM.Security.Tracked

/-!
# Opp-BiKEM — Failure probability under security queries

**Setting.** Let `ε := kem.correctnessError ProbCompRuntime.probComp` be the KEM correctness
error, and let `trackedScore` be the failure score of a tracked state: `1` once the flag is set,
and otherwise the probability that the next decapsulation fails.

**Main result** (`security_kemFailure_le`). With deterministic decapsulation and correct erasure
codes, for either challenge bit `b` and every adversary making at most `q` ordinary or leaking
sends, the flag of the tracked security run from `(initState, false)` is set with probability at
most `q · ε`.

The per-query bound of the correctness game extends to the security oracles: an ordinary or
leaking send raises the expected score by at most `ε`, a leaking send through the
coin-forgetting marginal of the ordinary send (`sendWith_rleak_forget`), and every other query
leaves it unchanged (`trackedSecurity_score_step_le`).
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme ENNReal
open OracleComp.ProgramLogic

namespace oppBiKemCKA

variable {K PK SK C Sym : Type}

/-- A's leaking send raises the expected tracked score by at most `ε` from a state
satisfying `GameInv` without current KEM failure. -/
lemma tracked_sendArleak_score_le
    [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (leak : kem.RandLeak)
    (b : Bool)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false) :
    wp
      ((trackedSecurityImpl kem hDet ecEk ecCt leak b
        SCKAScheme.sckaSecuritySpec.OSendArleak).run (s, false))
      (fun z => trackedScore hDet z.2) ≤
      trackedScore hDet (s, false) + kem.correctnessError ProbCompRuntime.probComp := by
  rw [QueryImpl.extendState_apply, bind_pure_comp, wp_map, Function.comp_def]
  apply SCKAScheme.oracleSendArleak_wp_le
      (scheme kem hDet ecEk ecCt leak) (rleakEpochs .A)
      (sendWith_rleak_forget kem .A ecEk ecCt leak) s (leakEpochs .A s.stA)
      (score := fun state => trackedScore hDet (state, false || kemFailure hDet state))
      (c := trackedScore hDet (s, false) + kem.correctnessError ProbCompRuntime.probComp)
  · intro key msg epoch state coins hout
    exact sendWith_exposure .A leak.keygenRleak leak.encapsRleak ecEk ecCt s.stA
      key msg epoch state coins hout
  · intro state exposed
    rfl
  · simp only [hfail, Bool.or_self, self_le_add_right]
  · have h := tracked_sendA_score_le kem hDet ecEk ecCt leak s hs hfail
    rw [QueryImpl.extendState_apply, bind_pure_comp, wp_map, Function.comp_def] at h
    exact h

/-- B's leaking send raises the expected tracked score by at most `ε` from a state
satisfying `GameInv` without current KEM failure. -/
lemma tracked_sendBrleak_score_le
    [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (leak : kem.RandLeak)
    (b : Bool)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false) :
    wp
      ((trackedSecurityImpl kem hDet ecEk ecCt leak b
        SCKAScheme.sckaSecuritySpec.OSendBrleak).run (s, false))
      (fun z => trackedScore hDet z.2) ≤
      trackedScore hDet (s, false) + kem.correctnessError ProbCompRuntime.probComp := by
  rw [QueryImpl.extendState_apply, bind_pure_comp, wp_map, Function.comp_def]
  apply SCKAScheme.oracleSendBrleak_wp_le
      (scheme kem hDet ecEk ecCt leak) (rleakEpochs .B)
      (sendWith_rleak_forget kem .B ecEk ecCt leak) s (leakEpochs .B s.stB)
      (score := fun state => trackedScore hDet (state, false || kemFailure hDet state))
      (c := trackedScore hDet (s, false) + kem.correctnessError ProbCompRuntime.probComp)
  · intro key msg epoch state coins hout
    exact sendWith_exposure .B leak.keygenRleak leak.encapsRleak ecEk ecCt s.stB
      key msg epoch state coins hout
  · intro state exposed
    rfl
  · simp only [hfail, Bool.or_self, self_le_add_right]
  · have h := tracked_sendB_score_le kem hDet ecEk ecCt leak s hs hfail
    rw [QueryImpl.extendState_apply, bind_pure_comp, wp_map, Function.comp_def] at h
    exact h

/-- One security query raises the expected tracked score by at most `ε` if it is an
ordinary or leaking send and not at all otherwise, from any state satisfying the tracked
invariant. -/
lemma trackedSecurity_score_step_le
    [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (hEk : ecEk.ec.Correct)
    (hCt : ecCt.ec.Correct)
    (leak : kem.RandLeak)
    (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (p : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym) × Bool)
    (hp : trackedInv (GameInv kem ecEk ecCt) (kemFailure hDet) p) :
    wp ((trackedSecurityImpl kem hDet ecEk ecCt leak b t).run p)
      (fun z => trackedScore hDet z.2) ≤
      trackedScore hDet p +
        if SCKAScheme.sckaSecuritySpec.isSendQuery t then
          kem.correctnessError ProbCompRuntime.probComp
        else 0 := by
  obtain ⟨s, flag⟩ := p
  cases flag with
  | true =>
    exact trackedImpl_wp_flag_le _ _ _ 1 (fun s => trackedScore_true hDet s) t s _
  | false =>
    obtain ⟨hs, hfail⟩ := trackedInv_of_flag_false hp rfl
    rcases t with (((((t | u) | u) | t) | u) | u)
    · rw [SCKAScheme.sckaSecuritySpec.isSendQuery_OCorrectness]
      exact tracked_step_score_le kem hDet ecEk ecCt leak hEk hCt t (s, false)
        (Or.inr ⟨hs, hfail⟩)
    · cases u
      simpa only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte] using
        tracked_sendArleak_score_le kem hDet ecEk ecCt leak b s hs hfail
    · cases u
      simpa only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte] using
        tracked_sendBrleak_score_le kem hDet ecEk ecCt leak b s hs hfail
    all_goals
      simp only [SCKAScheme.sckaSecuritySpec.isSendQuery, Bool.false_eq_true, ↓reduceIte,
        add_zero]
      rw [QueryImpl.extendState_apply, bind_pure_comp, wp_map, Function.comp_def]
    · refine (SCKAScheme.oracleChall_wp_le b t s
        (fun state => trackedScore hDet (state, false || kemFailure hDet state))
        (fun _ _ => rfl)).trans ?_
      simp only [hfail, Bool.or_self, Std.le_refl]
    · cases u
      refine (SCKAScheme.oracleCorruptA_wp_le vuln s
        (fun state => trackedScore hDet (state, false || kemFailure hDet state))
        (fun _ _ => rfl)).trans ?_
      simp only [hfail, Bool.or_self, Std.le_refl]
    · cases u
      refine (SCKAScheme.oracleCorruptB_wp_le vuln s
        (fun state => trackedScore hDet (state, false || kemFailure hDet state))
        (fun _ _ => rfl)).trans ?_
      simp only [hfail, Bool.or_self, Std.le_refl]

/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking sends.

Then, for either challenge bit `b`, the historical KEM-failure flag of the tracked security run
of `adv` from the initial state is set with probability at most `q · ε`, where `ε` is the
correctness error of `kem`. -/
theorem security_kemFailure_le
    [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (hEk : ecEk.ec.Correct)
    (hCt : ecCt.ec.Correct)
    (leak : kem.RandLeak)
    (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    Pr{let z ← (simulateQ (trackedSecurityImpl kem hDet ecEk ecCt leak b) adv).run
          (initState (K := K) (PK := PK) (SK := SK) (C := C) (Sym := Sym), false)}[z.2.2 = true] ≤
      (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp :=
  (OracleComp.tracked_bad_le_of_score_step _ (kemFailure hDet) (GameInv kem ecEk ecCt)
    (fun z => trackedScore hDet z)
    (fun t => SCKAScheme.sckaSecuritySpec.isSendQuery t = true)
    (kem.correctnessError ProbCompRuntime.probComp)
    (fun p hp => one_le_trackedScore_of_flag hDet p hp)
    (trackedSecurityImpl_preservesInv kem hDet ecEk ecCt hEk hCt leak b)
    (trackedSecurity_score_step_le kem hDet ecEk ecCt hEk hCt leak b)
    adv q hq _ (trackedInv_init kem hDet ecEk ecCt)).trans_eq
    (by rw [trackedScore_init kem hDet, zero_add])

/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking sends.

Then, for either challenge bit `b`, the security run of `adv` from the initial state ends with
`correct = false` with probability at most `q · ε`, where `ε` is the correctness error of `kem`. -/
theorem correctness_failure_le_security
    [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (hEk : ecEk.ec.Correct)
    (hCt : ecCt.ec.Correct)
    (leak : kem.RandLeak)
    (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    Pr{let z ← (simulateQ (SCKAScheme.sckaSecurityImpl b (exposure .A leak) (exposure .B leak)
          (scheme kem hDet ecEk ecCt leak)) adv).run
          (initState (K := K) (PK := PK) (SK := SK) (C := C) (Sym := Sym))}[z.2.correct = false] ≤
      (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp :=
  (prEvent_not_good_le_tracked_bad _ (kemFailure hDet) (GameInv kem ecEk ecCt)
    (fun s => s.correct) (fun _ hs => hs.1)
    (trackedSecurityImpl_preservesInv kem hDet ecEk ecCt hEk hCt leak b) adv _
    (trackedInv_init kem hDet ecEk ecCt)).trans
    (security_kemFailure_le kem hDet ecEk ecCt hEk hCt leak b adv q hq)

end oppBiKemCKA
