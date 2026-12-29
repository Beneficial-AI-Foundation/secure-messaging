/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Reduction.Receive
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Reduction.Send
public import SecureMessaging.SCKA.Correctness.Tracked

/-!
# Opp-UniKEM-CKA One-Step Score Bounds

Let `ε := factorCorrectnessError kem onoff`. For every tracked state satisfying

```text
trackedInv (s, b) :=
  b = true ∨ (reachableInv s ∧ currentKEMFailure s = false).
```

this module proves that one oracle query increases the expected tracked failure
score by at most `ε` for `SendA` and `SendB`, and by zero for every other query.

-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme
open OracleComp.ProgramLogic

namespace oppUniKemCKA

variable {K PK SK C Sym : Type}
variable [DecidableEq Sym]

open SCKAScheme.sckaCorrectnessSpec

namespace Reduction.Internal

/-- Run one correctness oracle step and update the failure flag, which remains
set once a KEM inconsistency occurs. -/
abbrev trackedCorrectnessImpl [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff) :
    QueryImpl (SCKAScheme.sckaCorrectnessSpec (Message Sym))
      (StateT
        (SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym) × Bool)
        ProbComp) :=
  trackedImpl (SCKAScheme.sckaCorrectnessImpl (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
    (currentKEMFailure kem onoff hDet)

/-- The tracked invariant: failure is already recorded, or the game state is
reachable and its current KEM material is consistent. -/
abbrev trackedInv [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (p : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym) × Bool) : Prop :=
  OracleComp.trackedInv (reachableInv kem onoff ecEk ecCt0 ecCt1)
    (currentKEMFailure kem onoff hDet) p

/-- Once the failure flag is set, one tracked step has expected failure score
at most the current score plus any nonnegative allowance. -/
lemma tracked_step_score_le_of_bad [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (p : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym) × Bool)
    (hbad : p.2 = true) (epsilon : ℝ≥0∞) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run p)
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff p + epsilon := by
  obtain ⟨s, b⟩ := p
  obtain rfl : b = true := hbad
  exact trackedImpl_wp_flag_le _ _ _ 1 
    (fun _ => by simp only [trackedFailureScore, ↓reduceIte]) t s epsilon

/-- `SendA` or `SendB`, viewed as a proposition (`SCKAScheme.isSendQuery`). -/
abbrev IsSendQuery (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain) : Prop :=
  SCKAScheme.isSendQuery t = true

/-- From a reachable state without a current KEM failure, `SendA` increases
the expected tracked failure score by at most the staged correctness error. -/
lemma tracked_sendA_score_le [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hfail : currentKEMFailure kem onoff hDet s = false) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) OSendA).run
          (s, false))
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff (s, false) +
        factorCorrectnessError kem onoff := by
  change wp (do
      let y ← (SCKAScheme.oracleSendA
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2)))
      (fun z => trackedFailureScore kem onoff z.2) ≤ _
  cases hdk : s.stA.dkA with
  | none =>
      rw [SCKAScheme.oracleSendA_run_eq]
      simp only [scheme, sendA, hdk, map_pure, bind_pure_comp, Functor.map_map]
      rw [wp_map, Function.comp_def]
      change wp kem.keygen (fun kp =>
        trackedFailureScore kem onoff
          (sendAKeygenState onoff ecEk s kp,
            currentKEMFailure kem onoff hDet (sendAKeygenState onoff ecEk s kp))) ≤ _
      refine (wp_mono kem.keygen (post' := fun kp => currentFailurePotential kem onoff
          (installAKeypair onoff s kp.1 kp.2)) ?_).trans ?_
      · intro kp
        have hbad := installAKeypair_currentKEMFailure_false kem onoff hDet
          ecEk ecCt0 ecCt1 s hs hdk kp.1 kp.2
        have hbad' : currentKEMFailure kem onoff hDet
            (sendAKeygenState onoff ecEk s kp) = false := by
          simpa only [currentKEMFailure, sendAKeygenState, ne_eq, decide_not, Bool.ite_false_right,
              Bool.and_eq_false_imp, decide_eq_true_eq, installAKeypair] using hbad
        unfold trackedFailureScore
        rw [hbad']
        simp only [Bool.false_eq_true, ↓reduceIte, currentFailurePotential, sendAKeygenState,
            Option.map₂_coe_right, Option.map_some, Prod.mk.eta, installAKeypair, Std.le_refl]
      · rw [wp_eq_tsum]
        exact keygen_failurePotential_le kem onoff ecEk ecCt0 ecCt1 s hs hdk
  | some sk =>
      rcases hs with ⟨T, hInv⟩
      have hknown := hInv.knownPrefixA (tcur := s.stA.t - 1) le_rfl
      have hekSome : s.stA.ekA.isSome := by
        simpa only [hdk, Option.isSome_some] using hInv.keypairAShape
      obtain ⟨pk, hek⟩ := Option.isSome_iff_exists.mp hekSome
      let ich := if s.stA.ack.ekRec then s.stA.ich else s.stA.ich + 1
      let ch? : Option (ℕ × Sym) :=
        if s.stA.ack.ekRec then none else some (ecEk.encode pk ich)
      let msg : Message Sym := (ch?, s.stA.ack, s.stA.t, none)
      let s' := { s with
        stA := { s.stA with ich := ich }
        tcurA := s.stA.t - 1
        msgA := Function.update s.msgA (s.nA + 1) (some (msg, s.stA.t - 1))
        nA := s.nA + 1
        correct := s.correct && decide (s.tcurA ≤ s.stA.t - 1) }
      have hpot : currentFailurePotential kem onoff s' =
          currentFailurePotential kem onoff s := by
        exact currentFailurePotential_congr kem onoff s s' rfl rfl rfl rfl
          rfl rfl rfl
      have hfail' : currentKEMFailure kem onoff hDet s' = false := by
        simpa only [currentKEMFailure, ne_eq, decide_not, Bool.ite_false_right,
            Bool.and_eq_false_imp, decide_eq_true_eq] using hfail
      have hrun : (do
          let y ← (SCKAScheme.oracleSendA
            (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
          pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) =
          pure (some (s.stA.t - 1, none, msg),
            (s', currentKEMFailure kem onoff hDet s')) := by
        rw [SCKAScheme.oracleSendA_run_eq]
        simp only [SCKAScheme.sendAUpdate, scheme, sendA, hdk, hek, bind_pure_comp, map_pure,
            Option.map_none, hknown, Bool.and_true, Bool.false_or, msg, ch?, ich, s']
      rw [hrun, wp_pure]
      simp only [trackedFailureScore, hfail', Bool.false_eq_true, ↓reduceIte, hpot,
          self_le_add_right]

/-- Case `s.stB.ct0 = none` of `tracked_sendB_score_le`. -/
private lemma tracked_sendB_score_le_of_ct0_none [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (hct0 : s.stB.ct0 = none) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) OSendB).run
          (s, false))
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff (s, false) +
        factorCorrectnessError kem onoff := by
  change wp (do
      let y ← (SCKAScheme.oracleSendB
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2)))
      (fun z => trackedFailureScore kem onoff z.2) ≤ _
  have hknown := hInv.knownPrefixB (tcur := s.stB.t - 1) le_rfl
  have hst : s.stB.stCt = none := by
    simpa only [hct0, Option.isSome_none, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] using hInv.offBShape
  have hct1 : s.stB.ct1 = none := by
    have hoff : (T s.stB.t).off = none := by
      simpa only [hst, hct0, Option.map₂_none_right] using hInv.offB
    have hon : (T s.stB.t).on = none := by
      by_contra hne
      simpa only [hoff, Option.isSome_none, Bool.false_eq_true] using (T s.stB.t).on_off
        (Option.isSome_iff_ne_none.mpr hne)
    have hmap := hInv.onB
    rw [hon] at hmap
    simpa only [Option.map_none] using hmap.symm
  cases hack : s.stB.ack.ctRec with
  | false =>
      let msg (off : onoff.St × onoff.C₀) : Message Sym :=
        (some (ecCt0.encode off.2 1), s.stB.ack, s.stB.t, some 0)
      have hrun : (do
          let y ← (SCKAScheme.oracleSendB
            (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
          pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) =
          (fun off =>
            (some (s.stB.t - 1, none, msg off),
              (sendBOffState onoff s off 1 (msg off),
                currentKEMFailure kem onoff hDet
                  (sendBOffState onoff s off 1 (msg off))))) <$>
            onoff.encapsOff := by
        rw [SCKAScheme.oracleSendB_run_eq]
        simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, Bool.not_eq_eq_eq_not,
            Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, ↓reduceIte, zero_add,
            Functor.map_map, Option.map_none, hknown, Bool.and_true, Bool.false_or, sendBOffState,
            sendBNoneState, msg]
      rw [hrun, wp_map, Function.comp_def]
      simp_rw [sendBOffState_score kem onoff hDet s _ 1 _ hct1]
      rw [wp_eq_tsum]
      simpa only [trackedFailureScore, Bool.false_eq_true, ↓reduceIte, ge_iff_le] using
        off_failurePotential_le kem onoff ecEk ecCt0 ecCt1 s
          ⟨T, hInv⟩ hct0
  | true =>
      cases hek : s.stB.ekA with
      | none =>
          let msg : Message Sym := (none, s.stB.ack, s.stB.t, none)
          have hrun : (do
              let y ← (SCKAScheme.oracleSendB
                (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
              pure (y.1, (y.2,
                false || currentKEMFailure kem onoff hDet y.2))) =
              (fun off =>
                (some (s.stB.t - 1, none, msg),
                  (sendBOffState onoff s off s.stB.ich msg,
                    currentKEMFailure kem onoff hDet
                      (sendBOffState onoff s off s.stB.ich msg)))) <$>
                onoff.encapsOff := by
            rw [SCKAScheme.oracleSendB_run_eq]
            simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, hek, Bool.not_eq_eq_eq_not,
                Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, Bool.true_eq_false,
                ↓reduceIte, Functor.map_map, Option.map_none, hknown, Bool.and_true, Bool.false_or,
                sendBOffState, sendBNoneState, msg]
          rw [hrun, wp_map, Function.comp_def]
          simp_rw [sendBOffState_score kem onoff hDet s _ s.stB.ich _ hct1]
          rw [wp_eq_tsum]
          simpa only [trackedFailureScore, Bool.false_eq_true, ↓reduceIte, ge_iff_le] using
            off_failurePotential_le kem onoff ecEk ecCt0 ecCt1 s
              ⟨T, hInv⟩ hct0
      | some pk =>
          obtain ⟨sk, ht, hekA, hdk⟩ :=
            newOff_source_shape kem onoff ecEk ecCt0 ecCt1 s ⟨T, hInv⟩
              pk hek hct0
          let msg (out : onoff.C₁ × K) : Message Sym :=
            (some (ecCt1.encode out.1 1), s.stB.ack, s.stB.t, some 1)
          have hrun : (do
              let y ← (SCKAScheme.oracleSendB
                (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
              pure (y.1, (y.2,
                false || currentKEMFailure kem onoff hDet y.2))) =
              onoff.encapsOff >>= fun off =>
                (fun out =>
                  (some (s.stB.t - 1, some s.stB.t, msg out),
                    (sendBOffOnState onoff s off out.1 out.2 (msg out),
                      currentKEMFailure kem onoff hDet
                        (sendBOffOnState onoff s off out.1 out.2
                          (msg out))))) <$>
                  onoff.encapsOn off.1 pk := by
            rw [SCKAScheme.oracleSendB_run_eq]
            simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, hek, hct1,
                Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack,
                Bool.true_eq_false, ↓reduceIte, map_bind, Functor.map_map, Option.map_some,
                Bool.false_or, sendBOffOnState, sendBKeyState, msg]
          have hinner (off : onoff.St × onoff.C₀) :
              wp
                  ((fun out =>
                    (some (s.stB.t - 1, some s.stB.t, msg out),
                      (sendBOffOnState onoff s off out.1 out.2 (msg out),
                        currentKEMFailure kem onoff hDet
                          (sendBOffOnState onoff s off out.1 out.2
                            (msg out))))) <$>
                    onoff.encapsOn off.1 pk)
                  (fun z => trackedFailureScore kem onoff z.2) =
                failureAfterBoth kem onoff pk sk off.1 off.2 := by
            rw [wp_map, Function.comp_def]
            rw [wp_eq_tsum]
            rw [failureAfterBoth_eq_indicator kem onoff hDet]
            refine tsum_congr fun out => ?_
            congr 1
            exact sendBOffOnState_score kem onoff hDet s sk off out.1 out.2
              (msg out) ht hdk
          rw [hrun, wp_bind_eq_tsum]
          have hpot : currentFailurePotential kem onoff s =
              failureAfterKeypair kem onoff pk sk := by
            simp only [currentFailurePotential, ht, ↓reduceIte, hct1, Option.isSome_none,
                Bool.false_eq_true, hekA, hdk, Option.map₂_coe_right, Option.map_some, hst, hct0,
                Option.map₂_none_right]
          calc
            (∑' off : onoff.St × onoff.C₀, Pr{let x ← onoff.encapsOff}[x = off] *
                wp
                  ((fun out =>
                    (some (s.stB.t - 1, some s.stB.t, msg out),
                      (sendBOffOnState onoff s off out.1 out.2 (msg out),
                        currentKEMFailure kem onoff hDet
                          (sendBOffOnState onoff s off out.1 out.2
                            (msg out))))) <$>
                    onoff.encapsOn off.1 pk)
                  (fun z => trackedFailureScore kem onoff z.2)) =
                failureAfterKeypair kem onoff pk sk := by
                  unfold failureAfterKeypair
                  refine tsum_congr fun off => ?_
                  rw [hinner]
            _ ≤ trackedFailureScore kem onoff (s, false) +
                factorCorrectnessError kem onoff := by
                  simp only [trackedFailureScore, Bool.false_eq_true, ↓reduceIte, hpot,
                      self_le_add_right]

/-- Case `s.stB.ct0 = some ct0` of `tracked_sendB_score_le`. -/
private lemma tracked_sendB_score_le_of_ct0_some [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (hfail : currentKEMFailure kem onoff hDet s = false)
    (ct0 : onoff.C₀) (hct0 : s.stB.ct0 = some ct0) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) OSendB).run
          (s, false))
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff (s, false) +
        factorCorrectnessError kem onoff := by
  change wp (do
      let y ← (SCKAScheme.oracleSendB
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2)))
      (fun z => trackedFailureScore kem onoff z.2) ≤ _
  have hknown := hInv.knownPrefixB (tcur := s.stB.t - 1) le_rfl
  have hstSome : s.stB.stCt.isSome := by
    simpa only [hct0, Option.isSome_some] using hInv.offBShape
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hstSome
  cases hack : s.stB.ack.ctRec with
  | false =>
      let ich := s.stB.ich + 1
      let msg : Message Sym :=
        (some (ecCt0.encode ct0 ich), s.stB.ack, s.stB.t, some 0)
      let s' := sendBNoneState onoff s { s.stB with ich := ich } msg
      have hpot : currentFailurePotential kem onoff s' =
          currentFailurePotential kem onoff s := by
        exact currentFailurePotential_congr kem onoff s s' rfl rfl rfl rfl
          rfl rfl rfl
      have hfail' : currentKEMFailure kem onoff hDet s' = false := by
        simpa [s', sendBNoneState, currentKEMFailure] using hfail
      have hrun : (do
          let y ← (SCKAScheme.oracleSendB
            (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
          pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) =
          pure (some (s.stB.t - 1, none, msg),
            (s', currentKEMFailure kem onoff hDet s')) := by
        rw [SCKAScheme.oracleSendB_run_eq]
        simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, Bool.not_eq_eq_eq_not,
            Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, ↓reduceIte, map_pure,
            Option.map_none, hknown, Bool.and_true, Bool.false_or, sendBNoneState, msg, ich, s']
      rw [hrun, wp_pure]
      simp only [trackedFailureScore, hfail', Bool.false_eq_true, ↓reduceIte, hpot,
          self_le_add_right]
  | true =>
      cases hek : s.stB.ekA with
      | none =>
          let msg : Message Sym := (none, s.stB.ack, s.stB.t, none)
          let s' := sendBNoneState onoff s s.stB msg
          have hpot : currentFailurePotential kem onoff s' =
              currentFailurePotential kem onoff s := by
            exact currentFailurePotential_congr kem onoff s s'
              rfl rfl rfl rfl rfl rfl rfl
          have hfail' : currentKEMFailure kem onoff hDet s' = false := by
            simpa [s', sendBNoneState, currentKEMFailure] using hfail
          have hrun : (do
              let y ← (SCKAScheme.oracleSendB
                (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
              pure (y.1, (y.2,
                false || currentKEMFailure kem onoff hDet y.2))) =
              pure (some (s.stB.t - 1, none, msg),
                (s', currentKEMFailure kem onoff hDet s')) := by
            rw [SCKAScheme.oracleSendB_run_eq]
            simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, Bool.not_eq_eq_eq_not,
                Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, Bool.true_eq_false,
                ↓reduceIte, hek, map_pure, Option.map_none, hknown, Bool.and_true, Bool.false_or,
                sendBNoneState, msg, s']
          rw [hrun, wp_pure]
          simp only [trackedFailureScore, hfail', Bool.false_eq_true, ↓reduceIte, hpot,
              self_le_add_right]
      | some pk =>
          cases hct1 : s.stB.ct1 with
          | none =>
              obtain ⟨sk, ht, hekA, hdk⟩ :=
                online_source_shape kem onoff ecEk ecCt0 ecCt1 s ⟨T, hInv⟩
                  pk st ct0 hek hst hct0 hct1
              let msg (out : onoff.C₁ × K) : Message Sym :=
                (some (ecCt1.encode out.1 1), s.stB.ack, s.stB.t, some 1)
              have hrun : (do
                  let y ← (SCKAScheme.oracleSendB
                    (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
                  pure (y.1, (y.2,
                    false || currentKEMFailure kem onoff hDet y.2))) =
                  (fun out =>
                    (some (s.stB.t - 1, some s.stB.t, msg out),
                      (sendBOnState onoff s out.1 out.2 (msg out),
                        currentKEMFailure kem onoff hDet
                          (sendBOnState onoff s out.1 out.2 (msg out))))) <$>
                    onoff.encapsOn st pk := by
                rw [SCKAScheme.oracleSendB_run_eq]
                simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, Bool.not_eq_eq_eq_not,
                    Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, Bool.true_eq_false,
                    ↓reduceIte, hek, hct1, hst, Functor.map_map, Option.map_some, Bool.false_or,
                    sendBOnState, sendBKeyState, msg]
              rw [hrun, wp_map, Function.comp_def]
              have hscore : wp (onoff.encapsOn st pk) (fun out =>
                  trackedFailureScore kem onoff
                    (sendBOnState onoff s out.1 out.2 (msg out),
                      currentKEMFailure kem onoff hDet
                        (sendBOnState onoff s out.1 out.2 (msg out)))) =
                  failureAfterBoth kem onoff pk sk st ct0 := by
                rw [wp_eq_tsum]
                rw [failureAfterBoth_eq_indicator kem onoff hDet]
                refine tsum_congr fun out => ?_
                congr 1
                exact sendBOnState_score kem onoff hDet s sk ct0 out.1 out.2
                  (msg out) ht hdk hct0
              rw [hscore]
              have hpot : currentFailurePotential kem onoff s =
                  failureAfterBoth kem onoff pk sk st ct0 := by
                simp only [currentFailurePotential, ht, ↓reduceIte, hct1, Option.isSome_none,
                    Bool.false_eq_true, hekA, hdk, Option.map₂_coe_right, Option.map_some, hst,
                    hct0]
              simp only [trackedFailureScore, Bool.false_eq_true, ↓reduceIte, hpot,
                  self_le_add_right]
          | some ct1 =>
              let ich := s.stB.ich + 1
              let msg : Message Sym :=
                (some (ecCt1.encode ct1 ich), s.stB.ack, s.stB.t, some 1)
              let s' := sendBNoneState onoff s { s.stB with ich := ich } msg
              have hpot : currentFailurePotential kem onoff s' =
                  currentFailurePotential kem onoff s := by
                exact currentFailurePotential_congr kem onoff s s'
                  rfl rfl rfl rfl rfl rfl rfl
              have hfail' : currentKEMFailure kem onoff hDet s' = false := by
                simpa [s', sendBNoneState, currentKEMFailure] using hfail
              have hrun : (do
                  let y ← (SCKAScheme.oracleSendB
                    (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
                  pure (y.1, (y.2,
                    false || currentKEMFailure kem onoff hDet y.2))) =
                  pure (some (s.stB.t - 1, none, msg),
                    (s', currentKEMFailure kem onoff hDet s')) := by
                rw [SCKAScheme.oracleSendB_run_eq]
                simp only [SCKAScheme.sendBUpdate, scheme, sendB, hct0, Bool.not_eq_eq_eq_not,
                    Bool.not_true, Fin.isValue, bind_pure_comp, pure_bind, hack, Bool.true_eq_false,
                    ↓reduceIte, hek, hct1, map_pure, Option.map_none, hknown, Bool.and_true,
                    Bool.false_or, sendBNoneState, msg, ich, s']
              rw [hrun, wp_pure]
              simp only [trackedFailureScore, hfail', Bool.false_eq_true, ↓reduceIte, hpot,
                  self_le_add_right]

/-- From a reachable state without a current KEM failure, `SendB` increases
the expected tracked failure score by at most the staged correctness error. -/
lemma tracked_sendB_score_le [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hfail : currentKEMFailure kem onoff hDet s = false) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) OSendB).run
          (s, false))
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff (s, false) +
        factorCorrectnessError kem onoff := by
  rcases hs with ⟨T, hInv⟩
  cases hct0 : s.stB.ct0 with
  | none =>
      exact tracked_sendB_score_le_of_ct0_none kem onoff hDet ecEk ecCt0 ecCt1 leak s T hInv hct0
  | some ct0 =>
      exact tracked_sendB_score_le_of_ct0_some kem onoff hDet ecEk ecCt0 ecCt1 leak s T hInv
        hfail ct0 hct0

/-- Every non-send transition preserves the tracked failure score at each
state in the support of the tracked oracle computation. -/
lemma tracked_nonSend_score_support_eq [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (hNonSend : ¬IsSendQuery t)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hfail : currentKEMFailure kem onoff hDet s = false)
    (z : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Range t ×
      (SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym) × Bool))
    (hz : z ∈ support
      (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run
        (s, false))) :
    trackedFailureScore kem onoff z.2 =
      trackedFailureScore kem onoff (s, false) := by
  unfold trackedCorrectnessImpl at hz
  change z ∈ support (do
    let y ← ((SCKAScheme.sckaCorrectnessImpl
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)) t).run s
    pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst z
  match t with
  | OUnif n =>
      change y ∈ support
        ((SCKAScheme.oracleUnif (StA onoff Sym) (StB onoff Sym) K
          (Message Sym) n).run s) at hy
      obtain ⟨r, s'⟩ := y
      obtain rfl : s' = s := SCKAScheme.oracleUnif_preservesInv (· = s) n s rfl _ hy
      simp only [trackedFailureScore, hfail, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  | OSendA =>
      exact False.elim (hNonSend (by simp only [IsSendQuery, SCKAScheme.isSendQuery]))
  | OSendB =>
      exact False.elim (hNonSend (by simp only [IsSendQuery, SCKAScheme.isSendQuery]))
  | ORecvA n =>
      have hpot := oracleRecvA_preserves_failurePotential kem onoff hDet ecEk
        ecCt0 ecCt1 leak n s hs y hy
      have hfail' := oracleRecvA_preserves_currentFailure kem onoff hDet ecEk
        ecCt0 ecCt1 leak n s hs hfail y hy
      simp only [trackedFailureScore, add_apply_inl, add_apply_inr, hfail', Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hpot]
  | ORecvB n =>
      have hpot := oracleRecvB_preserves_failurePotential kem onoff hDet ecEk
        ecCt0 ecCt1 leak n s hs y hy
      have hfail' := oracleRecvB_preserves_currentFailure kem onoff hDet ecEk
        ecCt0 ecCt1 leak n s hs hfail y hy
      simp only [trackedFailureScore, add_apply_inr, hfail', Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hpot]

/-- From a reachable state without a current KEM failure, every non-send
transition has expected tracked failure score at most its initial score. -/
lemma tracked_nonSend_score_le [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (hNonSend : ¬IsSendQuery t)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hfail : currentKEMFailure kem onoff hDet s = false) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run
          (s, false))
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff (s, false) := by
  apply wp_le_const_of_support _
  intro z hz
  exact le_of_eq (tracked_nonSend_score_support_eq kem onoff hDet ecEk ecCt0 ecCt1
    leak t hNonSend s hs hfail z hz)

/-- If `p` satisfies `trackedInv`, then one tracked query raises the expected
`trackedFailureScore` by at most `factorCorrectnessError` for a send query and not at all for
any other query. -/
lemma tracked_score_step_le [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (p : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym) × Bool)
    (hp : trackedInv kem onoff hDet ecEk ecCt0 ecCt1 p) :
    wp
        (((trackedCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run p)
        (fun z => trackedFailureScore kem onoff z.2) ≤
      trackedFailureScore kem onoff p +
        if IsSendQuery t
        then factorCorrectnessError kem onoff
        else 0 := by
  cases hbad : p.2 with
  | true =>
      exact tracked_step_score_le_of_bad kem onoff hDet ecEk ecCt0 ecCt1 leak
        t p hbad _
  | false =>
      have hgood : reachableInv kem onoff ecEk ecCt0 ecCt1 p.1 ∧
          currentKEMFailure kem onoff hDet p.1 = false := by
        rcases hp with hpbad | hpGood
        · simp only [hbad, Bool.false_eq_true] at hpbad
        · exact hpGood
      have hpEq : p = (p.1, false) := Prod.ext rfl hbad
      rw [hpEq]
      match t with
      | OUnif n =>
          simpa only [add_apply_inl, QueryImpl.extendState_apply, Bool.false_or, bind_pure_comp,
              ExactWPMonad.wp_map, LeanOrder.bot_eq_bot, PUnit.bot_eq, IsSendQuery,
              SCKAScheme.isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, ge_iff_le] using
            tracked_nonSend_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak
              (OUnif n) (by simp only [IsSendQuery, SCKAScheme.isSendQuery, Bool.false_eq_true,
                  not_false_eq_true]) _ hgood.1 hgood.2
      | OSendA =>
          simpa only [add_apply_inl, add_apply_inr, QueryImpl.extendState_apply, Bool.false_or,
              bind_pure_comp, ExactWPMonad.wp_map, LeanOrder.bot_eq_bot, PUnit.bot_eq, IsSendQuery,
              SCKAScheme.isSendQuery, ↓reduceIte, ge_iff_le] using
            tracked_sendA_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak
              _ hgood.1 hgood.2
      | OSendB =>
          simpa only [add_apply_inl, add_apply_inr, QueryImpl.extendState_apply, Bool.false_or,
              bind_pure_comp, ExactWPMonad.wp_map, LeanOrder.bot_eq_bot, PUnit.bot_eq, IsSendQuery,
              SCKAScheme.isSendQuery, ↓reduceIte, ge_iff_le] using
            tracked_sendB_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak
              _ hgood.1 hgood.2
      | ORecvA n =>
          simpa only [add_apply_inl, add_apply_inr, QueryImpl.extendState_apply, Bool.false_or,
              bind_pure_comp, ExactWPMonad.wp_map, LeanOrder.bot_eq_bot, PUnit.bot_eq, IsSendQuery,
              SCKAScheme.isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, ge_iff_le] using
            tracked_nonSend_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak
              (ORecvA n) (by simp only [IsSendQuery, SCKAScheme.isSendQuery, Bool.false_eq_true,
                  not_false_eq_true]) _ hgood.1 hgood.2
      | ORecvB n =>
          simpa only [add_apply_inr, QueryImpl.extendState_apply, Bool.false_or, bind_pure_comp,
              ExactWPMonad.wp_map, LeanOrder.bot_eq_bot, PUnit.bot_eq, IsSendQuery,
              SCKAScheme.isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, ge_iff_le] using
            tracked_nonSend_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak
              (ORecvB n) (by simp only [IsSendQuery, SCKAScheme.isSendQuery, Bool.false_eq_true,
                  not_false_eq_true]) _ hgood.1 hgood.2

end Reduction.Internal

end oppUniKemCKA
