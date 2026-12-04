/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.ReplacedQueries
public import ToVCVio.OracleComp.SimSemantics.StateT.StopProjection

/-!
# Selected challenges in stopped executions

The selected real challenge may be supplied from its tape entry, and the selected random
challenge may be sampled before execution, even when a state test stops the game. Replacing
the selected stored shared key also preserves execution stopped at its first exposure.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- After acceptance of the selected challenge, supplied-key and random-target oracles remain
identical under every stopping test on game states. -/
theorem fixedTarget_stopped_eq_of_challenged {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (stop : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand → Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (ht : t ∈ z.1.challenged) :
    stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t key) stop adv z =
      stoppedRun (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true))
        stop adv z := by
  symm
  apply stoppedRun_eq_of_state_map _ _ id (fun z => t ∈ z.1.challenged) stop stop
    ?_ ?_ (fun _ _ => rfl) adv z ht
  · intro query z hz w hw
    exact (fixedTarget_epochStep leak hDet ecEk ecCt mode t key query z w hw).challenged_mono hz
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      (fixedTarget_query_eq_of_challenged leak hDet ecEk ecCt mode t key query z hz).symm

/-- A uniform selected challenge may be pre-sampled even when any fixed state test can stop
execution. The same sample is used only if that challenge is accepted. -/
theorem fixedTarget_stopped_presample {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (stop : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand → Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (do
      let key ← $ᵗ K
      stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t key) stop adv z) =ᵈ
      stoppedRun (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true))
        stop adv z := by
  induction adv using OracleComp.inductionOn generalizing z with
  | pure a =>
    simp only [stoppedRun_pure]
    simpa using EvalDistEq.map_const ($ᵗ K : ProbComp K) a
  | query_bind query cont ih =>
    simp only [stoppedRun_query_bind]
    by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
    · subst query
      have hfixed (key : K) :
          (fixedTargetImpl leak hDet ecEk ecCt mode t key
            (.inl (.inl (.inr t)))).run z = pure (fixedTargetReply key t z) := by
        simp [fixedTargetImpl, StateT.run]
      have hrandom := recordedMode_challenge_run leak hDet ecEk ecCt
        (Function.update mode t true) t z
      simp only [Function.update_self] at hrandom
      by_cases he : eligibleChallenge z.1 t
      · rw [oracleChall_random_eligible t z.1 he] at hrandom
        simp only [Functor.map_map] at hrandom
        simp only [hfixed, pure_bind, hrandom, bind_map_left]
        refine EvalDistEq.bind_right _ fun key => ?_
        simp only [fixedTargetReply]
        by_cases hstop : stop ((fixedChallengeReply key t z.1).2, z.2) = true
        · simp only [hstop, ite_true]
          exact EvalDistEq.refl _
        · simp only [hstop]
          rw [fixedTarget_stopped_eq_of_challenged leak hDet ecEk ecCt mode t key _ stop _
            (by simp [fixedChallengeReply_accepted key t z.1 he])]
      · rw [oracleChall_ineligible true t z.1 he, map_pure] at hrandom
        simp only [hfixed, fixedTargetReply, fixedChallengeReply_refused _ _ _ he,
          pure_bind, hrandom]
        by_cases hstop : stop z = true
        · simp only [hstop, ite_true]
          simpa using EvalDistEq.map_const ($ᵗ K : ProbComp K) false
        · simp only [hstop]
          exact ih none z
    · have hf (key : K) := congrArg (fun p => p.run z)
        (fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq)
      simp only [hf]
      refine (EvalDistEq.bind_bind_swap ($ᵗ K : ProbComp K)
        ((recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true) query).run z)
        _).trans ?_
      refine EvalDistEq.bind_right _ fun w => ?_
      by_cases hstop : stop w.2 = true
      · simp only [hstop, ite_true]
        simpa using EvalDistEq.map_const ($ᵗ K : ProbComp K) false
      · simp only [hstop]
        exact ih w.1 w.2

/-- Supplying the real tape key also preserves execution stopped by any fixed state test. -/
theorem fixedTarget_stopped_eq_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) (ht : tapeKey tape t = some key)
    (stop : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand → Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t key) stop adv z =
      stoppedRun (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t false))
        stop adv z := by
  symm
  apply stoppedRun_eq_of_state_map _ _ id (TapeKeyInv tape) stop stop
    ?_ ?_ (fun _ _ => rfl) adv z hz
  · exact fixedTarget_preserves_keys leak hDet ecEk ecCt mode t key tape ha
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      (fixedTarget_query_eq_real leak hDet ecEk ecCt mode t key tape ht query z hz.2).symm

/-- A supplied-key execution stopped at the target's first exposure is independent of the
selected stored shared key. The map preserves exposure and every other game field. -/
theorem fixedTarget_stopped_replaceKeys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (replacement supplied : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t supplied)
      (fun z => decide (t ∈ z.1.exposed)) adv (replaceGameKeys t replacement z) =
      stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t supplied)
        (fun z => decide (t ∈ z.1.exposed)) adv z := by
  apply stoppedRun_eq_of_state_map _ _ (replaceGameKeys t replacement) (TapeKeyInv tape)
    _ _ ?_ ?_ (fun _ _ => rfl) adv z hz
  · exact fixedTarget_preserves_keys leak hDet ecEk ecCt mode t supplied tape ha
  · intro query z hz
    exact fixedTarget_query_replaceKeys leak hDet ecEk ecCt mode t replacement supplied
      tape ha query z hz

end oppRkemCKA.rleakSampler
