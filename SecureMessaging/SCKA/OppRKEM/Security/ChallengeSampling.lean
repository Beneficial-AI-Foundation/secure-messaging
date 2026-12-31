/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Stopping
public import ToVCVio.OracleComp.SimSemantics.StateT.StopProjection

/-!
# Sampling the challenge key in advance

At the target epoch `t`, `fixedTargetImpl` answers an eligible challenge with a supplied key.
All other queries follow the recorded game. Each epoch admits at most one successful challenge.

For a random challenge at `t`, drawing the uniform key before execution preserves the
distribution of the adversary's guess, including when a state predicate stops the game
(`fixedTarget_stopped_presample`, `fixedTarget_presample_evalDist`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- A challenge is eligible when its epoch is unexposed, unchallenged, and has a recorded key. -/
def eligibleChallenge (s : ProtocolGameState Par EK DK CT K Sym) (t : ℕ) : Prop :=
  ¬(t ∈ s.exposed ∨ t ∈ s.challenged) ∧
    ((s.keyA t).isSome ∨ (s.keyB t).isSome)

instance (s : ProtocolGameState Par EK DK CT K Sym) (t : ℕ) :
    Decidable (eligibleChallenge s t) := inferInstanceAs (Decidable (_ ∧ _))

/-- A deterministic challenge response using a supplied key, with the original eligibility
test and challenge-set update. -/
def fixedChallengeReply (key : K)
    (t : ℕ) (s : ProtocolGameState Par EK DK CT K Sym) :
    Option K × ProtocolGameState Par EK DK CT K Sym :=
  if eligibleChallenge s t then (some key, { s with challenged := insert t s.challenged })
  else (none, s)

/-- A refused fixed-key challenge returns no key and preserves the protocol state. -/
theorem fixedChallengeReply_refused (key : K) (t : ℕ)
    (s : ProtocolGameState Par EK DK CT K Sym) (h : ¬eligibleChallenge s t) :
    fixedChallengeReply key t s = (none, s) := ite_eq_right h

/-- An accepted fixed-key challenge returns the supplied key and records the target epoch. -/
theorem fixedChallengeReply_accepted (key : K) (t : ℕ)
    (s : ProtocolGameState Par EK DK CT K Sym) (h : eligibleChallenge s t) :
    fixedChallengeReply key t s =
      (some key, { s with challenged := insert t s.challenged }) := ite_eq_left h

/-- A fixed-key challenge obeys the same exposure/challenge discipline as an ordinary one. -/
theorem fixedChallengeReply_epochStep (key : K) (t : ℕ)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    EpochStep (epochSets s) (epochSets (fixedChallengeReply key t s).2) := by
  by_cases h : eligibleChallenge s t
  · rw [fixedChallengeReply_accepted key t s h]
    exact EpochStep.challenge _ _ t (fun he => h.1 (Or.inl he))
  · rw [fixedChallengeReply_refused key t s h]
    exact .refl _

/-- An eligible random challenge samples a uniform key and otherwise performs exactly the
fixed-key response operation. -/
theorem oracleChall_random_eligible [SampleableType K] (t : ℕ)
    (s : ProtocolGameState Par EK DK CT K Sym) (h : eligibleChallenge s t) :
    (oracleChall true _ _ _ _ t).run s =
      (fun key => fixedChallengeReply key t s) <$> ($ᵗ K : ProbComp K) := by
  rcases h with ⟨hc, hk⟩
  cases hA : s.keyA t <;> cases hB : s.keyB t <;>
    simp_all [oracleChall, fixedChallengeReply, eligibleChallenge]

/-- An ineligible challenge is refused for either challenge bit. -/
theorem oracleChall_ineligible [SampleableType K] (b : Bool) (t : ℕ)
    (s : ProtocolGameState Par EK DK CT K Sym) (h : ¬eligibleChallenge s t) :
    (oracleChall b _ _ _ _ t).run s = pure (none, s) := by
  by_cases hc : t ∈ s.exposed ∨ t ∈ s.challenged
  · exact oracleChall_rejected b s t hc
  · have hk : s.keyA t = none ∧ s.keyB t = none := by
      cases hA : s.keyA t <;> cases hB : s.keyB t <;>
        simp_all [eligibleChallenge]
    exact oracleChall_unavailable b s t hk.1 hk.2

/-- A supplied-key challenge updates only the protocol bookkeeping and leaves the tape intact. -/
def fixedTargetReply (key : K) (t : ℕ)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    Option K × CompletedGameState Par EK DK CT K Sym RKey REnc :=
  let out := fixedChallengeReply key t z.1
  (out.1, (out.2, z.2))

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- The recorded game in which the selected epoch's eligible challenge returns `key`.
All other epochs use `mode`, and all non-challenge queries retain their original handlers. -/
def fixedTargetImpl
    (mode : ℕ → Bool) (t : ℕ) (key : K) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  .mk fun
  | .inl (.inl (.inr e)) =>
      if e = t then fun z => pure (fixedTargetReply key t z)
      else recordedModeImpl leak hDet ecEk ecCt mode (.inl (.inl (.inr e)))
  | query => recordedModeImpl leak hDet ecEk ecCt mode query

/-- Every supplied-key query preserves the exposure/challenge discipline. -/
theorem fixedTarget_epochStep
    (mode : ℕ → Bool) (t : ℕ) (key : K) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (w : (securitySpec leak Sym).Range query ×
      CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((fixedTargetImpl leak hDet ecEk ecCt mode t key query).run z)) :
    EpochStep (epochSets z.1) (epochSets w.2.1) := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;>
      exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw
  · exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw
  · exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw
  · by_cases he : e = t
    · subst e
      simp only [fixedTargetImpl, QueryImpl.mk_apply, ite_true, StateT.run,
        mem_support_pure_iff] at hw
      subst w
      exact fixedChallengeReply_epochStep key t z.1
    · simp only [fixedTargetImpl, he, ite_false] at hw
      exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw
  · exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw
  · exact recordedMode_epochStep leak hDet ecEk ecCt mode _ z w hw

/-- At a query other than the target challenge, a supplied-key oracle is independent of that
key and agrees with the mode making the target challenge random. -/
theorem fixedTarget_query_eq_of_ne
    (mode : ℕ → Bool) (t : ℕ) (key : K) (query : (securitySpec leak Sym).Domain)
    (hne : query ≠ Sum.inl (Sum.inl (Sum.inr t))) :
    fixedTargetImpl leak hDet ecEk ecCt mode t key query =
      recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true) query := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · have he : e ≠ t := fun h => hne (h ▸ rfl)
    simp only [fixedTargetImpl, he, ite_false, recordedModeImpl, challengeBit,
      Function.update_of_ne he]
  · rfl
  · rfl

/-- After the selected epoch has been challenged, its supplied key is irrelevant to every
query, and the oracle agrees with the random-target game. -/
theorem fixedTarget_query_eq_of_challenged
    (mode : ℕ → Bool) (t : ℕ) (key : K) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (ht : t ∈ z.1.challenged) :
    (fixedTargetImpl leak hDet ecEk ecCt mode t key query).run z =
      (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true) query).run z := by
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    rw [recordedMode_challenge_run, oracleChall_rejected _ _ _ (Or.inr ht)]
    have hn : ¬eligibleChallenge z.1 t := fun h => h.1 (Or.inr ht)
    simp [fixedTargetImpl, fixedTargetReply, fixedChallengeReply, hn, StateT.run]
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq]

/-! ## Sampling before the first query -/

/-- After acceptance of the selected challenge, supplied-key and random-target oracles remain
identical under every stopping test on game states. -/
theorem fixedTarget_stopped_eq_of_challenged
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

/-- For any stopping test, drawing the uniform challenge key for `t` before the execution
preserves the output distribution. The oracle uses the key only if it accepts the challenge. -/
theorem fixedTarget_stopped_presample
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

/-- The same sampling identity for an execution without a stopping test. -/
theorem fixedTarget_presample_evalDist
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (do
      let key ← $ᵗ K
      (simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run' z) =ᵈ
      (simulateQ
        (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true)) adv).run' z := by
  simpa only [stoppedRun_false] using
    fixedTarget_stopped_presample leak hDet ecEk ecCt mode t adv (fun _ => false) z

/-- The selected challenge key may be sampled before randomized initialization, independently
of the initial protocol state and primitive tape, without changing the output distribution. -/
theorem fixedTarget_presample_init
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (sample : ProbComp (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)) :
    (do
      let key ← $ᵗ K
      let z ← sample
      (simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run' z) =ᵈ
    (do
      let z ← sample
      (simulateQ
        (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t true)) adv).run' z) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ K : ProbComp K) sample _).trans ?_
  refine EvalDistEq.bind_right _ fun z => ?_
  exact fixedTarget_presample_evalDist leak hDet ecEk ecCt mode t adv z

end oppRkemCKA.rleakSampler
