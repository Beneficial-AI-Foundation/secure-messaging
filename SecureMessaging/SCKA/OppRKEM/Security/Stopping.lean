/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Challenge
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import ToVCVio.EvalDist.BoolDistAdvantage
public import ToVCVio.OracleComp.EvalDist

/-!
# Stopping at the first exposure of a challenge epoch

Fix a positive epoch `t` and two challenge modes that coincide outside `t`. The stopped
game returns `false` before delivering the first reply that exposes `t`.

Stopping and masking the decapsulation keys and coins of `t` preserve the difference in
acceptance probabilities between the two modes, even for a randomly sampled tape
(`recordedTapeRun_bind_gap_eq_masked`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

namespace Security

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- A mode-dependent challenge uses its epoch's selected bit and leaves the tape unchanged. -/
theorem recordedMode_challenge_run
    (mode : ℕ → Bool) (e : ℕ)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedModeImpl leak hDet ecEk ecCt mode (.inl (.inl (.inr e)))).run z =
      (fun w => (w.1, (w.2, z.2))) <$> (oracleChall (mode e) _ _ _ _ e).run z.1 := by
  exact recordedGame_bookkeeping_run leak hDet ecEk ecCt (mode e) (.challenge e) z

/-- All supported mode-dependent queries respect the exposure/challenge discipline. -/
theorem recordedMode_epochStep
    (mode : ℕ → Bool) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (w : (securitySpec leak Sym).Range query ×
      CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((recordedModeImpl leak hDet ecEk ecCt mode query).run z)) :
    EpochStep (epochSets z.1) (epochSets w.2.1) :=
  recordedGame_epochStep leak hDet ecEk ecCt (challengeBit mode query) query z w hw

/-- Modes differing only at an exposed target give the same query computation. -/
theorem recordedMode_query_eq_of_exposed
    (left right : ℕ → Bool) (t : ℕ) (hm : ∀ e, e ≠ t → left e = right e)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (he : t ∈ z.1.exposed) :
    (recordedModeImpl leak hDet ecEk ecCt left query).run z =
      (recordedModeImpl leak hDet ecEk ecCt right query).run z := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · by_cases het : e = t
    · subst e
      rw [recordedMode_challenge_run, recordedMode_challenge_run,
        oracleChall_rejected _ _ _ (Or.inl he),
        oracleChall_rejected _ _ _ (Or.inl he)]
    · unfold recordedModeImpl
      simp only [challengeBit, hm e het]
  · rfl
  · rfl

/-- After target exposure, every adaptive continuation has identical computation under the
two modes, because exposure is permanent and subsequent target challenges are refused. -/
theorem recordedMode_run_eq_of_exposed
    (left right : ℕ → Bool) (t : ℕ) (hm : ∀ e, e ≠ t → left e = right e)
    (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (he : t ∈ z.1.exposed) :
    (simulateQ (recordedModeImpl leak hDet ecEk ecCt left) adv).run' z =
      (simulateQ (recordedModeImpl leak hDet ecEk ecCt right) adv).run' z := by
  apply run'_simulateQ_eq_of_query_map_eq_inv'
    (recordedModeImpl leak hDet ecEk ecCt left)
    (recordedModeImpl leak hDet ecEk ecCt right)
    (fun z => t ∈ z.1.exposed) id _ _ adv z he
  · intro query z hz w hw
    exact (recordedMode_epochStep leak hDet ecEk ecCt left query z w hw).exposed_mono hz
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      recordedMode_query_eq_of_exposed leak hDet ecEk ecCt left right t hm query z hz

/-- Two modes differing at one target either answer a query identically, or both accept that
target's challenge. A rejected or unavailable challenge never creates a difference. -/
theorem recordedMode_query_eq_or_commit
    (left right : ℕ → Bool) (t : ℕ) (hm : ∀ e, e ≠ t → left e = right e)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedModeImpl leak hDet ecEk ecCt left query).run z =
      (recordedModeImpl leak hDet ecEk ecCt right query).run z ∨
      ((∀ w ∈ support ((recordedModeImpl leak hDet ecEk ecCt left query).run z),
        t ∈ w.2.1.challenged) ∧
       (∀ w ∈ support ((recordedModeImpl leak hDet ecEk ecCt right query).run z),
        t ∈ w.2.1.challenged)) := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases het : e = t
    · subst e
      by_cases hc : t ∈ z.1.exposed ∨ t ∈ z.1.challenged
      · left
        rw [recordedMode_challenge_run, recordedMode_challenge_run,
          oracleChall_rejected _ _ _ hc, oracleChall_rejected _ _ _ hc]
      · by_cases hk : z.1.keyA t = none ∧ z.1.keyB t = none
        · left
          rw [recordedMode_challenge_run, recordedMode_challenge_run,
            oracleChall_unavailable _ _ _ hk.1 hk.2,
            oracleChall_unavailable _ _ _ hk.1 hk.2]
        · right
          have hcommit (mode : ℕ → Bool) :
              ∀ w ∈ support ((recordedModeImpl leak hDet ecEk ecCt mode
                (.inl (.inl (.inr t)))).run z), t ∈ w.2.1.challenged := by
            intro w hw
            rw [recordedMode_challenge_run] at hw
            change (w : Option K × _) ∈ support
              ((fun w : Option K × ProtocolGameState Par EK DK CT K Sym =>
                (w.1, (w.2, z.2))) <$> (oracleChall (mode t) _ _ _ _ t).run z.1) at hw
            rw [support_map] at hw
            obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
            rcases oracleChall_support (mode t) z.1 t (answer, state) hs with
              ⟨_, h⟩ | ⟨_, _, h⟩
            · exact (h.elim hc hk).elim
            · dsimp only at h ⊢
              rw [h]
              exact Finset.mem_insert_self _ _
          exact ⟨hcommit left, hcommit right⟩
    · left
      unfold recordedModeImpl
      simp only [challengeBit, hm e het]
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Stopping before target exposure preserves the difference in acceptance probability for modes
only at that target. No honest-tape or correctness assumption is required. -/
theorem recordedMode_signed_gap_stopped
    (left right : ℕ → Bool) (t : ℕ) (hm : ∀ e, e ≠ t → left e = right e)
    (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hd : Disjoint z.1.exposed z.1.challenged) :
    (Pr{let x ← (simulateQ (recordedModeImpl leak hDet ecEk ecCt left)
        adv).run' z}[x = true]).toReal -
      (Pr{let x ← (simulateQ (recordedModeImpl leak hDet ecEk ecCt right)
        adv).run' z}[x = true]).toReal =
    (Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt left)
      (fun z => decide (t ∈ z.1.exposed)) adv z)}[x = true]).toReal -
      (Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt right)
        (fun z => decide (t ∈ z.1.exposed)) adv z)}[x = true]).toReal := by
  let Inv := fun z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand =>
    Disjoint z.1.exposed z.1.challenged
  have hpres (mode : ℕ → Bool) :
      QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode) Inv := by
    intro query z hz w hw
    exact (recordedMode_epochStep leak hDet ecEk ecCt mode query z w hw).disjoint hz
  have hcommit (mode : ℕ → Bool) :
      QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode)
        (fun z => t ∈ z.1.challenged ∧ Inv z) := by
    intro query z hz w hw
    exact ⟨(recordedMode_epochStep leak hDet ecEk ecCt mode query z w hw).challenged_mono hz.1,
      hpres mode query z hz.2 w hw⟩
  apply signed_gap_stoppedRun_eq _ _ Inv (fun z => t ∈ z.1.challenged ∧ Inv z)
    (fun z => decide (t ∈ z.1.exposed)) (hpres left) (hcommit left) (hcommit right) _ _ _ adv z hd
  · intro z hz
    exact decide_eq_false (fun he => Finset.disjoint_left.mp hz.2 he hz.1)
  · intro query z hz
    rcases recordedMode_query_eq_or_commit leak hDet ecEk ecCt left right t hm query z with
      h | ⟨hl, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun w hw => ⟨hl w hw, hpres left query z hz w hw⟩,
        fun w hw => ⟨hr w hw, hpres right query z hz w hw⟩⟩
  · intro z _ he adv
    rw [recordedMode_run_eq_of_exposed leak hDet ecEk ecCt left right t hm adv z
      (of_decide_eq_true he)]

/-- A selected-target hybrid gap can be observed entirely through the masked tape, with
exposing responses suppressed and randomized bootstrap initialization retained. -/
theorem recordedTapeRun_gap_eq_masked
    (left right : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (hm : ∀ e, e ≠ t → left e = right e)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (Pr{let x ← recordedTapeRun leak hDet ecEk ecCt left adv tape}[x = true]).toReal -
      (Pr{let x ← recordedTapeRun leak hDet ecEk ecCt right adv tape}[x = true]).toReal =
    (Pr{let x ← (recordedStoppedTapeRun leak hDet ecEk ecCt left t adv
      (maskTape t fill tape))}[x = true]).toReal -
      (Pr{let x ← (recordedStoppedTapeRun leak hDet ecEk ecCt right t adv
        (maskTape t fill tape))}[x = true]).toReal := by
  rw [recordedStoppedTapeRun_mask leak hDet ecEk ecCt left ht,
    recordedStoppedTapeRun_mask leak hDet ecEk ecCt right ht]
  exact recordedMode_signed_gap_stopped leak hDet ecEk ecCt left right t hm adv
    (recordedTapeState tape) (by simp [recordedTapeState, initGameState])

/-! ## Averaging over the initial tape -/

/-- Sampling initialization preserves the difference in acceptance probability when every exposing
response is suppressed and the tape is masked. Fillers may depend on the sampled tape. -/
theorem recordedTapeRun_bind_gap_eq_masked
    (left right : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (hm : ∀ e, e ≠ t → left e = right e)
    (sample : ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand))
    (fill : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand →
      MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym) :
    (Pr{let x ← sample >>= recordedTapeRun leak hDet ecEk ecCt left adv}[x = true]).toReal -
      (Pr{let x ← sample >>= recordedTapeRun leak hDet ecEk ecCt right adv}[x = true]).toReal =
    (Pr{let x ← (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt left t adv
      (maskTape t (fill tape) tape))}[x = true]).toReal -
      (Pr{let x ← (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt right t adv
        (maskTape t (fill tape) tape))}[x = true]).toReal := by
  apply OracleComp.toReal_prEvent_bind_sub_eq_of_forall
  intro tape _
  exact recordedTapeRun_gap_eq_masked leak hDet ecEk ecCt left right ht hm (fill tape) adv tape

/-- The corresponding absolute distinguishing gap is exactly the gap of the stopped masked
observations, including randomized parameters, bootstrap keys, and the full primitive chain. -/
theorem recordedTapeRun_bind_dist_eq_masked
    (left right : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (hm : ∀ e, e ≠ t → left e = right e)
    (sample : ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand))
    (fill : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand →
      MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym) :
    (sample >>= recordedTapeRun leak hDet ecEk ecCt left adv).boolDistAdvantage
      (sample >>= recordedTapeRun leak hDet ecEk ecCt right adv) =
    (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt left t adv
      (maskTape t (fill tape) tape)).boolDistAdvantage
      (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt right t adv
        (maskTape t (fill tape) tape)) := by
  exact congrArg abs
    (recordedTapeRun_bind_gap_eq_masked leak hDet ecEk ecCt left right ht hm sample fill adv)

end Security

end oppRkemCKA
