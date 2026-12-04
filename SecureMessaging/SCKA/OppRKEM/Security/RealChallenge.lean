/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.GameKeys

/-!
# Selecting the real challenge from the completed tape

On an agreeing tape, an eligible real challenge at epoch `t` returns precisely `tapeKey tape t`.
Supplying this key in advance therefore preserves the adversary's output distribution. The
random branch instead supplies an independent uniform key, using the pre-sampling theorem.
Challenge modes outside the tape's positive epoch interval have no effect, because neither
party can have a session key there.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- A stored key at a selected epoch equals every supplied value of that tape entry. -/
theorem KeysInTape.key_eq {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    {t : ℕ} {key k : K} (ht : tapeKey tape t = some key)
    (hk : s.keyA t = some k ∨ s.keyB t = some k) : k = key := by
  have h : tapeKey tape t = some k := hk.elim (hs.1 t k) (hs.2 t k)
  exact Option.some.inj (h.symm.trans ht)

/-- Neither party has a session key outside the positive epoch interval of its tape. -/
theorem KeysInTape.unavailable {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    {t : ℕ} (ht : ¬(0 < t ∧ t ≤ tape.rounds.length)) :
    s.keyA t = none ∧ s.keyB t = none := by
  constructor
  · cases hk : s.keyA t with
    | none => rfl
    | some k => exact (ht (tapeKey_some_bounds tape (hs.1 t k hk))).elim
  · cases hk : s.keyB t with
    | none => rfl
    | some k => exact (ht (tapeKey_some_bounds tape (hs.2 t k hk))).elim

/-- Real challenges return the supplied tape key whenever the challenge is eligible. -/
theorem oracleChall_real_tapeKey [SampleableType K]
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (t : ℕ) (key : K) (ht : tapeKey tape t = some key) :
    (oracleChall false _ _ _ _ t).run s = pure (fixedChallengeReply key t s) := by
  by_cases he : eligibleChallenge s t
  · have hc := he.1
    cases hA : s.keyA t with
    | none =>
      cases hB : s.keyB t with
      | none => simp [eligibleChallenge, hA, hB] at he
      | some k =>
        have hk := hs.key_eq ht (Or.inr hB)
        subst k
        simp [oracleChall, hA, hB, hc, fixedChallengeReply_accepted key t s he]
    | some k =>
      have hk := hs.key_eq ht (Or.inl hA)
      subst k
      simp [oracleChall, hA, hc, fixedChallengeReply_accepted key t s he]
  · rw [oracleChall_ineligible false t s he, fixedChallengeReply_refused key t s he]

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Supplying the real tape key gives the same response and successor state as the real
selected challenge, while leaving every other epoch's challenge mode unchanged. -/
theorem fixedTarget_query_eq_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tapeKey tape t = some key) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : KeysInTape tape z.1) :
    (fixedTargetImpl leak hDet ecEk ecCt mode t key query).run z =
      (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t false) query).run z := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · by_cases he : e = t
    · subst e
      rw [recordedMode_challenge_run]
      simp only [Function.update_self]
      rw [oracleChall_real_tapeKey tape z.1 hz t key ht, map_pure]
      simp [fixedTargetImpl, StateT.run, fixedTargetReply]
    · simp only [fixedTargetImpl, he, ite_false, recordedModeImpl, challengeBit,
        Function.update_of_ne he]
  · rfl
  · rfl

/-- Supplying the selected tape key before adaptive execution is identical to the real-target
recorded game on every agreeing tape satisfying key provenance. -/
theorem fixedTarget_run_eq_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (ht : tapeKey tape t = some key)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    (simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run' z =
      (simulateQ (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t false))
        adv).run' z := by
  apply run'_simulateQ_eq_of_query_map_eq_inv' _ _ (TapeKeyInv tape) id _ _ adv z hz
  · exact fixedTarget_preserves_keys leak hDet ecEk ecCt mode t key tape ha
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      fixedTarget_query_eq_real leak hDet ecEk ecCt mode t key tape ht query z hz.2

/-- Adaptive recorded execution with a supplied key for the selected epoch's challenge. -/
def fixedTargetTapeRun {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  (simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run' (recordedTapeState tape)

/-- The real-target game selects its challenge key from the initialized tape. -/
theorem fixedTargetTapeRun_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (ht : tapeKey tape t = some key) :
    fixedTargetTapeRun leak hDet ecEk ecCt mode t key adv tape =
      recordedTapeRun leak hDet ecEk ecCt (Function.update mode t false) adv tape := by
  exact fixedTarget_run_eq_real leak hDet ecEk ecCt mode t key adv tape ha ht _
    (recordedTapeState_keys tape)

/-- The random-target game supplies one independent uniform key before adaptive execution. -/
theorem fixedTargetTapeRun_random {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do
      let key ← $ᵗ K
      fixedTargetTapeRun leak hDet ecEk ecCt mode t key adv tape) =ᵈ
      recordedTapeRun leak hDet ecEk ecCt (Function.update mode t true) adv tape := by
  exact fixedTarget_presample_evalDist leak hDet ecEk ecCt mode t adv (recordedTapeState tape)

/-- Two challenge modes that agree on the tape's positive epochs answer each query identically
whenever the key tables have tape provenance. -/
theorem recordedMode_query_eq_on_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (left right : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hm : ∀ e, 0 < e → e ≤ tape.rounds.length → left e = right e)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : KeysInTape tape z.1) :
    (recordedModeImpl leak hDet ecEk ecCt left query).run z =
      (recordedModeImpl leak hDet ecEk ecCt right query).run z := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · rw [recordedMode_challenge_run, recordedMode_challenge_run]
    by_cases he : 0 < e ∧ e ≤ tape.rounds.length
    · rw [hm e he.1 he.2]
    · obtain ⟨hA, hB⟩ := hz.unavailable he
      rw [oracleChall_unavailable _ _ e hA hB, oracleChall_unavailable _ _ e hA hB]
  · rfl
  · rfl

/-- An adaptive execution on an agreeing tape is independent of challenge modes at unavailable
zero or out-of-range epochs. -/
theorem recordedTapeRun_eq_on_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (left right : ℕ → Bool) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (hm : ∀ e, 0 < e → e ≤ tape.rounds.length → left e = right e) :
    recordedTapeRun leak hDet ecEk ecCt left adv tape =
      recordedTapeRun leak hDet ecEk ecCt right adv tape := by
  apply run'_simulateQ_eq_of_query_map_eq_inv' _ _ (TapeKeyInv tape)
    id _ _ adv (recordedTapeState tape) (recordedTapeState_keys tape)
  · exact recordedMode_preserves_keys leak hDet ecEk ecCt left tape ha
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      recordedMode_query_eq_on_tape leak hDet ecEk ecCt left right tape hm query z hz.2

end oppRkemCKA.rleakSampler
