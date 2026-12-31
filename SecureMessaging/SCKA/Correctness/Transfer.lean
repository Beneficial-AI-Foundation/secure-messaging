/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Correctness
public import ToVCVio.OracleComp.SimSemantics.StateT.PotentialTransfer

/-!
# Transfer of a potential bound between SCKA schemes

Let `S₁` and `S₂` be SCKA schemes, and let `pb` be a potential bound for `S₂` with error `ε` per
send (`PotentialBound S₂ ε`). This module gives conditions on `S₁` under which `S₁` has the bound
`q · ε` of `correctness_error_le_of_potential`, without a potential bound for `S₁`.

* `correctness_error_le_of_coupling`. Let `R` relate the game states of the two schemes, such
  that related states have the same correctness flag and every possible initial game state of
  `S₁` is related to a possible initial game state of `S₂`. Assume that, from related reachable
  game states where the flag of `S₁` is true and `nA + nB < budget`, the results of each query in
  the two games can be sampled jointly, each with its own distribution, such that the next states
  are related or the flag of `S₂` is false (a coupling, `RelTriple`). Then every adversary `adv`
  with at most `q < budget` send queries satisfies
  `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. It is a case of
  `OracleComp.PotentialBound.probEvent_bad_le_of_transfer`: the bad states are those with a false
  correctness flag, the counted queries are the send queries, and the counter is `nA + nB`.
* `correctness_error_le_of_budgeted_transfer`. For schemes with the same epoch-key type,
  `BudgetedTransferObligations` gives these conditions for the relation `GameRel RA RB RM`,
  defined from relations `RA`, `RB` on party states and `RM` on messages. The obligations bear on
  the send and receive algorithms of the two schemes (`SendRel`, `RecvRel`). `RecvRel` allows any
  result of `S₁` when `S₂` refuses a recorded message, because the refusal clears the correctness
  flag of `S₂`. By `BudgetedTransferObligations.mono`, the obligations for an invariant of `S₂`
  imply the obligations for every stronger invariant.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace SCKAScheme

variable {IK₁ StA₁ StB₁ Rho₁ Rand₁ IK₂ StA₂ StB₂ Rho₂ Rand₂ I : Type}

/-! ### Related game states and results -/

/-- The relation of two game states: party states related by `RA` and `RB`, recorded messages
related by `RM` with equal sending epochs, and equal key tables, send counters, current epochs
and correctness flags. -/
-- ANCHOR: GameRel
structure GameRel (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop)
    (RM : Rho₁ → Rho₂ → Prop)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂) : Prop where
  stA : RA s₁.stA s₂.stA
  stB : RB s₁.stB s₂.stB
  keyA : s₂.keyA = s₁.keyA
  keyB : s₂.keyB = s₁.keyB
  msgA : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2) (s₁.msgA n) (s₂.msgA n)
  msgB : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2) (s₁.msgB n) (s₂.msgB n)
  nA : s₂.nA = s₁.nA
  nB : s₂.nB = s₁.nB
  tcurA : s₂.tcurA = s₁.tcurA
  tcurB : s₂.tcurB = s₁.tcurB
  correct : s₂.correct = s₁.correct
-- ANCHOR_END: GameRel

/-- The relation of two send results: both refuse, or both succeed with equal key outputs, related
messages, equal sending epochs and related next states. A key output is either no key or an
epoch with its key. -/
-- ANCHOR: SendRel
def SendRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) :
    Option (Option (ℕ × I) × Rho₁ × ℕ × St₁) → Option (Option (ℕ × I) × Rho₂ × ℕ × St₂) → Prop
  | none, none => True
  | some (k₁, ρ₁, t₁, st₁), some (k₂, ρ₂, t₂, st₂) =>
      k₂ = k₁ ∧ RM ρ₁ ρ₂ ∧ t₂ = t₁ ∧ R st₁ st₂
  | _, _ => False
-- ANCHOR_END: SendRel

/-- The relation of two receive results: the second receive refuses, or both accept with equal key
outputs, equal receiving epochs and related next states. -/
-- ANCHOR: RecvRel
def RecvRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) :
    Option (Option (ℕ × I) × ℕ × St₁) → Option (Option (ℕ × I) × ℕ × St₂) → Prop
  | _, none => True
  | some (k₁, t₁, st₁), some (k₂, t₂, st₂) => k₂ = k₁ ∧ t₂ = t₁ ∧ R st₁ st₂
  | none, some _ => False
-- ANCHOR_END: RecvRel

section Updates

variable [DecidableEq I] {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop}
  {RM : Rho₁ → Rho₂ → Prop} {s₁ : GameState StA₁ StB₁ I Rho₁} {s₂ : GameState StA₂ StB₂ I Rho₂}

theorem GameRel.sendAUpdate (h : GameRel RA RB RM s₁ s₂) (keyOpt : Option (ℕ × I))
    {ρ₁ : Rho₁} {ρ₂ : Rho₂} (hρ : RM ρ₁ ρ₂) (tsnd : ℕ) {st₁ : StA₁} {st₂ : StA₂}
    (hst : RA st₁ st₂) :
    GameRel RA RB RM (SCKAScheme.sendAUpdate s₁ keyOpt ρ₁ tsnd st₁)
      (SCKAScheme.sendAUpdate s₂ keyOpt ρ₂ tsnd st₂) := by
  have hmsg : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2)
      (Function.update s₁.msgA (s₁.nA + 1) (some (ρ₁, tsnd)) n)
      (Function.update s₂.msgA (s₂.nA + 1) (some (ρ₂, tsnd)) n) := by
    intro n
    rw [h.nA]
    by_cases hn : n = s₁.nA + 1
    · subst hn; simp only [Function.update_self]; exact .some ⟨hρ, rfl⟩
    · simp only [Function.update_of_ne hn]; exact h.msgA n
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    exact { stA := hst, stB := h.stB, msgA := hmsg, msgB := h.msgB,
            keyA := by simp only [SCKAScheme.sendAUpdate, h.keyA],
            keyB := by simp only [SCKAScheme.sendAUpdate, h.keyB],
            nA := by simp only [SCKAScheme.sendAUpdate, h.nA],
            nB := by simp only [SCKAScheme.sendAUpdate, h.nB],
            tcurA := by simp only [SCKAScheme.sendAUpdate],
            tcurB := by simp only [SCKAScheme.sendAUpdate, h.tcurB],
            correct := by simp only [SCKAScheme.sendAUpdate, h.keyA, h.keyB, h.correct, h.tcurA] }

theorem GameRel.sendBUpdate (h : GameRel RA RB RM s₁ s₂) (keyOpt : Option (ℕ × I))
    {ρ₁ : Rho₁} {ρ₂ : Rho₂} (hρ : RM ρ₁ ρ₂) (tsnd : ℕ) {st₁ : StB₁} {st₂ : StB₂}
    (hst : RB st₁ st₂) :
    GameRel RA RB RM (SCKAScheme.sendBUpdate s₁ keyOpt ρ₁ tsnd st₁)
      (SCKAScheme.sendBUpdate s₂ keyOpt ρ₂ tsnd st₂) := by
  have hmsg : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2)
      (Function.update s₁.msgB (s₁.nB + 1) (some (ρ₁, tsnd)) n)
      (Function.update s₂.msgB (s₂.nB + 1) (some (ρ₂, tsnd)) n) := by
    intro n
    rw [h.nB]
    by_cases hn : n = s₁.nB + 1
    · subst hn; simp only [Function.update_self]; exact .some ⟨hρ, rfl⟩
    · simp only [Function.update_of_ne hn]; exact h.msgB n
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    exact { stA := h.stA, stB := hst, msgA := h.msgA, msgB := hmsg,
            keyA := by simp only [SCKAScheme.sendBUpdate, h.keyA],
            keyB := by simp only [SCKAScheme.sendBUpdate, h.keyB],
            nA := by simp only [SCKAScheme.sendBUpdate, h.nA],
            nB := by simp only [SCKAScheme.sendBUpdate, h.nB],
            tcurA := by simp only [SCKAScheme.sendBUpdate, h.tcurA],
            tcurB := by simp only [SCKAScheme.sendBUpdate],
            correct := by simp only [SCKAScheme.sendBUpdate, h.keyA, h.keyB, h.correct, h.tcurB] }

theorem GameRel.recvAUpdate (h : GameRel RA RB RM s₁ s₂) (tsnd : ℕ) (keyOpt : Option (ℕ × I))
    (trcv : ℕ) {st₁ : StA₁} {st₂ : StA₂} (hst : RA st₁ st₂) :
    GameRel RA RB RM (SCKAScheme.recvAUpdate s₁ tsnd keyOpt trcv st₁)
      (SCKAScheme.recvAUpdate s₂ tsnd keyOpt trcv st₂) := by
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    exact { stA := hst, stB := h.stB, msgA := h.msgA, msgB := h.msgB,
            keyA := by simp only [SCKAScheme.recvAUpdate, h.keyA],
            keyB := by simp only [SCKAScheme.recvAUpdate, h.keyB],
            nA := by simp only [SCKAScheme.recvAUpdate, h.nA],
            nB := by simp only [SCKAScheme.recvAUpdate, h.nB],
            tcurA := by simp only [SCKAScheme.recvAUpdate, h.tcurA],
            tcurB := by simp only [SCKAScheme.recvAUpdate, h.tcurB],
            correct := by simp only [SCKAScheme.recvAUpdate, h.keyA, h.keyB, h.tcurA, h.correct] }

theorem GameRel.recvBUpdate (h : GameRel RA RB RM s₁ s₂) (tsnd : ℕ) (keyOpt : Option (ℕ × I))
    (trcv : ℕ) {st₁ : StB₁} {st₂ : StB₂} (hst : RB st₁ st₂) :
    GameRel RA RB RM (SCKAScheme.recvBUpdate s₁ tsnd keyOpt trcv st₁)
      (SCKAScheme.recvBUpdate s₂ tsnd keyOpt trcv st₂) := by
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    exact { stA := h.stA, stB := hst, msgA := h.msgA, msgB := h.msgB,
            keyA := by simp only [SCKAScheme.recvBUpdate, h.keyA],
            keyB := by simp only [SCKAScheme.recvBUpdate, h.keyB],
            nA := by simp only [SCKAScheme.recvBUpdate, h.nA],
            nB := by simp only [SCKAScheme.recvBUpdate, h.nB],
            tcurA := by simp only [SCKAScheme.recvBUpdate, h.tcurA],
            tcurB := by simp only [SCKAScheme.recvBUpdate, h.tcurB],
            correct := by simp only [SCKAScheme.recvBUpdate, h.keyA, h.keyB, h.tcurB, h.correct] }

end Updates

/-! ### The obligations -/

/-- The obligations that relate `S₁` to `S₂`, for an invariant `Inv₂` of `S₂`, an invariant
`Inv₁` of `S₁` and a send budget:

* every initial game state of `S₁` satisfies `Inv₁`, and its party states have a related initial
  pair of `S₂`;
* every query of `S₁` preserves `Inv₁`;
* from related game states where the flag of `S₁` is true, `Inv₁` and `Inv₂` hold and
  `nA + nB < budget`, the sends of the two schemes are coupled on `SendRel`;
* from related game states where the flag of `S₁` is true, `Inv₁` and `Inv₂` hold and
  `nA + nB ≤ budget`, the receives of two messages related by `RM` and recorded at the same index
  with the same sending epoch satisfy `RecvRel`. -/
-- ANCHOR: BudgetedTransferObligations
structure BudgetedTransferObligations [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : GameState StA₂ StB₂ I Rho₂ → Prop)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (budget : ℕ) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      Inv₁ (initGameState stA₁ stB₁) ∧
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  pres : QueryImpl.PreservesInv (sckaCorrectnessImpl S₁) Inv₁
  sendA : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ s₂ → RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ s₂ → RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ s₂ → s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ s₂ → s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
-- ANCHOR_END: BudgetedTransferObligations

/-- Let the obligations hold for an invariant `Inv₂` of `S₂`, and let `Inv₂'` imply `Inv₂`. Then
the obligations hold for `Inv₂'`. -/
theorem BudgetedTransferObligations.mono [DecidableEq I]
    {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
    {Inv₂ Inv₂' : GameState StA₂ StB₂ I Rho₂ → Prop}
    {Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop}
    {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop} {budget : ℕ}
    (hob : BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM budget)
    (himp : ∀ s, Inv₂' s → Inv₂ s) :
    BudgetedTransferObligations S₁ S₂ Inv₂' Inv₁ RA RB RM budget where
  init := hob.init
  pres := hob.pres
  sendA s₁ s₂ hc hI hb h hinv := hob.sendA s₁ s₂ hc hI hb h (himp _ hinv)
  sendB s₁ s₂ hc hI hb h hinv := hob.sendB s₁ s₂ hc hI hb h (himp _ hinv)
  recvA s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h hinv :=
    hob.recvA s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h (himp _ hinv)
  recvB s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h hinv :=
    hob.recvB s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h (himp _ hinv)

/-! ### One query of the two games -/

/-- The same query of the correctness game, for the message type of the second scheme. -/
def castQuery : (sckaCorrectnessSpec Rho₁).Domain → (sckaCorrectnessSpec Rho₂).Domain
  | sckaCorrectnessSpec.OUnif n => sckaCorrectnessSpec.OUnif n
  | sckaCorrectnessSpec.OSendA => sckaCorrectnessSpec.OSendA
  | sckaCorrectnessSpec.OSendB => sckaCorrectnessSpec.OSendB
  | sckaCorrectnessSpec.ORecvA n => sckaCorrectnessSpec.ORecvA n
  | sckaCorrectnessSpec.ORecvB n => sckaCorrectnessSpec.ORecvB n

theorem isSendQuery_castQuery (t : (sckaCorrectnessSpec Rho₁).Domain) :
    isSendQuery (Rho := Rho₂) (castQuery t) = isSendQuery (Rho := Rho₁) t := by
  rcases t with ((((n | u) | u) | n) | n) <;> rfl

section Step

variable [DecidableEq I] {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
  {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
  {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop}

/-- Let `s₁` and `s₂` be related game states. Assume:

* for a send query, the sends of both parties from `s₁` and `s₂` are coupled on `SendRel`;
* for both parties, the receives of related messages recorded at the same index with the same
  sending epoch satisfy `RecvRel`.

Then the query `t` from `s₁` and `s₂` is coupled such that the next states are related or the
correctness flag of the second game is false. -/
theorem step_relTriple_of (t : (sckaCorrectnessSpec Rho₁).Domain)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (h : GameRel RA RB RM s₁ s₂)
    (hsA : isSendQuery (Rho := Rho₁) t = true →
      RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM))
    (hsB : isSendQuery (Rho := Rho₁) t = true →
      RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM))
    (hrA : ∀ n tsnd ρ₁ ρ₂, s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) →
      RM ρ₁ ρ₂ → RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂))
    (hrB : ∀ n tsnd ρ₁ ρ₂, s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) →
      RM ρ₁ ρ₂ → RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)) :
    RelTriple ((sckaCorrectnessImpl S₁ t).run s₁)
      ((sckaCorrectnessImpl S₂ (castQuery t)).run s₂)
      (fun z₁ z₂ => GameRel RA RB RM z₁.2 z₂.2 ∨ z₂.2.correct = false) := by
  rcases t with ((((n | u) | u) | n) | n)
  · refine relTriple_post_mono
      (relTriple_prod (P := fun z => z.2 = s₁) (Q := fun z => z.2 = s₂) ?_ ?_) ?_
    · exact fun z hz => oracleUnif_preservesInv (· = s₁) n s₁ rfl z hz
    · exact fun z hz => oracleUnif_preservesInv (· = s₂) n s₂ rfl z hz
    · rintro z₁ z₂ ⟨h1, h2⟩
      exact Or.inl (h1 ▸ h2 ▸ h)
  · change RelTriple ((oracleSendA S₁ ()).run s₁) ((oracleSendA S₂ ()).run s₂) _
    rw [oracleSendA_run_eq, oracleSendA_run_eq]
    refine relTriple_map (relTriple_post_mono (hsA rfl) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂⟩) hr <;> simp only [SendRel] at hr
    · exact Or.inl h
    · obtain ⟨rfl, hρ, rfl, hst⟩ := hr
      exact Or.inl (h.sendAUpdate _ hρ _ hst)
  · change RelTriple ((oracleSendB S₁ ()).run s₁) ((oracleSendB S₂ ()).run s₂) _
    rw [oracleSendB_run_eq, oracleSendB_run_eq]
    refine relTriple_map (relTriple_post_mono (hsB rfl) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂⟩) hr <;> simp only [SendRel] at hr
    · exact Or.inl h
    · obtain ⟨rfl, hρ, rfl, hst⟩ := hr
      exact Or.inl (h.sendBUpdate _ hρ _ hst)
  · change RelTriple ((oracleRecvA S₁ n).run s₁) ((oracleRecvA S₂ n).run s₂) _
    have hm := h.msgB n
    rcases h₁ : s₁.msgB n with _ | ⟨ρ₁, tsnd⟩ <;> rcases h₂ : s₂.msgB n with _ | ⟨ρ₂, tsnd₂⟩ <;>
      rw [h₁, h₂] at hm <;> cases hm
    · rw [oracleRecvA_run_eq_of_none S₁ s₁ h₁, oracleRecvA_run_eq_of_none S₂ s₂ h₂]
      exact relTriple_pure_pure (Or.inl h)
    · rename_i hm
      obtain ⟨hρ, rfl⟩ := hm
      have hr := hrA n _ ρ₁ ρ₂ h₁ h₂ hρ
      rcases hr₂ : S₂.recvA s₂.stA ρ₂ with _ | ⟨k₂, t₂, st₂⟩
      · rw [oracleRecvA_run_eq_of_refuse S₂ s₂ h₂ hr₂]
        refine relTriple_post_mono (relTriple_prod (P := fun _ => True)
          (Q := fun z => z.2.correct = false) (fun _ _ => trivial) ?_) fun _ _ hz => Or.inr hz.2
        intro z hz
        rw [mem_support_pure_iff] at hz
        subst hz
        rfl
      · rcases hr₁ : S₁.recvA s₁.stA ρ₁ with _ | ⟨k₁, t₁, st₁⟩ <;>
          rw [hr₁, hr₂] at hr <;> simp only [RecvRel] at hr
        obtain ⟨rfl, rfl, hst⟩ := hr
        rw [oracleRecvA_run_eq_of_accept S₁ s₁ h₁ hr₁, oracleRecvA_run_eq_of_accept S₂ s₂ h₂ hr₂]
        exact relTriple_pure_pure (Or.inl (h.recvAUpdate _ _ _ hst))
  · change RelTriple ((oracleRecvB S₁ n).run s₁) ((oracleRecvB S₂ n).run s₂) _
    have hm := h.msgA n
    rcases h₁ : s₁.msgA n with _ | ⟨ρ₁, tsnd⟩ <;> rcases h₂ : s₂.msgA n with _ | ⟨ρ₂, tsnd₂⟩ <;>
      rw [h₁, h₂] at hm <;> cases hm
    · rw [oracleRecvB_run_eq_of_none S₁ s₁ h₁, oracleRecvB_run_eq_of_none S₂ s₂ h₂]
      exact relTriple_pure_pure (Or.inl h)
    · rename_i hm
      obtain ⟨hρ, rfl⟩ := hm
      have hr := hrB n _ ρ₁ ρ₂ h₁ h₂ hρ
      rcases hr₂ : S₂.recvB s₂.stB ρ₂ with _ | ⟨k₂, t₂, st₂⟩
      · rw [oracleRecvB_run_eq_of_refuse S₂ s₂ h₂ hr₂]
        refine relTriple_post_mono (relTriple_prod (P := fun _ => True)
          (Q := fun z => z.2.correct = false) (fun _ _ => trivial) ?_) fun _ _ hz => Or.inr hz.2
        intro z hz
        rw [mem_support_pure_iff] at hz
        subst hz
        rfl
      · rcases hr₁ : S₁.recvB s₁.stB ρ₁ with _ | ⟨k₁, t₁, st₁⟩ <;>
          rw [hr₁, hr₂] at hr <;> simp only [RecvRel] at hr
        obtain ⟨rfl, rfl, hst⟩ := hr
        rw [oracleRecvB_run_eq_of_accept S₁ s₁ h₁ hr₁, oracleRecvB_run_eq_of_accept S₂ s₂ h₂ hr₂]
        exact relTriple_pure_pure (Or.inl (h.recvBUpdate _ _ _ hst))

end Step

/-! ### Transfer by coupling the correctness queries -/

variable {I₁ I₂ : Type}

/-- Let `pb₂` be a potential bound for `S₂` with error `ε` per send, let `R` relate the game
states of `S₁` to the game states of `S₂`, and let `budget` be a send budget. Assume:

* game states related by `R` have the same correctness flag;
* every possible initial game state of `S₁` is related to a possible initial game state of `S₂`;
* from reachable game states `s₁` and `s₂` related by `R`, with the correctness flag of `s₁`
  true and `s₁.nA + s₁.nB < budget`, the results of the query `t` of `S₁` and of the same query
  `castQuery t` of `S₂` can be sampled jointly, each with its own distribution, such that the
  next states are related by `R` or the correctness flag of the second is false (a coupling,
  `RelTriple`).

Then every adversary `adv` with at most `q < budget` send queries satisfies
`1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. -/
-- ANCHOR: correctness_error_le_of_coupling
theorem correctness_error_le_of_coupling [DecidableEq I₁] [DecidableEq I₂]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I₁ Rho₁ Rand₁)
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I₂ Rho₂ Rand₂} {ε : ℝ≥0∞}
    (pb₂ : PotentialBound S₂ ε)
    (R : GameState StA₁ StB₁ I₁ Rho₁ → GameState StA₂ StB₂ I₂ Rho₂ → Prop) (budget : ℕ)
    (hflag : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → s₂.correct = s₁.correct)
    (hinit : ∀ s₁ ∈ support (initDist S₁), ∃ s₂ ∈ support (initDist S₂), R s₁ s₂)
    (hcouple : ∀ t s₁ s₂, Reachable S₁ s₁ → Reachable S₂ s₂ → R s₁ s₂ →
      s₁.correct = true → s₁.nA + s₁.nB < budget →
      RelTriple ((sckaCorrectnessImpl S₁ t).run s₁)
        ((sckaCorrectnessImpl S₂ (castQuery t)).run s₂)
        (fun z₁ z₂ => R z₁.2 z₂.2 ∨ z₂.2.correct = false))
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q)
    (hqB : q < budget) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
-- ANCHOR_END: correctness_error_le_of_coupling
    := by
  let pb := PotentialBound.ofReachable S₂ (ε := ε) pb₂.V
    (fun s hs => (pb₂.init s hs).2) pb₂.one_le
    (fun t s hs => pb₂.step t s (hs.invariant (fun u hu => (pb₂.init u hu).1) pb₂.pres))
  rw [← OracleComp.prEvent_eq_false_eq_one_sub, correctnessExp_eq]
  simp only [prEvent_map]
  -- Use `q` as the generic budget: even after the last send, `nA + nB ≤ q < budget`.
  refine pb.probEvent_bad_le_of_transfer (impl₁ := sckaCorrectnessImpl S₁) (init₁ := initDist S₁)
    (bad₁ := fun s => s.correct = false) (p₁ := fun t => isSendQuery (Rho := Rho₁) t = true)
    castQuery (fun t ht => (isSendQuery_castQuery t).symm.trans ht) R
    (fun _ _ h hb => (hflag h).trans hb) (Reachable S₁) (fun s => s.nA + s.nB) q ?_
    (fun t _ hs _ hz => .step hs t hz) (correctnessImpl_sends_step S₁) ?_ adv q hq le_rfl
  · intro s₁ hs₁
    refine ⟨.init hs₁, ?_, hinit s₁ hs₁⟩
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_support_initDist S₁).1 hs₁
    rfl
  · intro t s₁ s₂ hb hs₁ hn _ h hs₂
    exact hcouple t s₁ s₂ hs₁ hs₂ h (by simpa only [Bool.not_eq_false] using hb) (hn.trans_lt hqB)

/-! ### Transfer from the send and receive obligations -/

/-- Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type, and let `pb` be a potential
bound for `S₂` with error `ε` per send. Assume that `S₁` meets the obligations
`BudgetedTransferObligations S₁ S₂ pb.Inv Inv₁ RA RB RM budget` for an invariant `Inv₁` of `S₁`,
the party-state relations `RA`, `RB` and the message relation `RM`. Then every adversary `adv`
with at most `q < budget` send queries satisfies
`1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`.

The obligations give the hypotheses of `correctness_error_le_of_coupling` for the relation
`GameRel RA RB RM`. -/
-- ANCHOR: correctness_error_le_of_budgeted_transfer
theorem correctness_error_le_of_budgeted_transfer [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂} {ε : ℝ≥0∞}
    (pb : PotentialBound S₂ ε) (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) (budget : ℕ)
    (hob : BudgetedTransferObligations S₁ S₂ pb.Inv Inv₁ RA RB RM budget)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q)
    (hqB : q < budget) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
-- ANCHOR_END: correctness_error_le_of_budgeted_transfer
    := by
  have hi : ∀ s₁ ∈ support (initDist S₁), Inv₁ s₁ ∧
      ∃ s₂ ∈ support (initDist S₂), GameRel RA RB RM s₁ s₂ := by
    intro s₁ hs₁
    obtain ⟨ik, hk, a, ha, b, hb, rfl⟩ := (mem_support_initDist S₁).1 hs₁
    obtain ⟨hI, ik₂, hk₂, a₂, ha₂, b₂, hb₂, hA, hB⟩ := hob.init ik hk a ha b hb
    exact ⟨hI, initGameState a₂ b₂, (mem_support_initDist S₂).2 ⟨ik₂, hk₂, a₂, ha₂, b₂, hb₂, rfl⟩,
      { stA := hA, stB := hB, msgA := fun _ => .none, msgB := fun _ => .none,
        keyA := rfl, keyB := rfl, nA := rfl, nB := rfl, tcurA := rfl, tcurB := rfl,
        correct := rfl }⟩
  refine correctness_error_le_of_coupling S₁ pb (GameRel RA RB RM) budget
    (fun _ _ h => h.correct) (fun s hs => (hi s hs).2) ?_ adv q hq hqB
  intro t s₁ s₂ hs₁ hs₂ h hc hbudget
  have hI := hs₁.invariant (fun s hs => (hi s hs).1) hob.pres
  have hinv := hs₂.invariant (fun s hs => (pb.init s hs).1) pb.pres
  exact step_relTriple_of t s₁ s₂ h
    (fun _ => hob.sendA s₁ s₂ hc hI hbudget h hinv)
    (fun _ => hob.sendB s₁ s₂ hc hI hbudget h hinv)
    (fun n t x y => hob.recvA s₁ s₂ n t x y hc hI hbudget.le h hinv)
    (fun n t x y => hob.recvB s₁ s₂ n t x y hc hI hbudget.le h hinv)

end SCKAScheme
