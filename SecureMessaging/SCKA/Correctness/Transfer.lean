/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Correctness
public import ToVCVio.ProgramLogic.Relational.Basic

/-!
# Transfer of a potential bound between SCKA schemes

Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type `I`, and let `pb` be a potential
argument for `S₂` with error `ε` per send (`PotentialBound S₂ ε`). Let `RA` and `RB` relate the
party states of the two schemes, and `RM` their messages. This file gives conditions on `S₁`
under which `S₁` has the bound `q · ε` of `correctness_error_le_of_potential`, without a potential
argument for `S₁`.

## Main definitions

* `GameRel`: two game states with related party states and messages, and equal key tables,
  counters, epochs and correctness flags.
* `SendRel` and `RecvRel`: the relations between the results of one send and of one receive.
  `RecvRel` allows any result of `S₁` when `S₂` refuses, because the refusal clears the
  correctness flag of `S₂`.
* `BudgetedTransferObligations`: the query-by-query obligations that relate `S₁` to `S₂`, on
  states of `S₁` that satisfy an invariant `Inv₁` and whose send counters are within a budget.
* `transferPotential`: the potential of a game state of `S₁`. It is `1` if the correctness flag
  of `S₁` is false, and otherwise the infimum of `pb.V` over related game states of `S₂` that
  satisfy `pb.Inv` for some initial key, capped at `1`.

## Main results

* `correctness_error_le_of_budgeted_transfer`: under `BudgetedTransferObligations` with the
  invariant `pb.Inv` of `S₂`, if `adv` makes at most `q` send queries and `q < budget`, then
  `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`.
* `BudgetedTransferObligations.mono`: the obligations for an invariant of `S₂` imply the
  obligations for every stronger invariant. With it, obligations proved for the invariant `True`
  apply to every potential argument for `S₂`.

## Proof

`wp_simulateQ_run_le_budget` applies to the game of `S₁` with the potential `transferPotential`
and the invariant `Inv₁ s ∧ nA + nB + k ≤ q`, for `k` send queries left.

* `correctnessImpl_sends_step`: a send query raises `nA + nB` by at most one, and no other query
  raises it. With at most `q` send queries, `nA + nB < q` holds before a send and `nA + nB ≤ q`
  before every query, and `q < budget` makes the obligations apply.
* `step_relTriple_of`: from related game states where the flag of `S₁` is true, `Inv₁` and
  `pb.Inv ik₂` hold and the budget bound holds, the obligations give a coupling of one query of
  the two games such that the next states are related or the flag of `S₂` is false.
* `wp_transferPotential_le`: under that coupling, the expected `transferPotential` rises by at most
  the step bound of `pb`. The reason is `transferPotential_le`: the potential of a state of `S₁`
  is at most `pb.V s₂` for every `s₂` that satisfies `pb.Inv` and is related to it or has a false
  flag.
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
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (budget : ℕ) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      Inv₁ (initGameState stA₁ stB₁) ∧
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  pres : QueryImpl.PreservesInv (sckaCorrectnessImpl S₁) Inv₁
  sendA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
-- ANCHOR_END: BudgetedTransferObligations

/-- Let the obligations hold for an invariant `Inv₂` of `S₂`, and let `Inv₂'` imply `Inv₂`. Then
the obligations hold for `Inv₂'`. -/
theorem BudgetedTransferObligations.mono [DecidableEq I]
    {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
    {Inv₂ Inv₂' : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop}
    {Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop}
    {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop} {budget : ℕ}
    (hob : BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM budget)
    (himp : ∀ ik s, Inv₂' ik s → Inv₂ ik s) :
    BudgetedTransferObligations S₁ S₂ Inv₂' Inv₁ RA RB RM budget where
  init := hob.init
  pres := hob.pres
  sendA ik₂ s₁ s₂ hc hI hb h hinv := hob.sendA ik₂ s₁ s₂ hc hI hb h (himp _ _ hinv)
  sendB ik₂ s₁ s₂ hc hI hb h hinv := hob.sendB ik₂ s₁ s₂ hc hI hb h (himp _ _ hinv)
  recvA ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h hinv :=
    hob.recvA ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h (himp _ _ hinv)
  recvB ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h hinv :=
    hob.recvB ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hb h (himp _ _ hinv)

/-! ### The transferred potential -/

section Potential

variable [DecidableEq I] {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂} {ε : ℝ≥0∞}
  (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
  (pb : PotentialBound S₂ ε)

/-- The potential of a game state `s₁` of `S₁`: `1` if its flag is false, and otherwise the
infimum of `pb.V` over related game states of `S₂` that satisfy `pb.Inv` for some initial key,
capped at `1`. -/
-- ANCHOR: transferPotential
noncomputable def transferPotential (s₁ : GameState StA₁ StB₁ I Rho₁) : ℝ≥0∞ :=
  if s₁.correct then
    min 1 (⨅ (s₂ : GameState StA₂ StB₂ I Rho₂)
      (_ : GameRel RA RB RM s₁ s₂ ∧ ∃ ik₂, pb.Inv ik₂ s₂), pb.V s₂)
  else 1
-- ANCHOR_END: transferPotential

variable {RA RB RM pb}

theorem transferPotential_le_one (s₁ : GameState StA₁ StB₁ I Rho₁) :
    transferPotential RA RB RM pb s₁ ≤ 1 := by
  unfold transferPotential
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Let `s₂` satisfy `pb.Inv ik₂`, and let `s₂` be related to `s₁` or have a false flag. Then the
potential of `s₁` is at most `pb.V s₂`. -/
theorem transferPotential_le {s₁ : GameState StA₁ StB₁ I Rho₁} {s₂ : GameState StA₂ StB₂ I Rho₂}
    {ik₂ : IK₂} (hinv : pb.Inv ik₂ s₂) (h : GameRel RA RB RM s₁ s₂ ∨ s₂.correct = false) :
    transferPotential RA RB RM pb s₁ ≤ pb.V s₂ := by
  rcases h with h | h
  · by_cases hc : s₁.correct = true
    · unfold transferPotential
      simp only [hc, ↓reduceIte]
      exact (min_le_right _ _).trans (iInf₂_le s₂ ⟨h, ik₂, hinv⟩)
    · exact (transferPotential_le_one s₁).trans
        (pb.one_le s₂ (by rw [h.correct]; simpa only [Bool.not_eq_true] using hc))
  · exact (transferPotential_le_one s₁).trans (pb.one_le s₂ h)

end Potential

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

/-- Let `pb` be a potential argument for `S₂` with error `ε` per send, and let `s₁` be a game state
of `S₁`. Assume that if the flag of `s₁` is true, then from every related game state `s₂` that
satisfies `pb.Inv ik₂`, the query `t` is coupled such that the next states are related or the
flag of the second game is false. Then the expected `transferPotential` after `t` is at most the
`transferPotential` of `s₁` plus `ε` for a send query, and at most the `transferPotential` of `s₁`
for other queries. -/
theorem wp_transferPotential_le {ε : ℝ≥0∞} (pb : PotentialBound S₂ ε)
    (t : (sckaCorrectnessSpec Rho₁).Domain) (s₁ : GameState StA₁ StB₁ I Rho₁)
    (hstep : s₁.correct = true → ∀ ik₂ s₂, GameRel RA RB RM s₁ s₂ → pb.Inv ik₂ s₂ →
      RelTriple ((sckaCorrectnessImpl S₁ t).run s₁)
        ((sckaCorrectnessImpl S₂ (castQuery t)).run s₂)
        (fun z₁ z₂ => GameRel RA RB RM z₁.2 z₂.2 ∨ z₂.2.correct = false)) :
    wp ((sckaCorrectnessImpl S₁ t).run s₁) (fun z => transferPotential RA RB RM pb z.2) ≤
      transferPotential RA RB RM pb s₁ + if isSendQuery (Rho := Rho₁) t then ε else 0 := by
  have hle1 : wp ((sckaCorrectnessImpl S₁ t).run s₁)
      (fun z => transferPotential RA RB RM pb z.2) ≤ 1 :=
    wp_le_const_of_support _ fun z _ => transferPotential_le_one z.2
  by_cases hc : s₁.correct = true
  · have key : ∀ s₂ ik₂, GameRel RA RB RM s₁ s₂ → pb.Inv ik₂ s₂ →
        wp ((sckaCorrectnessImpl S₁ t).run s₁) (fun z => transferPotential RA RB RM pb z.2) ≤
          pb.V s₂ + if isSendQuery (Rho := Rho₁) t then ε else 0 := by
      intro s₂ ik₂ h hinv
      calc _ ≤ wp ((sckaCorrectnessImpl S₂ (castQuery t)).run s₂) (fun z => pb.V z.2) :=
            wp_le_of_relTriple (hstep hc ik₂ s₂ h hinv) fun _ _ z₂ hz₂ hr =>
              transferPotential_le (pb.pres ik₂ (castQuery t) s₂ hinv z₂ hz₂) hr
        _ ≤ pb.V s₂ + if isSendQuery (Rho := Rho₂) (castQuery t) then ε else 0 :=
            pb.step ik₂ _ s₂ hinv
        _ = _ := by rw [isSendQuery_castQuery]
    have hV : transferPotential RA RB RM pb s₁ = min 1 (⨅ (s₂ : GameState StA₂ StB₂ I Rho₂)
        (_ : GameRel RA RB RM s₁ s₂ ∧ ∃ ik₂, pb.Inv ik₂ s₂), pb.V s₂) := by
      simp only [transferPotential, hc, ↓reduceIte]
    rw [hV, ← min_add_add_right]
    refine le_min (hle1.trans le_self_add) ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun s₂ => ?_
    rw [ENNReal.iInf_add]
    exact le_iInf fun ⟨h, ik₂, hinv⟩ => key s₂ ik₂ h hinv
  · have hV : transferPotential RA RB RM pb s₁ = 1 := by
      simp only [transferPotential, hc, Bool.false_eq_true, ↓reduceIte]
    rw [hV]
    exact hle1.trans le_self_add

end Step

/-! ### The transfer theorem -/

/-- Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type, and let `pb` be a potential
argument for `S₂` with error `ε` per send. Assume that `S₁` meets the obligations
`BudgetedTransferObligations S₁ S₂ pb.Inv Inv₁ RA RB RM budget` for an invariant `Inv₁` of `S₁`,
the party-state relations `RA`, `RB` and the message relation `RM`. Let `adv` make at most `q`
send queries, with `q < budget`. Then `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. -/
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
  -- The invariant with `k` send queries left.
  let Inv : ℕ → GameState StA₁ StB₁ I Rho₁ → Prop := fun k s => Inv₁ s ∧ s.nA + s.nB + k ≤ q
  have hpres : ∀ (t : (sckaCorrectnessSpec Rho₁).Domain) k s, Inv k s →
      (isSendQuery (Rho := Rho₁) t = true → 0 < k) →
      ∀ z ∈ support ((sckaCorrectnessImpl S₁ t).run s),
        Inv (if isSendQuery (Rho := Rho₁) t = true then k - 1 else k) z.2 := by
    intro t k s ⟨hI, hk⟩ hallow z hz
    refine ⟨hob.pres t s hI z hz, ?_⟩
    have hle := correctnessImpl_sends_step S₁ t s z hz
    by_cases ht : isSendQuery (Rho := Rho₁) t = true
    · have := hallow ht
      simp only [ht, ↓reduceIte] at hle ⊢
      omega
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      omega
  have hstep : ∀ (t : (sckaCorrectnessSpec Rho₁).Domain) k s, Inv k s →
      (isSendQuery (Rho := Rho₁) t = true → 0 < k) →
      wp ((sckaCorrectnessImpl S₁ t).run s) (fun z => transferPotential RA RB RM pb z.2) ≤
        transferPotential RA RB RM pb s +
          if isSendQuery (Rho := Rho₁) t = true then ε else 0 := by
    intro t k s₁ ⟨hI, hk⟩ hallow
    refine wp_transferPotential_le pb t s₁ fun hc ik₂ s₂ h hinv => ?_
    have hbud : s₁.nA + s₁.nB ≤ budget := by omega
    exact step_relTriple_of t s₁ s₂ h
      (fun ht => hob.sendA ik₂ s₁ s₂ hc hI (by have := hallow ht; omega) h hinv)
      (fun ht => hob.sendB ik₂ s₁ s₂ hc hI (by have := hallow ht; omega) h hinv)
      (fun n tsnd ρ₁ ρ₂ => hob.recvA ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hbud h hinv)
      (fun n tsnd ρ₁ ρ₂ => hob.recvB ik₂ s₁ s₂ n tsnd ρ₁ ρ₂ hc hI hbud h hinv)
  refine correctness_error_le_of_wp_le S₁ adv _ fun ik₁ hik₁ stA₁ hA₁ stB₁ hB₁ => ?_
  obtain ⟨hI, ik₂, hik₂, stA₂, hA₂, stB₂, hB₂, hRA, hRB⟩ := hob.init ik₁ hik₁ stA₁ hA₁ stB₁ hB₁
  obtain ⟨hinv, hV0⟩ := pb.init ik₂ hik₂ stA₂ hA₂ stB₂ hB₂
  have hrel : GameRel RA RB RM (initGameState stA₁ stB₁ : GameState StA₁ StB₁ I Rho₁)
      (initGameState stA₂ stB₂) :=
    { stA := hRA, stB := hRB, msgA := fun _ => .none, msgB := fun _ => .none,
      keyA := rfl, keyB := rfl, nA := rfl, nB := rfl, tcurA := rfl, tcurB := rfl,
      correct := rfl }
  have h0 : transferPotential RA RB RM pb (initGameState stA₁ stB₁) = 0 :=
    le_antisymm ((transferPotential_le hinv (Or.inl hrel)).trans_eq hV0) zero_le
  have h := wp_simulateQ_run_le_budget (sckaCorrectnessImpl S₁) Inv
    (fun s => transferPotential RA RB RM pb s)
    (fun t => isSendQuery (Rho := Rho₁) t = true) ε hpres hstep adv q hq _
    ⟨hI, by simp only [initGameState, add_zero, zero_add, Std.le_refl]⟩
  rw [h0, zero_add] at h
  refine le_trans (wp_mono _ fun z => ?_) h
  split_ifs with hz
  · exact zero_le
  · simp only [transferPotential, hz, Bool.false_eq_true, ↓reduceIte, Std.le_refl]

end SCKAScheme
