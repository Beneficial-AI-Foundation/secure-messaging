/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Correctness.Transfer
public import SecureMessaging.SCKA.Security.Hybrids
public import ToVCVio.ProgramLogic.Relational.Basic
public import ToVCVio.ProgramLogic.Relational.UntilBadTransfer

/-!
# Transfer of an SCKA security bound between schemes

Let `S₂` be an SCKA scheme with a security bound, let `S₁` be an SCKA scheme, and let `gA`, `gB`,
`gM` and `gR` map the party states, messages and coins of `S₂` to those of `S₁`. This module
bounds the security advantage of an adversary `A₁` against `S₁` by the advantage of the
translated adversary `A₂ := A₁.mapLens (securityLens gA gB gM gR)` against `S₂`, plus a bound
`δ` on the probability that the run of `A₂` clears the correctness flag of the game of `S₂`.
The bound `δ` must hold uniformly: for every initial key, every pair of possible initial party
states and both challenge bits.

`A₂` runs `A₁`, sends each query of `A₁` unchanged to the game of `S₂`, and maps each answer to an
answer of `S₁`. The two games are coupled query by query until the correctness flag of the game of
`S₂` is false. Before that, the answers are equal and the game states are related by
`SecurityGameRel`. After it, `S₁` is free. A proof for `S₂` bounds the probability of a false
flag, for example by a correctness bound. The per-query coupling is needed only from related
reachable states within a send budget, as in `BudgetedTransferObligations`, and
`relTriple_simulateQ_run_mapLens_until_bad_of_budget` extends it to the runs of an adversary with
at most `budget` sends.

The security experiment samples the initial game states, and the advantage depends on their
distribution. The initial states of the two schemes are therefore coupled, an obligation that
replaces the support condition of `BudgetedTransferObligations`.

The theorem puts no cost bound on the maps `gA`, `gB`, `gM` and `gR`. `A₂` applies them to the
answers of send, leaking-send and corruption queries. To apply a computational security bound for
`S₂` to `A₂`, count the cost of these maps in the cost of `A₂`.

## Main definitions

* `securityLens`: the lens from the security oracles of `S₁` to those of `S₂`.
* `SecurityGameRel`: `GameRel` of `SCKA.Correctness.Transfer` with equal sets of exposed and
  challenged epochs.
* `SecurityReachable`: the reachable states of the security game, for some challenge bit.
* `SecurityTransferObligations`: the obligations on the initial states, the exposure policies and
  the send, leaking-send and receive algorithms.

## Main statements

* `SecurityTransferObligations.step`: the coupling of one query.
* `SecurityTransferObligations.relTriple_securityRun`: the coupling of the two security
  experiments.
* `sckaSecAdvantage_le_of_transfer`: `AdvSec_SCKA(S₁, A₁) ≤ AdvSec_SCKA(S₂, A₂) + δ`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace SCKAScheme

variable {IK₁ StA₁ StB₁ Rho₁ Rand₁ IK₂ StA₂ StB₂ Rho₂ Rand₂ I : Type}

/-! ### The translated adversary -/

/-- The answer map of a send query: the message is mapped by `gM`. -/
def sendAnswerMap (gM : Rho₂ → Rho₁) :
    Option (ℕ × Option ℕ × Rho₂) → Option (ℕ × Option ℕ × Rho₁) :=
  Option.map fun a => (a.1, a.2.1, gM a.2.2)

/-- The answer map of a leaking send query: the message is mapped by `gM` and the coins by
`gR`. It is `sendAnswerMap` with message type `Rho × Rand`. -/
def rleakAnswerMap (gM : Rho₂ → Rho₁) (gR : Rand₂ → Rand₁) :
    Option (ℕ × Option ℕ × Rho₂ × Rand₂) → Option (ℕ × Option ℕ × Rho₁ × Rand₁) :=
  sendAnswerMap (Prod.map gM gR)

/-- The lens from the security oracles of a scheme `S₁` to those of a scheme `S₂`. It keeps each
query. It maps the messages of send answers by `gM`, the coins of leaking-send answers by `gR`,
and the party states of corruption answers by `gA` and `gB`. -/
def securityLens (gA : StA₂ → StA₁) (gB : StB₂ → StB₁) (gM : Rho₂ → Rho₁)
    (gR : Rand₂ → Rand₁) :
    PFunctor.Lens (sckaSecuritySpec StA₁ StB₁ I Rho₁ Rand₁).toPFunctor
      (sckaSecuritySpec StA₂ StB₂ I Rho₂ Rand₂).toPFunctor where
  toFunA t := t
  toFunB t := match t with
    | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.OUnif _) => id
    | sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA => sendAnswerMap gM
    | sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB => sendAnswerMap gM
    | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA _) => id
    | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB _) => id
    | sckaSecuritySpec.OSendArleak => rleakAnswerMap gM gR
    | sckaSecuritySpec.OSendBrleak => rleakAnswerMap gM gR
    | sckaSecuritySpec.OChall _ => id
    | sckaSecuritySpec.OCorruptA => Option.map gA
    | sckaSecuritySpec.OCorruptB => Option.map gB

/-- Let `A` make at most `q` send queries. Then the translated adversary `A.mapLens l` makes at
most `q` send queries, because the lens `l` keeps each query. -/
theorem SecuritySendQueryBound.mapLens {A : SCKAAdversary StA₁ StB₁ I Rho₁ Rand₁} {q : ℕ}
    (h : SecuritySendQueryBound A q) (gA : StA₂ → StA₁) (gB : StB₂ → StB₁) (gM : Rho₂ → Rho₁)
    (gR : Rand₂ → Rand₁) :
    SecuritySendQueryBound (A.mapLens (securityLens gA gB gM gR)) q :=
  IsQueryBoundP.mapLens _ h

/-! ### Related security-game states -/

/-- Let `s₁` and `s₂` be related by `GameRel`. Then they stay related when their sets of exposed
and challenged epochs are replaced. -/
theorem GameRel.setBook {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop}
    {RM : Rho₁ → Rho₂ → Prop} {s₁ : GameState StA₁ StB₁ I Rho₁}
    {s₂ : GameState StA₂ StB₂ I Rho₂} (h : GameRel RA RB RM s₁ s₂) (e₁ c₁ e₂ c₂ : Finset ℕ) :
    GameRel RA RB RM { s₁ with exposed := e₁, challenged := c₁ }
      { s₂ with exposed := e₂, challenged := c₂ } :=
  ⟨h.stA, h.stB, h.keyA, h.keyB, h.msgA, h.msgB, h.nA, h.nB, h.tcurA, h.tcurB, h.correct⟩

/-- The relation of two security-game states: `GameRel`, and equal sets of exposed and
challenged epochs. -/
structure SecurityGameRel (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop)
    (RM : Rho₁ → Rho₂ → Prop)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂) : Prop
    extends GameRel RA RB RM s₁ s₂ where
  exposed : s₂.exposed = s₁.exposed
  challenged : s₂.challenged = s₁.challenged

section Updates

variable {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop}
  {RM : Rho₁ → Rho₂ → Prop} {s₁ : GameState StA₁ StB₁ I Rho₁} {s₂ : GameState StA₂ StB₂ I Rho₂}

/-- Let the party states be related by `RA` and `RB`. Then the initial game states are
related. -/
theorem SecurityGameRel.initGameState {a₁ : StA₁} {b₁ : StB₁} {a₂ : StA₂} {b₂ : StB₂}
    (hA : RA a₁ a₂) (hB : RB b₁ b₂) :
    SecurityGameRel (I := I) RA RB RM (SCKAScheme.initGameState a₁ b₁)
      (SCKAScheme.initGameState a₂ b₂) :=
  ⟨⟨hA, hB, rfl, rfl, fun _ => .none, fun _ => .none, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Let `s₁` and `s₂` be related. Then they stay related when their sets of exposed epochs are
replaced by equal sets. -/
theorem SecurityGameRel.setExposed (h : SecurityGameRel RA RB RM s₁ s₂) {e₁ e₂ : Finset ℕ}
    (he : e₂ = e₁) :
    SecurityGameRel RA RB RM { s₁ with exposed := e₁ } { s₂ with exposed := e₂ } :=
  ⟨h.toGameRel.setBook _ s₁.challenged _ s₂.challenged, he, h.challenged⟩

/-- Let `s₁` and `s₂` be related. Then they stay related when the same epoch is added to both
sets of challenged epochs. -/
theorem SecurityGameRel.challenge (h : SecurityGameRel RA RB RM s₁ s₂) (t : ℕ) :
    SecurityGameRel RA RB RM { s₁ with challenged := insert t s₁.challenged }
      { s₂ with challenged := insert t s₂.challenged } :=
  ⟨h.toGameRel.setBook s₁.exposed _ s₂.exposed _, h.exposed, by simp only [h.challenged]⟩

variable [DecidableEq I]

/-- Let `s₁` and `s₂` be related security-game states. Let party A send in both games with the
same key output `keyOpt` and the same sending epoch `tsnd`, with messages related by `RM` and next
states related by `RA`. Then the updated game states are related. -/
theorem SecurityGameRel.sendAUpdate (h : SecurityGameRel RA RB RM s₁ s₂)
    (keyOpt : Option (ℕ × I)) {ρ₁ : Rho₁} {ρ₂ : Rho₂} (hρ : RM ρ₁ ρ₂) (tsnd : ℕ) {st₁ : StA₁}
    {st₂ : StA₂} (hst : RA st₁ st₂) :
    SecurityGameRel RA RB RM (SCKAScheme.sendAUpdate s₁ keyOpt ρ₁ tsnd st₁)
      (SCKAScheme.sendAUpdate s₂ keyOpt ρ₂ tsnd st₂) := by
  refine ⟨h.toGameRel.sendAUpdate keyOpt hρ tsnd hst, ?_, ?_⟩ <;>
    rcases keyOpt with _ | ⟨_, _⟩ <;> simp only [SCKAScheme.sendAUpdate, h.exposed, h.challenged]

/-- Let `s₁` and `s₂` be related security-game states. Let party B send in both games with the
same key output `keyOpt` and the same sending epoch `tsnd`, with messages related by `RM` and next
states related by `RB`. Then the updated game states are related. -/
theorem SecurityGameRel.sendBUpdate (h : SecurityGameRel RA RB RM s₁ s₂)
    (keyOpt : Option (ℕ × I)) {ρ₁ : Rho₁} {ρ₂ : Rho₂} (hρ : RM ρ₁ ρ₂) (tsnd : ℕ) {st₁ : StB₁}
    {st₂ : StB₂} (hst : RB st₁ st₂) :
    SecurityGameRel RA RB RM (SCKAScheme.sendBUpdate s₁ keyOpt ρ₁ tsnd st₁)
      (SCKAScheme.sendBUpdate s₂ keyOpt ρ₂ tsnd st₂) := by
  refine ⟨h.toGameRel.sendBUpdate keyOpt hρ tsnd hst, ?_, ?_⟩ <;>
    rcases keyOpt with _ | ⟨_, _⟩ <;> simp only [SCKAScheme.sendBUpdate, h.exposed, h.challenged]

/-- Let `s₁` and `s₂` be related security-game states. Let party A accept a message in both games
with the same sending epoch `tsnd`, the same key output `keyOpt` and the same receiving epoch
`trcv`, with next states related by `RA`. Then the updated game states are related. -/
theorem SecurityGameRel.recvAUpdate (h : SecurityGameRel RA RB RM s₁ s₂) (tsnd : ℕ)
    (keyOpt : Option (ℕ × I)) (trcv : ℕ) {st₁ : StA₁} {st₂ : StA₂} (hst : RA st₁ st₂) :
    SecurityGameRel RA RB RM (SCKAScheme.recvAUpdate s₁ tsnd keyOpt trcv st₁)
      (SCKAScheme.recvAUpdate s₂ tsnd keyOpt trcv st₂) := by
  refine ⟨h.toGameRel.recvAUpdate tsnd keyOpt trcv hst, ?_, ?_⟩ <;>
    rcases keyOpt with _ | ⟨_, _⟩ <;> simp only [SCKAScheme.recvAUpdate, h.exposed, h.challenged]

/-- Let `s₁` and `s₂` be related security-game states. Let party B accept a message in both games
with the same sending epoch `tsnd`, the same key output `keyOpt` and the same receiving epoch
`trcv`, with next states related by `RB`. Then the updated game states are related. -/
theorem SecurityGameRel.recvBUpdate (h : SecurityGameRel RA RB RM s₁ s₂) (tsnd : ℕ)
    (keyOpt : Option (ℕ × I)) (trcv : ℕ) {st₁ : StB₁} {st₂ : StB₂} (hst : RB st₁ st₂) :
    SecurityGameRel RA RB RM (SCKAScheme.recvBUpdate s₁ tsnd keyOpt trcv st₁)
      (SCKAScheme.recvBUpdate s₂ tsnd keyOpt trcv st₂) := by
  refine ⟨h.toGameRel.recvBUpdate tsnd keyOpt trcv hst, ?_, ?_⟩ <;>
    rcases keyOpt with _ | ⟨_, _⟩ <;> simp only [SCKAScheme.recvBUpdate, h.exposed, h.challenged]

end Updates

/-! ### The correctness flag and the send count -/

section Monotone

variable {IK StA StB Rho Rand : Type} [SampleableType I] [DecidableEq I] (b : Bool)
  (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand)
  (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)

/-- Let `s` be a security-game state with a false correctness flag. Then every state that a query
of the security game can reach from `s` also has a false correctness flag. -/
theorem sckaSecurityImpl_preserves_correct_eq_false :
    QueryImpl.PreservesInv (sckaSecurityImpl b vulnA vulnB scka)
      (fun s : GameState StA StB I Rho => s.correct = false) := by
  rw [sckaSecurityImpl_eq_securityImplOf]
  refine securityImplOf_preservesInv _ _ _ _ _ _
    (sckaCorrectnessImpl_preserves_correct_eq_false scka) ?_ ?_
    (oracleChall_preservesInv b _ fun _ _ h => h)
    (oracleCorruptA_preservesInv _ _ fun _ _ h => h)
    (oracleCorruptB_preservesInv _ _ fun _ _ h => h)
  · rintro ⟨⟩ s hs z hz
    rcases oracleSendArleak_run_cases scka vulnA.rleak s z hz with
      rfl | ⟨_ | ⟨_, _⟩, _, _, _, _, -, -, h⟩
    · exact hs
    all_goals rw [h]; simp only [sendAUpdate, hs, Bool.false_and]
  · rintro ⟨⟩ s hs z hz
    rcases oracleSendBrleak_run_cases scka vulnB.rleak s z hz with
      rfl | ⟨_ | ⟨_, _⟩, _, _, _, _, -, -, h⟩
    · exact hs
    all_goals rw [h]; simp only [sendBUpdate, hs, Bool.false_and]

/-- Let `z` be a possible result of the query `t` from `s` in the security game. Then
`z.2.nA + z.2.nB ≤ s.nA + s.nB + 1` if `t` is a send query, and `z.2.nA + z.2.nB ≤ s.nA + s.nB`
otherwise. -/
theorem sckaSecurityImpl_sends_step (t : (sckaSecuritySpec StA StB I Rho Rand).Domain)
    (s : GameState StA StB I Rho)
    (z : (sckaSecuritySpec StA StB I Rho Rand).Range t × GameState StA StB I Rho)
    (hz : z ∈ support ((sckaSecurityImpl b vulnA vulnB scka t).run s)) :
    z.2.nA + z.2.nB ≤ s.nA + s.nB + if sckaSecuritySpec.isSendQuery t then 1 else 0 :=
  securityImplOf_sends_step _ _ _ _ _ (correctnessImpl_sends_step scka)
    (challOf_recordsChallenges fun _ => b) t s z
    (by rwa [sckaSecurityImpl_eq_securityImplOf] at hz)

end Monotone

/-! ### The obligations -/

/-- The relation of two leaking-send results: both refuse, or both succeed with equal key
outputs, messages related by `RM`, equal sending epochs, next states related by `R`, and coins
`r₁ = gR r₂`. It is `SendRel` with state type `St × Rand`. -/
def SendRleakRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (gR : Rand₂ → Rand₁) :
    Option (Option (ℕ × I) × Rho₁ × ℕ × St₁ × Rand₁) →
      Option (Option (ℕ × I) × Rho₂ × ℕ × St₂ × Rand₂) → Prop :=
  SendRel (fun (x : St₁ × Rand₁) (y : St₂ × Rand₂) => R x.1 y.1 ∧ x.2 = gR y.2) RM

/-- The states of the security game of `S` that are reachable from an initial state of `S` for
some challenge bit. -/
abbrev SecurityReachable {IK StA StB Rho Rand : Type} [SampleableType I] [DecidableEq I]
    (S : SCKAScheme ProbComp IK StA StB I Rho Rand) (vulnA : VulnerableEpochs StA Rand)
    (vulnB : VulnerableEpochs StB Rand) (s : GameState StA StB I Rho) : Prop :=
  ∃ b, (sckaSecurityImpl b vulnA vulnB S).Reachable (initDist S) s

/-- The obligations that relate the security games of `S₁` and `S₂`, for the party-state
relations `RA`, `RB`, the message relation `RM`, the answer maps `gA`, `gB`, `gM`, `gR` of
`securityLens`, and a send budget:

* `RA`, `RB` and `RM` are contained in the graphs of `gA`, `gB` and `gM`;
* the exposure policies agree on related party states, with coins related by `gR`;
* the initial distributions are coupled with related party states;
* from related reachable game states where the flag of `S₁` is true and `nA + nB < budget`, the
  sends and the leaking sends of the two schemes are coupled;
* from related reachable game states where the flag of `S₁` is true and `nA + nB ≤ budget`, the
  receives of two messages related by `RM` and recorded at the same index with the same sending
  epoch satisfy `RecvRel`.

The budget conditions are those of `BudgetedTransferObligations`. Unlike there, the initial
states are coupled, not only related: the advantage depends on the distribution of the initial
states, not only on the possible ones. -/
-- ANCHOR: SecurityTransferObligations
structure SecurityTransferObligations [SampleableType I] [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (vulnA₁ : VulnerableEpochs StA₁ Rand₁) (vulnB₁ : VulnerableEpochs StB₁ Rand₁)
    (vulnA₂ : VulnerableEpochs StA₂ Rand₂) (vulnB₂ : VulnerableEpochs StB₂ Rand₂)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (gA : StA₂ → StA₁) (gB : StB₂ → StB₁) (gM : Rho₂ → Rho₁) (gR : Rand₂ → Rand₁)
    (budget : ℕ) : Prop where
  graphA : ∀ a₁ a₂, RA a₁ a₂ → a₁ = gA a₂
  graphB : ∀ b₁ b₂, RB b₁ b₂ → b₁ = gB b₂
  graphM : ∀ ρ₁ ρ₂, RM ρ₁ ρ₂ → ρ₁ = gM ρ₂
  corruptA : ∀ a₁ a₂, RA a₁ a₂ → vulnA₁.corrupt a₁ = vulnA₂.corrupt a₂
  corruptB : ∀ b₁ b₂, RB b₁ b₂ → vulnB₁.corrupt b₁ = vulnB₂.corrupt b₂
  rleakA : ∀ a₁ a₂ r, RA a₁ a₂ → vulnA₁.rleak a₁ (gR r) = vulnA₂.rleak a₂ r
  rleakB : ∀ b₁ b₂ r, RB b₁ b₂ → vulnB₁.rleak b₁ (gR r) = vulnB₂.rleak b₂ r
  init : RelTriple (initDist S₁) (initDist S₂)
    (fun s₁ s₂ => RA s₁.stA s₂.stA ∧ RB s₁.stB s₂.stB)
  sendA : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB < budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB < budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  sendArleak : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB < budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        RelTriple (S₁.sendArleak s₁.stA) (S₂.sendArleak s₂.stA) (SendRleakRel RA RM gR)
  sendBrleak : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB < budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        RelTriple (S₁.sendBrleak s₁.stB) (S₂.sendBrleak s₂.stB) (SendRleakRel RB RM gR)
  recvA : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB ≤ budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
          RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → SecurityReachable S₁ vulnA₁ vulnB₁ s₁ → s₁.nA + s₁.nB ≤ budget →
      SecurityGameRel RA RB RM s₁ s₂ → SecurityReachable S₂ vulnA₂ vulnB₂ s₂ →
        s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
          RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
-- ANCHOR_END: SecurityTransferObligations

/-! ### One query of the two games -/

section Step

variable [SampleableType I] [DecidableEq I]
  {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
  {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
  {vulnA₁ : VulnerableEpochs StA₁ Rand₁} {vulnB₁ : VulnerableEpochs StB₁ Rand₁}
  {vulnA₂ : VulnerableEpochs StA₂ Rand₂} {vulnB₂ : VulnerableEpochs StB₂ Rand₂}
  {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop}
  {gA : StA₂ → StA₁} {gB : StB₂ → StB₁} {gM : Rho₂ → Rho₁} {gR : Rand₂ → Rand₁} {budget : ℕ}

/-- Let `s₁` and `s₂` be related reachable game states with `s₁.correct = true` and
`s₁.nA + s₁.nB ≤ budget`, and with `s₁.nA + s₁.nB < budget` if `t` is a send query. Then the
query `t` in the game of `S₁` from `s₁` and the query `t` in the game of `S₂` from `s₂`, with its
answer mapped by `securityLens`, are coupled such that the next state of the second game has
`correct = false`, or the answers are equal and the next states are related. -/
theorem SecurityTransferObligations.step
    (hob : SecurityTransferObligations S₁ S₂ vulnA₁ vulnB₁ vulnA₂ vulnB₂ RA RB RM
      gA gB gM gR budget)
    (b : Bool) (t : (sckaSecuritySpec StA₁ StB₁ I Rho₁ Rand₁).Domain)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (h : SecurityGameRel RA RB RM s₁ s₂) (hc : s₁.correct = true)
    (hr₁ : SecurityReachable S₁ vulnA₁ vulnB₁ s₁) (hr₂ : SecurityReachable S₂ vulnA₂ vulnB₂ s₂)
    (hn : s₁.nA + s₁.nB ≤ budget)
    (hlt : sckaSecuritySpec.isSendQuery t = true → s₁.nA + s₁.nB < budget) :
    RelTriple ((sckaSecurityImpl b vulnA₁ vulnB₁ S₁ t).run s₁)
      (((sckaSecurityImpl b vulnA₂ vulnB₂ S₂).comapLens (securityLens gA gB gM gR) t).run s₂)
      (fun z₁ z₂ => z₂.2.correct = false ∨ (z₁.1 = z₂.1 ∧ SecurityGameRel RA RB RM z₁.2 z₂.2))
    := by
  refine relTriple_post_mono (R := fun z₁ z₂ => z₂.2.correct = false ∨
    (z₂.1 = z₁.1 ∧ SecurityGameRel RA RB RM z₁.2 z₂.2)) ?_
    fun _ _ hz => hz.imp_right fun ⟨heq, hR⟩ => ⟨heq.symm, hR⟩
  rw [QueryImpl.comapLens_apply, StateT.run_map]
  rcases t with (((((((((n | u) | u) | n) | n) | u) | u) | t) | u) | u)
  · -- uniform randomness
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl, securityLens]
    rw [oracleUnif_run_eq, oracleUnif_run_eq, Functor.map_map]
    exact relTriple_map (relTriple_post_mono (relTriple_refl _) fun x y hxy =>
      Or.inr ⟨hxy.symm, h⟩)
  · -- send of A
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleSendA_run_eq, oracleSendA_run_eq, Functor.map_map]
    refine relTriple_map (relTriple_post_mono (hob.sendA s₁ s₂ hc hr₁ (hlt rfl) h hr₂) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂⟩) hr <;> simp only [SendRel] at hr
    · exact Or.inr ⟨rfl, h⟩
    · obtain ⟨rfl, hρ, rfl, hst⟩ := hr
      refine Or.inr ⟨?_, h.sendAUpdate _ hρ _ hst⟩
      simp only [sendAnswerMap, Option.map_some, hob.graphM _ _ hρ]
  · -- send of B
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleSendB_run_eq, oracleSendB_run_eq, Functor.map_map]
    refine relTriple_map (relTriple_post_mono (hob.sendB s₁ s₂ hc hr₁ (hlt rfl) h hr₂) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂⟩) hr <;> simp only [SendRel] at hr
    · exact Or.inr ⟨rfl, h⟩
    · obtain ⟨rfl, hρ, rfl, hst⟩ := hr
      refine Or.inr ⟨?_, h.sendBUpdate _ hρ _ hst⟩
      simp only [sendAnswerMap, Option.map_some, hob.graphM _ _ hρ]
  · -- receive of A
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    have hm := h.msgB n
    rcases h₁ : s₁.msgB n with _ | ⟨ρ₁, tsnd⟩ <;> rcases h₂ : s₂.msgB n with _ | ⟨ρ₂, tsnd₂⟩ <;>
      rw [h₁, h₂] at hm <;> cases hm
    · rw [oracleRecvA_run_eq_of_none S₁ s₁ h₁, oracleRecvA_run_eq_of_none S₂ s₂ h₂, map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    · rename_i hm
      obtain ⟨hρ, rfl⟩ := hm
      have hr := hob.recvA s₁ s₂ n _ ρ₁ ρ₂ hc hr₁ hn h hr₂ h₁ h₂ hρ
      rcases hr₂ : S₂.recvA s₂.stA ρ₂ with _ | ⟨k₂, t₂, st₂⟩
      · rw [oracleRecvA_run_eq_of_refuse S₂ s₂ h₂ hr₂, map_pure]
        exact relTriple_post_mono (relTriple_prod (P := fun _ => True)
          (Q := fun z => z.2.correct = false) (fun _ _ => trivial)
          fun z hz => by rw [(mem_support_pure_iff _ _).1 hz]) fun _ _ hz => Or.inl hz.2
      · rcases hr₁ : S₁.recvA s₁.stA ρ₁ with _ | ⟨k₁, t₁, st₁⟩ <;>
          rw [hr₁, hr₂] at hr <;> simp only [RecvRel] at hr
        obtain ⟨rfl, rfl, hst⟩ := hr
        rw [oracleRecvA_run_eq_of_accept S₁ s₁ h₁ hr₁, oracleRecvA_run_eq_of_accept S₂ s₂ h₂ hr₂,
          map_pure]
        exact relTriple_pure_pure (Or.inr ⟨rfl, h.recvAUpdate _ _ _ hst⟩)
  · -- receive of B
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    have hm := h.msgA n
    rcases h₁ : s₁.msgA n with _ | ⟨ρ₁, tsnd⟩ <;> rcases h₂ : s₂.msgA n with _ | ⟨ρ₂, tsnd₂⟩ <;>
      rw [h₁, h₂] at hm <;> cases hm
    · rw [oracleRecvB_run_eq_of_none S₁ s₁ h₁, oracleRecvB_run_eq_of_none S₂ s₂ h₂, map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    · rename_i hm
      obtain ⟨hρ, rfl⟩ := hm
      have hr := hob.recvB s₁ s₂ n _ ρ₁ ρ₂ hc hr₁ hn h hr₂ h₁ h₂ hρ
      rcases hr₂ : S₂.recvB s₂.stB ρ₂ with _ | ⟨k₂, t₂, st₂⟩
      · rw [oracleRecvB_run_eq_of_refuse S₂ s₂ h₂ hr₂, map_pure]
        exact relTriple_post_mono (relTriple_prod (P := fun _ => True)
          (Q := fun z => z.2.correct = false) (fun _ _ => trivial)
          fun z hz => by rw [(mem_support_pure_iff _ _).1 hz]) fun _ _ hz => Or.inl hz.2
      · rcases hr₁ : S₁.recvB s₁.stB ρ₁ with _ | ⟨k₁, t₁, st₁⟩ <;>
          rw [hr₁, hr₂] at hr <;> simp only [RecvRel] at hr
        obtain ⟨rfl, rfl, hst⟩ := hr
        rw [oracleRecvB_run_eq_of_accept S₁ s₁ h₁ hr₁, oracleRecvB_run_eq_of_accept S₂ s₂ h₂ hr₂,
          map_pure]
        exact relTriple_pure_pure (Or.inr ⟨rfl, h.recvBUpdate _ _ _ hst⟩)
  · -- leaking send of A
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleSendArleak_run_eq, oracleSendArleak_run_eq, Functor.map_map]
    refine relTriple_map (relTriple_post_mono (hob.sendArleak s₁ s₂ hc hr₁ (hlt rfl) h hr₂) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁, r₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂, r₂⟩) hr <;>
      simp only [SendRleakRel, SendRel] at hr
    · exact Or.inr ⟨rfl, h⟩
    · obtain ⟨rfl, hρ, rfl, hst, rfl⟩ := hr
      have hE := hob.rleakA _ _ r₂ h.stA
      dsimp only
      rw [hE, h.challenged]
      split_ifs
      · exact Or.inr ⟨rfl, h⟩
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [rleakAnswerMap, sendAnswerMap, Option.map_some, Prod.map_apply,
            hob.graphM _ _ hρ]
        · exact (h.sendAUpdate _ hρ _ hst).setExposed (by rw [h.exposed])
  · -- leaking send of B
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleSendBrleak_run_eq, oracleSendBrleak_run_eq, Functor.map_map]
    refine relTriple_map (relTriple_post_mono (hob.sendBrleak s₁ s₂ hc hr₁ (hlt rfl) h hr₂) ?_)
    rintro (_ | ⟨k₁, ρ₁, t₁, st₁, r₁⟩) (_ | ⟨k₂, ρ₂, t₂, st₂, r₂⟩) hr <;>
      simp only [SendRleakRel, SendRel] at hr
    · exact Or.inr ⟨rfl, h⟩
    · obtain ⟨rfl, hρ, rfl, hst, rfl⟩ := hr
      have hE := hob.rleakB _ _ r₂ h.stB
      dsimp only
      rw [hE, h.challenged]
      split_ifs
      · exact Or.inr ⟨rfl, h⟩
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [rleakAnswerMap, sendAnswerMap, Option.map_some, Prod.map_apply,
            hob.graphM _ _ hρ]
        · exact (h.sendBUpdate _ hρ _ hst).setExposed (by rw [h.exposed])
  · -- challenge
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleChall_run_eq_oracleChallWith, oracleChall_run_eq_oracleChallWith]
    by_cases hrej : t ∈ s₁.exposed ∨ t ∈ s₁.challenged
    · rw [oracleChallWith_rejected _ s₁ t hrej,
        oracleChallWith_rejected _ s₂ t (by rwa [h.exposed, h.challenged]), map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    have hrej₂ : ¬(t ∈ s₂.exposed ∨ t ∈ s₂.challenged) := by rwa [h.exposed, h.challenged]
    have hkey : ∀ k, (s₁.keyA t = some k ∨ (s₁.keyA t = none ∧ s₁.keyB t = some k)) →
        RelTriple ((oracleChallWith (fun _ k => if b then ($ᵗ I : ProbComp I) else pure k)
            StA₁ StB₁ Rho₁ t).run s₁)
          ((fun p => (p.1, p.2)) <$> (oracleChallWith
            (fun _ k => if b then ($ᵗ I : ProbComp I) else pure k) StA₂ StB₂ Rho₂ t).run s₂)
          (fun z₁ z₂ => z₂.2.correct = false ∨
            (z₂.1 = z₁.1 ∧ SecurityGameRel RA RB RM z₁.2 z₂.2)) := by
      intro k hk
      rw [oracleChallWith_eligible _ s₁ t hrej k hk,
        oracleChallWith_eligible _ s₂ t hrej₂ k (by rwa [h.keyA, h.keyB]), map_bind]
      refine relTriple_bind (relTriple_refl _) fun x y hxy => ?_
      rw [map_pure]
      exact relTriple_pure_pure (Or.inr ⟨by rw [hxy], h.challenge t⟩)
    rcases hA : s₁.keyA t with _ | k
    · rcases hB : s₁.keyB t with _ | k
      · rw [oracleChallWith_unavailable _ s₁ t hA hB,
          oracleChallWith_unavailable _ s₂ t (by rwa [h.keyA]) (by rwa [h.keyB]), map_pure]
        exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
      · exact hkey k (Or.inr ⟨hA, hB⟩)
    · exact hkey k (Or.inl hA)
  · -- corruption of A
    simp only [sckaSecurityImpl, sckaCorrectnessImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, securityLens]
    rw [oracleCorruptA_run, oracleCorruptA_run, ← hob.corruptA _ _ h.stA]
    by_cases hv : vulnA₁.corrupt s₁.stA ∩ s₁.challenged ≠ ∅
    · have hv₂ : vulnA₁.corrupt s₁.stA ∩ s₂.challenged ≠ ∅ := by rwa [h.challenged]
      simp only [ne_eq, hv, hv₂, not_false_eq_true, ↓reduceIte, map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    · have hv₂ : ¬vulnA₁.corrupt s₁.stA ∩ s₂.challenged ≠ ∅ := by rwa [h.challenged]
      simp only [hv, hv₂, ↓reduceIte, map_pure]
      refine relTriple_pure_pure (Or.inr ⟨?_, ?_⟩)
      · simp only [Option.map_some, ← hob.graphA _ _ h.stA]
      · exact h.setExposed (by rw [h.exposed])
  · -- corruption of B
    simp only [sckaSecurityImpl, QueryImpl.add_apply_inr, securityLens]
    rw [oracleCorruptB_run, oracleCorruptB_run, ← hob.corruptB _ _ h.stB]
    by_cases hv : vulnB₁.corrupt s₁.stB ∩ s₁.challenged ≠ ∅
    · have hv₂ : vulnB₁.corrupt s₁.stB ∩ s₂.challenged ≠ ∅ := by rwa [h.challenged]
      simp only [ne_eq, hv, hv₂, not_false_eq_true, ↓reduceIte, map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    · have hv₂ : ¬vulnB₁.corrupt s₁.stB ∩ s₂.challenged ≠ ∅ := by rwa [h.challenged]
      simp only [hv, hv₂, ↓reduceIte, map_pure]
      refine relTriple_pure_pure (Or.inr ⟨?_, ?_⟩)
      · simp only [Option.map_some, ← hob.graphB _ _ h.stB]
      · exact h.setExposed (by rw [h.exposed])

end Step

/-! ### Runs of the two games -/

section Runs

variable [SampleableType I] [DecidableEq I]
  {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
  {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
  {vulnA₁ : VulnerableEpochs StA₁ Rand₁} {vulnB₁ : VulnerableEpochs StB₁ Rand₁}
  {vulnA₂ : VulnerableEpochs StA₂ Rand₂} {vulnB₂ : VulnerableEpochs StB₂ Rand₂}
  {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop}
  {gA : StA₂ → StA₁} {gB : StB₂ → StB₁} {gM : Rho₂ → Rho₁} {gR : Rand₂ → Rand₁} {budget : ℕ}

/-- Let `A₁` be an adversary against `S₁` with at most `q` send queries, let `b` be a challenge
bit, and let `s₁` and `s₂` be related game states, reachable with the bit `b`, with
`s₁.nA + s₁.nB + q ≤ budget`. Then the run of `A₁` in the game of `S₁` from `s₁` and the run of
the translated adversary in the game of `S₂` from `s₂` are coupled such that the final state of
the second has `correct = false`, or the guesses are equal and the final states are related. -/
theorem SecurityTransferObligations.relTriple_run
    (hob : SecurityTransferObligations S₁ S₂ vulnA₁ vulnB₁ vulnA₂ vulnB₂ RA RB RM
      gA gB gM gR budget)
    (b : Bool) (A₁ : SCKAAdversary StA₁ StB₁ I Rho₁ Rand₁) (q : ℕ)
    (hq : SecuritySendQueryBound A₁ q)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (h : SecurityGameRel RA RB RM s₁ s₂)
    (hr₁ : (sckaSecurityImpl b vulnA₁ vulnB₁ S₁).Reachable (initDist S₁) s₁)
    (hr₂ : (sckaSecurityImpl b vulnA₂ vulnB₂ S₂).Reachable (initDist S₂) s₂)
    (hn : s₁.nA + s₁.nB + q ≤ budget) :
    RelTriple ((simulateQ (sckaSecurityImpl b vulnA₁ vulnB₁ S₁) A₁).run s₁)
      ((simulateQ (sckaSecurityImpl b vulnA₂ vulnB₂ S₂)
        (A₁.mapLens (securityLens gA gB gM gR))).run s₂)
      (fun z₁ z₂ => z₂.2.correct = false ∨
        (z₁.1 = z₂.1 ∧ SecurityGameRel RA RB RM z₁.2 z₂.2)) :=
  relTriple_simulateQ_run_mapLens_until_bad_of_budget (sckaSecurityImpl b vulnA₁ vulnB₁ S₁)
    (initDist S₁) (sckaSecurityImpl b vulnA₂ vulnB₂ S₂) (initDist S₂)
    (securityLens gA gB gM gR) (SecurityGameRel RA RB RM) (fun s => s.correct = false)
    (fun t => sckaSecuritySpec.isSendQuery t = true) (fun s => s.nA + s.nB) budget
    (sckaSecurityImpl_sends_step b vulnA₁ vulnB₁ S₁)
    (sckaSecurityImpl_preserves_correct_eq_false b vulnA₂ vulnB₂ S₂)
    (fun t s₁ s₂ hr₁ hn hlt h hr₂ hb =>
      hob.step b t s₁ s₂ h (by rw [← h.correct]; simpa only [Bool.not_eq_false] using hb)
        ⟨b, hr₁⟩ ⟨b, hr₂⟩ hn hlt)
    A₁ q hq s₁ s₂ hr₁ hr₂ h hn

/-- Let `scka` be an SCKA scheme. Then `securityRun` first samples the initial game state from
`initDist scka`, then the challenge bit, then runs the adversary. -/
theorem securityRun_eq_initDist_bind {IK StA StB Rho Rand : Type}
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    securityRun scka adversary vulnA vulnB = (initDist scka >>= fun s₀ => do
      let b ← $ᵗ Bool
      let z ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run s₀
      return (b, z)) := by
  simp only [securityRun, initDist, bind_assoc, pure_bind]

/-- Let `hob` be transfer obligations for `S₁` and `S₂`, and let `A₁` be an adversary against `S₁`
with at most `q ≤ budget` send queries. Then the security experiments of `S₁` with `A₁` and of
`S₂` with the translated adversary are coupled such that the final state of the second has
`correct = false`, or the challenge bits, the guesses and the correctness flags are equal. -/
theorem SecurityTransferObligations.relTriple_securityRun
    (hob : SecurityTransferObligations S₁ S₂ vulnA₁ vulnB₁ vulnA₂ vulnB₂ RA RB RM
      gA gB gM gR budget)
    (A₁ : SCKAAdversary StA₁ StB₁ I Rho₁ Rand₁) (q : ℕ) (hq : SecuritySendQueryBound A₁ q)
    (hqB : q ≤ budget) :
    RelTriple (securityRun S₁ A₁ vulnA₁ vulnB₁)
      (securityRun S₂ (A₁.mapLens (securityLens gA gB gM gR)) vulnA₂ vulnB₂)
      (fun r₁ r₂ => r₂.2.2.correct = false ∨
        (r₁.1, r₁.2.1, r₁.2.2.correct) = (r₂.1, r₂.2.1, r₂.2.2.correct)) := by
  rw [securityRun_eq_initDist_bind, securityRun_eq_initDist_bind]
  refine relTriple_bind (relTriple_and_support hob.init) ?_
  rintro s₁ s₂ ⟨hs₁, hs₂, hA, hB⟩
  have hr₁ := fun b => QueryImpl.Reachable.init (impl := sckaSecurityImpl b vulnA₁ vulnB₁ S₁) hs₁
  have hr₂ := fun b => QueryImpl.Reachable.init (impl := sckaSecurityImpl b vulnA₂ vulnB₂ S₂) hs₂
  obtain ⟨_, _, a₁, _, b₁, _, rfl⟩ := (mem_support_initDist S₁).1 hs₁
  obtain ⟨_, _, a₂, _, b₂, _, rfl⟩ := (mem_support_initDist S₂).1 hs₂
  refine relTriple_bind (relTriple_refl _) ?_
  rintro b _ rfl
  refine relTriple_bind (hob.relTriple_run b A₁ q hq _ _ (SecurityGameRel.initGameState hA hB)
    (hr₁ b) (hr₂ b) (by simpa only [initGameState, add_zero, zero_add] using hqB))
    fun z₁ z₂ hz => relTriple_pure_pure ?_
  rcases hz with hz | ⟨heq, hR⟩
  · exact Or.inl hz
  · exact Or.inr (by rw [heq, hR.correct])

end Runs

/-! ### The transfer theorem -/

section Transfer

variable [SampleableType I] [DecidableEq I]

/-- Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type that meet
`SecurityTransferObligations` with the answer maps `gA`, `gB`, `gM`, `gR` and the send budget
`budget`. Let `A₁` be an adversary against `S₁` with at most `q ≤ budget` send queries, and let
`A₂ := A₁.mapLens (securityLens gA gB gM gR)` be the translated adversary against `S₂`. Assume
that for every initial key, all possible initial party states of `S₂`, and every challenge bit,
the run of `A₂` in the security game of `S₂` ends with `correct = false` with probability at most
`δ < ∞`. Then `AdvSec_SCKA(S₁, A₁) ≤ AdvSec_SCKA(S₂, A₂) + δ`. -/
-- ANCHOR: sckaSecAdvantage_le_of_transfer
theorem sckaSecAdvantage_le_of_transfer
    {S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁}
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂}
    {vulnA₁ : VulnerableEpochs StA₁ Rand₁} {vulnB₁ : VulnerableEpochs StB₁ Rand₁}
    {vulnA₂ : VulnerableEpochs StA₂ Rand₂} {vulnB₂ : VulnerableEpochs StB₂ Rand₂}
    {RA : StA₁ → StA₂ → Prop} {RB : StB₁ → StB₂ → Prop} {RM : Rho₁ → Rho₂ → Prop}
    {gA : StA₂ → StA₁} {gB : StB₂ → StB₁} {gM : Rho₂ → Rho₁} {gR : Rand₂ → Rand₁} {budget : ℕ}
    (hob : SecurityTransferObligations S₁ S₂ vulnA₁ vulnB₁ vulnA₂ vulnB₂ RA RB RM
      gA gB gM gR budget)
    (A₁ : SCKAAdversary StA₁ StB₁ I Rho₁ Rand₁) (q : ℕ) (hq : SecuritySendQueryBound A₁ q)
    (hqB : q ≤ budget) {δ : ℝ≥0∞} (hδ : δ ≠ ∞)
    (hbad : ∀ ik, ∀ stA ∈ support (S₂.initA ik), ∀ stB ∈ support (S₂.initB ik), ∀ b,
      Pr{let z ← (simulateQ (sckaSecurityImpl b vulnA₂ vulnB₂ S₂)
          (A₁.mapLens (securityLens gA gB gM gR))).run
          (initGameState stA stB)}[z.2.correct = false] ≤ δ) :
    sckaSecAdvantage S₁ A₁ vulnA₁ vulnB₁ ≤
      sckaSecAdvantage S₂ (A₁.mapLens (securityLens gA gB gM gR)) vulnA₂ vulnB₂ + δ.toReal
-- ANCHOR_END: sckaSecAdvantage_le_of_transfer
    := by
  set A₂ := A₁.mapLens (securityLens gA gB gM gR)
  have hC := hob.relTriple_securityRun A₁ q hq hqB
  -- The experiment outputs `true` if the guess equals the bit or the flag is false.
  let E : Bool × Bool × Bool → Prop := fun x => (x.1 == x.2.1 || !x.2.2) = true
  have hP₁ : Pr{let x ← securityExp S₁ A₁ vulnA₁ vulnB₁}[x = true] =
      Pr{let r ← securityRun S₁ A₁ vulnA₁ vulnB₁}[E (r.1, r.2.1, r.2.2.correct)] := by
    rw [securityExp_eq_map_securityRun, prEvent_map]
  have hP₂ : Pr{let x ← securityExp S₂ A₂ vulnA₂ vulnB₂}[x = true] =
      Pr{let r ← securityRun S₂ A₂ vulnA₂ vulnB₂}[E (r.1, r.2.1, r.2.2.correct)] := by
    rw [securityExp_eq_map_securityRun, prEvent_map]
  have hB : Pr{let r ← securityRun S₂ A₂ vulnA₂ vulnB₂}[r.2.2.correct = false] ≤ δ :=
    prEvent_securityRun_le S₂ A₂ vulnA₂ vulnB₂ (fun s => s.correct = false) hbad
  have h₁ := (prEvent_le_add_prEvent_bad_of_relTriple hC E).trans (add_le_add le_rfl hB)
  have h₂ := (prEvent_right_le_add_prEvent_bad_of_relTriple hC E).trans (add_le_add le_rfl hB)
  -- Real arithmetic.
  have hle₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, hδ⟩) h₁
  have hle₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, hδ⟩) h₂
  rw [ENNReal.toReal_add (prEvent_ne_top _) hδ] at hle₁ hle₂
  unfold sckaSecAdvantage
  rw [hP₁, hP₂]
  set x₁ := (Pr{let r ← securityRun S₁ A₁ vulnA₁ vulnB₁}[E (r.1, r.2.1, r.2.2.correct)]).toReal
  set x₂ := (Pr{let r ← securityRun S₂ A₂ vulnA₂ vulnB₂}[E (r.1, r.2.1, r.2.2.correct)]).toReal
  have h3 := abs_sub_le x₁ x₂ (1 / 2)
  have h4 : |x₁ - x₂| ≤ δ.toReal := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  linarith

end Transfer

end SCKAScheme
