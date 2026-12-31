/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.SPQR.Correctness.Transfer

/-! # Blueprint appendix: Potentials and Transfer -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "Appendix: Potentials and Transfer" =>
%%%
file := "Appendix-Potentials-and-Transfer"
%%%

This appendix states two general methods that bound the probability that a stateful oracle game
ends in a bad state. The Lean proofs of the correctness theorems of the SCKA schemes use them.

A _stateful oracle game_ consists of a set of states, an initial distribution on states, an
oracle implementation that answers each query and updates the state, a set of bad states, and a
set of counted queries. An adversary interacts with the oracles, starting from an initial state.
A state is _reachable_ if it is an initial state, or a possible result of one query from a
reachable state.

:::group "potentials_transfer"
Potentials and transfer.
:::

:::defTitle "potential_bound" "Bound from a potential"
:::

::::theorem "potential_bound" (parent := "potentials_transfer") (lean := "OracleComp.PotentialBound, OracleComp.PotentialBound.probEvent_bad_le")
Let $`G` be a stateful oracle game and $`\varepsilon\ge 0`. Let $`V` be a function from states to
$`[0,\infty]`, the _potential_, such that:

- $`V(s)=0` for every initial state $`s`;
- $`V(s)\ge 1` for every bad state $`s`;
- from every reachable state $`s`, the expected potential after the query $`t` is at most
  $`V(s)+\varepsilon` if $`t` is counted, and at most $`V(s)` otherwise.

Then for every adversary $`\mathcal A` making at most $`q` counted queries, the final state of
$`G` with $`\mathcal A` is bad with probability at most $`q\varepsilon`.

:::leanPillCaption "Potential bound"
:::

```anchor OracleComp_PotentialBound (project := ".") (module := ToVCVio.OracleComp.SimSemantics.StateT.PotentialBound)
structure PotentialBound (impl : QueryImpl spec (StateT σ ProbComp)) (init : ProbComp σ)
    (bad : σ → Prop) (p : ι → Prop) [DecidablePred p] (ε : ℝ≥0∞) where
  /-- The invariant of the game. -/
  Inv : σ → Prop
  /-- The potential of a state. -/
  V : σ → ℝ≥0∞
  one_le : ∀ s, bad s → 1 ≤ V s
  init : ∀ s ∈ support init, Inv s ∧ V s = 0
  pres : QueryImpl.PreservesInv impl Inv
  step : ∀ t s, Inv s → wp ((impl t).run s) (fun z => V z.2) ≤ V s + if p t then ε else 0
```

:::leanPillCaption "Bound from a potential bound"
:::

```anchor OracleComp_PotentialBound_probEvent_bad_le (project := ".") (module := ToVCVio.OracleComp.SimSemantics.StateT.PotentialBound)
theorem PotentialBound.probEvent_bad_le (pb : PotentialBound impl init bad p ε)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q) :
    Pr{let z ← init >>= fun s => (simulateQ impl oa).run s}[bad z.2] ≤ (q : ℝ≥0∞) * ε
```
::::

:::defTitle "potential_transfer" "Transfer of a potential"
:::

::::theorem "potential_transfer" (parent := "potentials_transfer") (lean := "OracleComp.PotentialBound.probEvent_bad_le_of_transfer") (uses := "potential_bound")
Let $`G_1` and $`G_2` be stateful oracle games, and let $`V` be a potential for $`G_2` with error
$`\varepsilon`, as in {bpref "potential_bound"}[]. Let $`f` map the queries of $`G_1` to queries
of $`G_2`, such that $`f(t)` is counted only if $`t` is counted. Let $`R` relate the states of
$`G_1` to the states of $`G_2`, such that a bad state of $`G_1` is related only to bad states of
$`G_2`. Let $`\mathsf{Inv}_1` be a predicate on the states of $`G_1` that holds at every initial
state and that every query preserves. Let $`c` count the counted queries of $`G_1`: $`c` is $`0`
at every initial state, rises by at most $`1` on a counted query, and does not rise on other
queries. Let $`B` be a budget. Assume:

- every initial state of $`G_1` is related to an initial state of $`G_2`;
- for every query $`t`, every state $`s_1` of $`G_1` that is not bad and satisfies
  $`\mathsf{Inv}_1`, while fewer than $`B` counted queries have been made ($`c(s_1)\le B`, and
  $`c(s_1)<B` if $`t` is counted), and every reachable state $`s_2` of $`G_2` related to $`s_1`,
  the query $`t` of $`G_1` from $`s_1` and the query $`f(t)` of $`G_2` from $`s_2` have a
  coupling under which the next states are related or the next state of $`G_2` is bad.

Then for every adversary $`\mathcal A` of $`G_1` making at most $`q\le B` counted queries in
every execution, the final state of $`G_1` with $`\mathcal A` is bad with probability at most
$`q\varepsilon`.

:::leanPillCaption "Transfer theorem"
:::

```anchor OracleComp_PotentialBound_probEvent_bad_le_of_transfer (project := ".") (module := ToVCVio.OracleComp.SimSemantics.StateT.PotentialTransfer)
theorem probEvent_bad_le_of_transfer (f : ι₁ → ι₂) (hf : ∀ t, p₂ (f t) → p₁ t)
    (R : σ₁ → σ₂ → Prop) (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂)
    (Inv₁ : σ₁ → Prop) (c : σ₁ → ℕ) (B : ℕ)
    (hinit : ∀ s₁ ∈ support init₁, Inv₁ s₁ ∧ c s₁ = 0 ∧ ∃ s₂ ∈ support init₂, R s₁ s₂)
    (hpres : QueryImpl.PreservesInv impl₁ Inv₁)
    (hc : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), c z.2 ≤ c s + if p₁ t then 1 else 0)
    (hstep : ∀ t s₁ s₂, ¬ bad₁ s₁ → Inv₁ s₁ → c s₁ ≤ B → (p₁ t → c s₁ < B) →
      R s₁ s₂ → pb.Inv s₂ →
        RelTriple ((impl₁ t).run s₁) ((impl₂ (f t)).run s₂)
          (fun z₁ z₂ => R z₁.2 z₂.2 ∨ bad₂ z₂.2))
    (oa : OracleComp spec₁ α) (q : ℕ) (hq : oa.IsQueryBoundP p₁ q) (hqB : q ≤ B) :
    Pr{let z ← init₁ >>= fun s => (simulateQ impl₁ oa).run s}[bad₁ z.2] ≤ (q : ℝ≥0∞) * ε
```
::::

:::defTitle "spqr_correctness_transfer" "Example: transfer of SPQR correctness"
:::

::::corollary "spqr_correctness_transfer" (parent := "potentials_transfer") (lean := "SCKAScheme.GameRel, SCKAScheme.SendRel, SCKAScheme.RecvRel, SCKAScheme.BudgetedTransferObligations, SCKAScheme.correctness_error_le_of_budgeted_transfer, SPQR.correctness_error_le_of_budgeted_transfer") (uses := "potential_transfer, spqr_protocol_correctness, scka_correctness, scka_oracles")
Let $`\Pi` be the {bpref "spqr_chunked_scheme"}[SPQR protocol] with sound stream decoders, and
let $`\varepsilon` be the correctness error of its KEM, as in
{bpref "spqr_protocol_correctness"}[]. Let $`\Pi_1` be an SCKA scheme with the same epoch keys as
$`\Pi`. Let $`R_\A` and $`R_\B` relate the party states of $`\Pi_1` and $`\Pi`, and $`R_M` their
messages. Two game states are _related_ if their party states are related, the messages they
record at each index are related and have the same sending epoch, and their key tables, send
counters, current epochs and correctness flags are equal. Let $`\mathsf{Inv}_1` be a predicate on
the game states of $`\Pi_1` and let $`B` be a send budget. Assume:

- every initial game state of $`\Pi_1` satisfies $`\mathsf{Inv}_1`, and its party states are
  related to those of an initial game state of $`\Pi`;
- every oracle of $`\Ocor` for $`\Pi_1` preserves $`\mathsf{Inv}_1`;
- from related game states $`s_1`, $`s_2` with $`s_1.\mathsf{correct}=\mathsf{true}` and
  $`\mathsf{Inv}_1(s_1)`: if $`n_\A+n_\B<B`, the sends of each party in the two schemes have a
  coupling under which both refuse, or both succeed with equal key outputs, related messages,
  equal sending epochs and related states; if $`n_\A+n_\B\le B`, for the messages that $`s_1`
  and $`s_2` record at the same index, either the receive of $`\Pi` refuses, or both receives
  accept with equal key outputs, equal receiving epochs and related states. A key output is
  either no key or an epoch with its key.

Then for every {bpref "scka_correctness"}[SCKA correctness] adversary $`\mathcal A` making at
most $`q<B` sends in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi_1}(\mathcal A)=1\bigr]\le q\varepsilon.`

:::leanPillCaption "Obligations"
:::

```anchor BudgetedTransferObligations (project := ".") (module := SecureMessaging.SCKA.Correctness.Transfer)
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
```

:::leanPillCaption "Transfer of SPQR correctness"
:::

```anchor SPQR_correctness_error_le_of_budgeted_transfer (project := ".") (module := SecureMessaging.SCKA.SPQR.Correctness.Transfer)
theorem correctness_error_le_of_budgeted_transfer
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    {IK₁ StA₁ StB₁ Rho₁ Rand₁ : Type}
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ P.EpochKey Rho₁ Rand₁)
    (Inv₁ : SCKAScheme.GameState StA₁ StB₁ P.EpochKey Rho₁ → Prop)
    (RA : StA₁ → Chunked.PartyState P AuthState → Prop)
    (RB : StB₁ → Chunked.PartyState P AuthState → Prop)
    (RM : Rho₁ → Chunked.Message P.Sym → Prop) (budget : ℕ)
    (hob : SCKAScheme.BudgetedTransferObligations S₁ (scheme P auth sampleInitKey)
      (fun _ => True) Inv₁ RA RB RM budget)
    (adv : SCKAScheme.SCKACorrectnessAdversary Rho₁) (q : ℕ)
    (hq : SCKAScheme.SendQueryBound adv q) (hqB : q < budget) :
    1 - Pr{let x ← SCKAScheme.correctnessExp S₁ adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
```
::::

{blueprint_graph}

{blueprint_summary}
