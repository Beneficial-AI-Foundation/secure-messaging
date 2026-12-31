/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.SPQR.Correctness.Transfer

/-! # Proof Appendix: Potentials and Transfer -/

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

#doc (Manual) "Potentials and Transfer" =>

:::group "potentials_transfer"
Potentials and transfer.
:::

:::defTitle "potential" "Potential"
:::

::::definition "potential" (parent := "potentials_transfer") (lean := "OracleComp.PotentialBound")
Let $`G` be a game with a stateful oracle, with state space $`S`: the initial state is sampled
from a fixed distribution, and each query samples the next state. A state is _reachable_ if it
is a possible initial state or a possible next state of a query in a reachable state. Let
$`\mathsf{Bad}` be a set of states and $`C` a set of queries.

A *potential with error $`\boldsymbol{\varepsilon\ge 0}`* for $`\mathsf{Bad}` and $`C` is a
function $`V:S\to[0,\infty]` such that:

- $`V(s)=0` for every possible initial state $`s`;
- $`V(s)\ge 1` for every $`s\in\mathsf{Bad}`;
- for every query $`t` in a reachable state $`s`, the expected value of $`V(s')` for the next
  state $`s'` is at most $`V(s)+\varepsilon` if $`t\in C`, and at most $`V(s)` otherwise.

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
::::

:::defTitle "potential_bound" "Bound from a potential"
:::

::::theorem "potential_bound" (parent := "potentials_transfer") (lean := "OracleComp.PotentialBound.probEvent_bad_le, OracleComp.wp_simulateQ_run_le") (uses := "potential")
Let $`G` be a game with a stateful oracle that has a {bpref "potential"}[potential] with error
$`\varepsilon` for a set $`\mathsf{Bad}` of states and a set $`C` of queries. For an adversary
$`\adv`, let $`G(\adv)` be the state after the last query of $`\adv`. If $`\adv` makes at most
$`q` queries in $`C`, then

$$`\Pr\bigl[G(\adv)\in\mathsf{Bad}\bigr]\le q\,\varepsilon.`

:::leanPillCaption "Probability of a bad final state"
:::

```anchor OracleComp_PotentialBound_probEvent_bad_le (project := ".") (module := ToVCVio.OracleComp.SimSemantics.StateT.PotentialBound)
theorem PotentialBound.probEvent_bad_le (pb : PotentialBound impl init bad p ε)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q) :
    Pr{let z ← init >>= fun s => (simulateQ impl oa).run s}[bad z.2] ≤ (q : ℝ≥0∞) * ε
```
::::

:::defTitle "potential_transfer" "Transfer by coupling"
:::

::::theorem "potential_transfer" (parent := "potentials_transfer") (lean := "OracleComp.PotentialBound.probEvent_bad_le_of_transfer, OracleComp.PotentialBound.transferPotential, OracleComp.PotentialBound.wp_transferPotential_le, OracleComp.wp_simulateQ_run_le_budget, OracleComp.ProgramLogic.Relational.RelTriple") (uses := "potential")
For $`i\in\{1,2\}`, let $`G_i` be a game with a stateful oracle, $`\mathsf{Bad}_i` a set of
its states and $`C_i` a set of its queries. Assume $`G_2` has a
{bpref "potential"}[potential] with error $`\varepsilon` for $`\mathsf{Bad}_2` and $`C_2`. Fix:

- a map $`f` from the queries of $`G_1` to the queries of $`G_2` such that $`f(t)\in C_2`
  implies $`t\in C_1`;
- a relation $`\sim` between the states of $`G_1` and the states of $`G_2` such that every
  possible initial state of $`G_1` is related to a possible initial state of $`G_2`, and
  $`s_1\sim s_2` with $`s_1\in\mathsf{Bad}_1` implies $`s_2\in\mathsf{Bad}_2`;
- a _counter_ $`c` from the states of $`G_1` to $`\mathbb N` that is $`0` on possible initial
  states, increases by at most $`1` in a query in $`C_1`, and does not increase in other
  queries;
- a _budget_ $`B\in\mathbb N`.

Assume that, for all reachable states $`s_1\sim s_2` with $`s_1\notin\mathsf{Bad}_1` and every
query $`t` of $`G_1` such that $`c(s_1)<B` if $`t\in C_1` and $`c(s_1)\le B` otherwise, the
next state $`s'_1` of $`t` in $`s_1` and the next state $`s'_2` of $`f(t)` in $`s_2` can be
sampled jointly, each with its own distribution, such that $`s'_1\sim s'_2` or
$`s'_2\in\mathsf{Bad}_2` with probability $`1`. Such a joint distribution is a _coupling_.

Then for every adversary $`\adv` making at most $`q\le B` queries in $`C_1`, the
{bpref "potential_bound"}[final state] $`G_1(\adv)` satisfies

$$`\Pr\bigl[G_1(\adv)\in\mathsf{Bad}_1\bigr]\le q\,\varepsilon.`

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

:::defTitle "scka_correctness_potential" "SCKA correctness from a potential"
:::

::::corollary "scka_correctness_potential" (parent := "potentials_transfer") (lean := "SCKAScheme.initDist, SCKAScheme.Reachable, SCKAScheme.PotentialBound, SCKAScheme.PotentialBound.ofReachable, SCKAScheme.PotentialBound.ofKeyed, SCKAScheme.correctness_error_le_of_potential") (uses := "potential, potential_bound, scka_correctness, scka_oracles")
The {bpref "scka_correctness"}[correctness experiment] of an SCKA scheme $`\Pi` is a game with
the stateful oracle $`\Ocor`, whose states are the {bpref "scka_oracles"}[game states]. A
*correctness potential with error $`\boldsymbol{\varepsilon}`* for $`\Pi` is a
{bpref "potential"}[potential] with error $`\varepsilon` in this game, for the set of states
with $`\mathsf{correct}=\mathsf{false}` and the set of _send queries_, to $`\OSendA` and
$`\OSendB`.

:::leanPillCaption "Potential bound for SCKA correctness"
:::

```anchor PotentialBound (project := ".") (module := SecureMessaging.SCKA.Correctness)
abbrev PotentialBound [DecidableEq I] (ε : ℝ≥0∞) :=
  OracleComp.PotentialBound (sckaCorrectnessImpl scka) (initDist scka)
    (fun s => s.correct = false) (fun t => isSendQuery (Rho := Rho) t = true) ε
```

If $`\Pi` has a correctness potential with error $`\varepsilon`, then for every adversary
$`\adv` making at most $`q` send queries,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\adv)=1\bigr]\le q\,\varepsilon.`

:::leanPillCaption "Correctness bound"
:::

```anchor correctness_error_le_of_potential (project := ".") (module := SecureMessaging.SCKA.Correctness)
theorem correctness_error_le_of_potential [DecidableEq I] {ε : ℝ≥0∞}
    (pb : PotentialBound scka ε)
    (adv : SCKACorrectnessAdversary Rho) (q : ℕ) (hq : SendQueryBound adv q) :
    1 - Pr{let x ← correctnessExp scka adv}[x = true] ≤ q * ε
```
::::

:::defTitle "scka_correctness_transfer" "Transfer of SCKA correctness"
:::

::::corollary "scka_correctness_transfer" (parent := "potentials_transfer") (lean := "SCKAScheme.correctness_error_le_of_coupling, SCKAScheme.GameRel, SCKAScheme.SendRel, SCKAScheme.RecvRel, SCKAScheme.BudgetedTransferObligations, SCKAScheme.correctness_error_le_of_budgeted_transfer, SPQR.potentialBound, SPQR.correctness_error_le_of_budgeted_transfer") (uses := "potential, potential_transfer, scka_correctness_potential, scka_correctness, scka_oracles")
Let $`\Pi_1` and $`\Pi_2` be SCKA schemes such that $`\Pi_2` has a
{bpref "scka_correctness_potential"}[correctness potential] with error $`\varepsilon`. Fix a
relation $`\sim` between the game states of $`\Pi_1` and the game states of $`\Pi_2`, and a
budget $`B\in\mathbb N`. Assume:

- $`s_1\sim s_2` implies that $`\mathsf{correct}` has the same value in $`s_1` and in $`s_2`;
- every possible initial game state of $`\Pi_1` is related to a possible initial game state of
  $`\Pi_2`;
- for all reachable game states $`s_1\sim s_2` with $`\mathsf{correct}=\mathsf{true}` and
  $`n_\A+n_\B<B` in $`s_1`, and every query $`t`, the next states $`s'_1` and $`s'_2` of $`t`
  in $`s_1` and in $`s_2` can be {bpref "potential_transfer"}[sampled jointly], each with its
  own distribution, such that $`s'_1\sim s'_2` or $`\mathsf{correct}=\mathsf{false}` in
  $`s'_2` with probability $`1`.

Then for every adversary $`\adv` making at most $`q<B` send queries,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi_1}(\adv)=1\bigr]\le q\,\varepsilon.`

:::leanPillCaption "Transfer by coupling"
:::

```anchor correctness_error_le_of_coupling (project := ".") (module := SecureMessaging.SCKA.Correctness.Transfer)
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
```

For schemes with the same derived key space and a relation $`\sim` defined from relations on
party states and on messages, these conditions follow from obligations on the send and receive
algorithms:

:::leanPillCaption "Send and receive obligations"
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

:::leanPillCaption "Transfer from the send and receive obligations"
:::

```anchor correctness_error_le_of_budgeted_transfer (project := ".") (module := SecureMessaging.SCKA.Correctness.Transfer)
theorem correctness_error_le_of_budgeted_transfer [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂} {ε : ℝ≥0∞}
    (pb : PotentialBound S₂ ε) (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) (budget : ℕ)
    (hob : BudgetedTransferObligations S₁ S₂ pb.Inv Inv₁ RA RB RM budget)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q)
    (hqB : q < budget) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
```

For example, $`\Pi_2` can be the {bpref "spqr_chunked_scheme"}[SPQR protocol] with sound
{bpref "erasure_code_streaming"}[stream decoders], where $`\varepsilon` is the correctness error
of its KEM, as in {bpref "spqr_protocol_correctness"}[]:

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
