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
import SecureMessaging.SCKA.Security.Transfer

/-! # Proof Appendix: Transfer up to a Bad Event -/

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

#doc (Manual) "Transfer up to a Bad Event" =>

:::group "until_bad_transfer_group"
Transfer up to a bad event.
:::

:::defTitle "until_bad_transfer" "Coupling up to a bad event"
:::

::::theorem "until_bad_transfer" (parent := "until_bad_transfer_group") (lean := "OracleComp.ProgramLogic.Relational.relTriple_simulateQ_run_mapLens_until_bad_of_budget, OracleComp.ProgramLogic.Relational.relTriple_simulateQ_run_until_bad_of_isQueryBoundP, OracleComp.ProgramLogic.Relational.prEvent_le_add_prEvent_bad_of_relTriple, OracleComp.ProgramLogic.Relational.prEvent_right_le_add_prEvent_bad_of_relTriple, QueryImpl.Reachable") (uses := "potential, potential_transfer")
For $`i\in\{1,2\}`, let $`G_i` be a game with a stateful oracle. Let $`\mathsf{Bad}` be a set
of states of $`G_2`, kept by every query of $`G_2`. An adversary $`\adv` against $`G_1`
runs against $`G_2` through a map that translates the queries of $`G_1` to queries of
$`G_2` and the answers back. Fix a relation $`\sim` between the states of $`G_1` and the
states of $`G_2`, a set $`C` of queries of $`G_1`, a counter $`c` from the states of $`G_1`
to $`\mathbb N` that increases by at most $`1` in a query in $`C` and does not increase in other
queries, and a budget $`B`. Queries within the budget are as in {bpref "potential_transfer"}[].

Assume that for all {bpref "potential"}[reachable] states $`s_1\sim s_2` with
$`s_2\notin\mathsf{Bad}` and every query $`t` within the budget in $`s_1`, the query $`t`
in $`s_1` and its translation in $`s_2` have a coupling such that, with probability $`1`, the
next state of $`G_2` is in $`\mathsf{Bad}`, or the answers are equal and the next states are
related by $`\sim`.

Then for every adversary $`\adv` making at most $`q` queries in $`C` and all reachable states
$`s_1\sim s_2` with $`c(s_1)+q\le B`, the runs of $`\adv` from $`s_1` and $`s_2` have a
coupling such that the final state of $`G_2` is in $`\mathsf{Bad}`, or the outputs are equal
and the final states are related. In particular, for every event $`E` on the output and on a
part of the final state that is equal on related states,

$$`\bigl|\Pr[E\text{ in }G_1]-\Pr[E\text{ in }G_2]\bigr|\le\Pr[\text{final state of }G_2\in\mathsf{Bad}].`

:::leanPillCaption "Coupling theorem"
:::

```anchor OracleComp_relTriple_simulateQ_run_mapLens_until_bad_of_budget (project := ".") (module := ToVCVio.ProgramLogic.Relational.UntilBadTransfer)
theorem relTriple_simulateQ_run_mapLens_until_bad_of_budget
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁))) (init₁ : OracleComp spec₁ σ₁)
    (impl₂ : QueryImpl specA (StateT σ₂ (OracleComp spec₂))) (init₂ : OracleComp spec₂ σ₂)
    (l : PFunctor.Lens spec.toPFunctor specA.toPFunctor)
    (R : σ₁ → σ₂ → Prop) (bad : σ₂ → Prop) (p : ι → Prop) [DecidablePred p]
    (c : σ₁ → ℕ) (B : ℕ)
    (hc : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), c z.2 ≤ c s + if p t then 1 else 0)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (hstep : ∀ t s₁ s₂, impl₁.Reachable init₁ s₁ → c s₁ ≤ B → (p t → c s₁ < B) →
      R s₁ s₂ → impl₂.Reachable init₂ s₂ → ¬bad s₂ →
        RelTriple ((impl₁ t).run s₁) ((impl₂.comapLens l t).run s₂)
          (fun z₁ z₂ => bad z₂.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)))
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q)
    (s₁ : σ₁) (s₂ : σ₂) (hr₁ : impl₁.Reachable init₁ s₁) (hr₂ : impl₂.Reachable init₂ s₂)
    (hR : R s₁ s₂) (hcq : c s₁ + q ≤ B) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ (oa.mapLens l)).run s₂)
      (fun z₁ z₂ => bad z₂.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2))
```
::::

:::defTitle "scka_security_transfer" "Application to SCKA security"
:::

::::corollary "scka_security_transfer" (parent := "until_bad_transfer_group") (lean := "SCKAScheme.securityLens, SCKAScheme.SecurityGameRel, SCKAScheme.SecurityReachable, SCKAScheme.SecurityTransferObligations, SCKAScheme.SecurityTransferObligations.step, SCKAScheme.SecurityTransferObligations.relTriple_securityRun, SCKAScheme.sckaSecAdvantage_le_of_transfer") (uses := "until_bad_transfer, scka_security, scka_oracles, scka_correctness_potentials")
Let $`\Pi_1` and $`\Pi_2` be SCKA schemes, with maps from the party states, messages and
coins of $`\Pi_2` to those of $`\Pi_1`. For an adversary $`\adv_1` against $`\Pi_1`, let
$`\adv_2` run $`\adv_1` against $`\Pi_2`, with each answer mapped to an answer of $`\Pi_1`.
Apply {bpref "until_bad_transfer"}[] with:

- $`G_i` the {bpref "scka_security"}[security game] of $`\Pi_i` with a fixed challenge bit;
- $`\mathsf{Bad}` the set of {bpref "scka_oracles"}[game states] of $`\Pi_2` with
  $`\mathsf{correct}=\mathsf{false}`;
- $`C` the send queries, $`c` the number $`n_\A+n_\B` of successful sends;
- $`\sim` the relation of game states with related party states and messages and equal other
  fields, as in {bpref "scka_correctness_potentials"}[].

Assume that the two schemes have the same key type, that they meet the hypotheses of
{bpref "until_bad_transfer"}[] for these choices, that their exposure policies agree on related
party states, and that their initial distributions have a coupling with related party states.
Assume also that the run of $`\adv_2` in the security game of $`\Pi_2` ends with
$`\mathsf{correct}=\mathsf{false}` with probability at most $`\delta<\infty`, for every initial
state and challenge bit. Then for every adversary $`\adv_1` making at most $`q\le B` send
queries,

$$`\mathsf{Adv}^{\mathsf{sec}}_{\Pi_1}(\adv_1)\le\mathsf{Adv}^{\mathsf{sec}}_{\Pi_2}(\adv_2)+\delta.`

:::leanPillCaption "Security transfer"
:::

```anchor sckaSecAdvantage_le_of_transfer (project := ".") (module := SecureMessaging.SCKA.Security.Transfer)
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
```
::::
