/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppBiKEM.Correctness.Quantitative.SendStep
public import SecureMessaging.SCKA.OppBiKEM.Correctness.MainInvariant.SendTotal
public import SecureMessaging.SCKA.Correctness.Tracked
public import SecureMessaging.SCKA.OppBiKEM.Correctness.MainInvariant.Init

/-!
# Opp-BiKEM-CKA — Reduction to KEM correctness

Let:

* `Π := scheme kem hDet ecEk ecCt leak` be the Opp-BiKEM-CKA SCKA scheme;
* `G(Adv) := SCKAScheme.correctnessExp Π Adv` be the outcome of its correctness experiment
  for an adversary `Adv`;
* `ε := kem.correctnessError` be the KEM's correctness error;
* `φ(pk, sk) := keypairFailure kem hDet pk sk` (`KEM.CorrectnessError`) be the correctness
  error after fixing the key pair `(pk, sk)`, over the remaining encapsulation to `pk`;
* `E_X[f] := Σ x, Pr[X = x] · f x` be the expected payoff of `f` under a
  computation `X` (`wp X f`).

  In our context, the payoff `f x` is a failure probability, so `E_X[f]` is the probability
  that `X` returns an `x` that fails later.

## Main results

Assume that `kem` has deterministic decapsulation and that `ecEk` and `ecCt` are correct.

* `trackedBiKem_preservesInv`: every query of the tracked game preserves the tracked invariant
  `J` defined below;
* `tracked_bad_le`: if the adversary `Adv` makes at most `q` send queries
  (`SendQueryBound Adv q`), the tracked run sets its failure flag with probability at most
  `q · ε`;
* `sends_never_rejected_of_noFailure`: on every reachable tracked state whose failure flag is
  clear, neither party's send is rejected.

`correctness_failure_le` in `Correctness` combines the first two into
`Pr[G(Adv) = false] ≤ q · ε`. The proof has four parts.

## Tracked game and tracked invariant (`StateT.BadFlag`, `Quantitative.Core`)

The tracked execution (`ToVCVio.OracleComp.SimSemantics.StateT.BadFlag`) augments each ordinary
game state with a failure flag. Its states are pairs `(s, b)`, where `s` is a correctness-game
state and `b` records whether a KEM instance has completed inconsistently so far.

The tracked execution uses:

* `bad s := kemFailure hDet s` — a Boolean predicate on correctness-game states. It is `true`
  iff, for one of the two parties `P` with peer `P'`, the KEM instance of the peer's current
  responder epoch `e` is complete and inconsistent:

  ```text
  P.req.dk.lookup e   = some sk      (e := P'.res.resEpoch)
  P'.res.ct           = some c
  keyP' e             = some k       (keyP' the game key table of P')
  decaps sk c         ≠ some k
  ```

* `Ô := trackedBiKem kem hDet ecEk ecCt leak` — the tracked query handler: it runs the
  ordinary query and sets the flag if the resulting state is bad:

  ```text
  Run o s := ((SCKAScheme.sckaCorrectnessImpl Π) o).run s

  Ô o (s, b) := do
    (r, s') ← Run o s
    return (r, (s', b ∨ bad s'))
  ```

* `J := trackedInv (GameInv kem ecEk ecCt) (kemFailure hDet)` — the tracked invariant: either
  the flag is set, or `s` satisfies the main invariant and is not bad:

  ```text
  J (s, b) := b = true ∨ (GameInv s ∧ bad s = false)
  ```

`J` holds initially (`trackedInv_init`) and is preserved by `Ô` (`trackedBiKem_preservesInv`):
on a state that is not bad, every transcript consistent with it is decapsulation-ready
(`decapsReady_of_noFailure`), which is the only KEM fact the receive step of the main
invariant uses.

## Failure potential (`Quantitative.Core`)

On invariant states a party retains at most one secret key (`PartyInv.dk_shape`), and the
public key `pk` of its epoch is available, as the peer's decoded copy or as the party's own
retained copy (`pendingKey_available`). For a game state `s` and a flag `b`, define:

* `V(s) := failurePotential hDet s`, the conditional probability that a KEM instance in
  progress completes inconsistently, summed over both parties `P` and over the secret keys
  `(e, sk)` that `P` retains:

  ```text
  V s := Σ_P Σ_{(e, sk) ∈ P.req.dk} pendingTerm (e, sk)

  pendingTerm (e, sk) := φ (pk, sk)   while the peer's key table has no entry at e
                         0            once it has (the peer has encapsulated to e)
  ```

* `S(s, b) := trackedScore hDet (s, b)`, equal to `1` when `b = true` and to `V(s)`
  otherwise:

  ```text
  S (s, b) := if b then 1 else V s
  ```

The initial tracked state has score `0` (`trackedScore_init`).

## One step (`Quantitative.SendStep`, `Quantitative.RecvStep`, `Quantitative.SendDist`)

For every oracle `o` and every tracked state `(s, b)` satisfying `J (s, b)`
(`tracked_step_score_le`):

```text
E_{Ô o (s, b)}[S] ≤ S (s, b) + ε      if o ∈ {SendA, SendB}
E_{Ô o (s, b)}[S] ≤ S (s, b)          otherwise.
```

A send samples only in two cases (`Quantitative.SendDist`). An *advance* draws a key pair
`(pk, sk)` and adds `φ(pk, sk)` to `V`; averaged over key generation this is at most `ε`. An
*encapsulation* to `pk` completes the pending instance: with probability at most `φ(pk, sk)`
the flag is set, otherwise the term `φ(pk, sk)` leaves `V`. Every other send, every receive,
and the uniform oracle change neither `V` nor `bad`.

## Composition (`SCKA.Correctness.Tracked`)

`tracked_bad_le` aggregates the one-query bounds over an adaptive adversary, whose later
queries may depend on earlier responses, by induction over its oracle-computation tree
(`SCKAScheme.tracked_bad_le_of_score_step`). For the final tracked state `(s_f, b_f)`:

```text
Pr[b_f = true] ≤ E[S (s_f, b_f)] ≤ S (initState, false) + q · ε = q · ε.
```

Since `J` holds on every reachable tracked state and `GameInv s` contains `s.correct = true`,
a final state with `correct = false` has `b_f = true`. Forgetting the flag recovers the
ordinary run (`SCKAScheme.correctness_failure_le_of_tracked_bad`), so
`Pr[G(Adv) = false] ≤ q · ε` (`correctness_failure_le` in `Correctness`).
-/

@[expose] public section

open OracleComp KEMScheme ENNReal
open OracleComp.ProgramLogic

namespace oppBiKemCKA

variable {K PK SK C Sym : Type} [DecidableEq K] [DecidableEq Sym]
  (kem : KEMScheme ProbComp K PK SK C) (hDet : kem.DeterministicDecaps)
  (ecEk : ErasureCodePayload PK Sym) (ecCt : ErasureCodePayload C Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : kem.RandLeak)

/-- The initial state of the Opp-BiKEM-CKA correctness game, built from both parties' initial
states. -/
abbrev initState : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym) :=
  SCKAScheme.initGameState (initialState .A) (initialState .B)

omit [DecidableEq Sym] in
/-- The initial state is not bad: no party retains a secret key. -/
lemma kemFailure_init : kemFailure hDet (initState (PK := PK) (SK := SK) (C := C) (Sym := Sym)
    (K := K)) = false := by
  rw [kemFailure, Bool.or_eq_false_iff]
  constructor <;> exact kemFailureAt_eq_false_of hDet (Or.inl rfl)

omit [DecidableEq Sym] in
/-- The initial tracked state `(initState, false)` has score `0`: no party retains a secret
key. -/
lemma trackedScore_init :
    trackedScore hDet (initState (PK := PK) (SK := SK) (C := C) (Sym := Sym) (K := K), false)
      = 0 := by
  rw [trackedScore_false, failurePotential, pendingPotential_nil hDet rfl,
    pendingPotential_nil hDet rfl, add_zero]

include hEk hCt in
/-- The tracked handler `Ô` preserves the tracked invariant `J`: either the flag is set, or the
main invariant holds and the state is not bad. -/
lemma trackedBiKem_preservesInv :
    QueryImpl.PreservesInv (trackedBiKem kem hDet ecEk ecCt leak)
      (trackedInv (GameInv kem ecEk ecCt) (kemFailure hDet)) :=
  trackedImpl_preserves _ _ _ (gameInv_step_of_noFailure kem hDet ecEk ecCt hEk hCt leak)

omit [DecidableEq Sym] in
/-- The initial tracked state `(initState, false)` satisfies the tracked invariant `J`. -/
lemma trackedInv_init :
    trackedInv (GameInv kem ecEk ecCt) (kemFailure hDet)
      (initState (PK := PK) (SK := SK) (C := C) (Sym := Sym) (K := K), false) :=
  Or.inr ⟨gameInv_init kem ecEk ecCt _ _ (by simp only [initA, init, ↓reduceIte, Int.reduceNeg,
      MonadAttach.support_pure, initialState, Set.mem_singleton_iff])
    (by simp only [initB, init, reduceCtorEq, ↓reduceIte, Int.reduceNeg, MonadAttach.support_pure,
        initialState, Set.mem_singleton_iff]), kemFailure_init kem hDet⟩

include hEk hCt in
/-- Let `adv` be a correctness adversary making at most `q` queries to `SendA` and `SendB`
combined. Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes.

Then the probability that `bad` holds after at least one query during `adv`'s execution from
`initState` is at most `q · ε`. -/
lemma tracked_bad_le (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let z ← (simulateQ (trackedBiKem kem hDet ecEk ecCt leak) adv).run
        (initState, false)}[z.2.2 = true] ≤
      (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp :=
  SCKAScheme.tracked_bad_le_of_score_step (scheme kem hDet ecEk ecCt leak) (kemFailure hDet)
    (GameInv kem ecEk ecCt) (fun z => trackedScore hDet z)
    (kem.correctnessError ProbCompRuntime.probComp)
    (fun p hp => one_le_trackedScore_of_flag hDet p hp)
    (trackedBiKem_preservesInv kem hDet ecEk ecCt hEk hCt leak)
    (tracked_step_score_le kem hDet ecEk ecCt leak hEk hCt)
    adv q hq _ (trackedInv_init kem hDet ecEk ecCt) (trackedScore_init kem hDet)

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `z` is a reachable outcome of the tracked game run against `adv` from `(initState, false)`,
  with the failure flag clear.

Then neither `sendA` nor `sendB` can return `none` from the parties' states in `z`. With
`tracked_bad_le`, the final states admit a rejected send with probability at most `q · ε` when
`adv` makes at most `q` send queries. -/
theorem sends_never_rejected_of_noFailure
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (z : Bool × (SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym) × Bool))
    (hz : z ∈ support ((simulateQ (trackedBiKem kem hDet ecEk ecCt leak) adv).run
      (initState, false)))
    (hflag : z.2.2 = false) :
    none ∉ support (sendA kem ecEk ecCt z.2.1.stA) ∧
      none ∉ support (sendB kem ecEk ecCt z.2.1.stB) := by
  have hinv := simulateQ_run_preservesInv _ _
    (trackedBiKem_preservesInv kem hDet ecEk ecCt hEk hCt leak) adv _
    (trackedInv_init kem hDet ecEk ecCt) z hz
  obtain ⟨hs, -⟩ := trackedInv_of_flag_false hinv hflag
  exact ⟨sendA_ne_none kem ecEk ecCt _ hs, sendB_ne_none kem ecEk ecCt _ hs⟩

end oppBiKemCKA
