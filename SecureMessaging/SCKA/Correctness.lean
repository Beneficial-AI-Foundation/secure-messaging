/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Defs
public import ToVCVio.OracleComp.EvalDist
public import ToVCVio.ProgramLogic.Unary.WP
public import ToVCVio.OracleComp.SimSemantics.StateT.PotentialBound

/-!
# Invariants of the SCKA correctness game

This module provides the tools for proving the correctness of an SCKA scheme: the effect of each
query of the correctness game on the game state, the preservation of invariants, and a bound on
the correctness error by a potential.

- *Queries.* Each send or receive query runs the algorithm of the scheme and then updates the
  game state by an explicit function (`sendAUpdate`, `recvAUpdate`, and their versions for B).
- *Invariants.* A predicate that the send and the receive oracles preserve is preserved by every
  query of the game (`sckaCorrectnessImpl_preservesInv`).

**Main result** (`correctness_error_le_of_potential`). Let `V` be a potential on game states that
is `0` initially and at least `1` when the correctness flag is false. If, under an invariant of
the game, a send query raises the expected potential by at most `ε` and no other query raises
it (a `PotentialBound`), then every adversary `adv` that makes at most `q` send queries
satisfies

```text
1 - Pr[correctnessExp scka adv = true] ≤ q · ε.
```

`PotentialBound scka ε` is the generic `OracleComp.PotentialBound` for the correctness game,
and the main result is a case of `OracleComp.PotentialBound.probEvent_bad_le`.
The step bound can be proved on reachable states (`PotentialBound.ofReachable`) or under an
invariant indexed by the initial key (`PotentialBound.ofKeyed`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic

namespace SCKAScheme

variable {IK StA StB I Rho Rand : Type}

/-! ### Game-state updates of the oracles -/

/-- Whether every epoch from `1` to `n` has a key. -/
def knownPrefix (key : ℕ → Option I) (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun t => t = 0 || (key t).isSome

/-- A's send successor: record the message and optional key, set `tcurA` to the send report `tsnd`,
and update the correctness flag. -/
def sendAUpdate [DecidableEq I] (s : GameState StA StB I Rho) (keyOpt : Option (ℕ × I))
    (ρ : Rho) (tsnd : ℕ) (stA' : StA) : GameState StA StB I Rho :=
  let msgA' := Function.update s.msgA (s.nA + 1) (some (ρ, tsnd))
  match keyOpt with
  | none =>
      { s with
        stA := stA', tcurA := tsnd, msgA := msgA', nA := s.nA + 1,
        correct := s.correct && decide (s.tcurA ≤ tsnd) && knownPrefix s.keyA tsnd }
  | some (tI, key) =>
      let keyA' := Function.update s.keyA tI (some key)
      { s with
        stA := stA', tcurA := tsnd, keyA := keyA', msgA := msgA', nA := s.nA + 1,
        correct := s.correct && decide (s.tcurA ≤ tsnd) && (s.keyA tI).isNone &&
          ((s.keyB tI).isNone || s.keyB tI == some key) && knownPrefix keyA' tsnd }

/-- The version of `sendAUpdate` for B. -/
def sendBUpdate [DecidableEq I] (s : GameState StA StB I Rho) (keyOpt : Option (ℕ × I))
    (ρ : Rho) (tsnd : ℕ) (stB' : StB) : GameState StA StB I Rho :=
  let msgB' := Function.update s.msgB (s.nB + 1) (some (ρ, tsnd))
  match keyOpt with
  | none =>
      { s with
        stB := stB', tcurB := tsnd, msgB := msgB', nB := s.nB + 1,
        correct := s.correct && decide (s.tcurB ≤ tsnd) && knownPrefix s.keyB tsnd }
  | some (tI, key) =>
      let keyB' := Function.update s.keyB tI (some key)
      { s with
        stB := stB', tcurB := tsnd, keyB := keyB', msgB := msgB', nB := s.nB + 1,
        correct := s.correct && decide (s.tcurB ≤ tsnd) && (s.keyB tI).isNone &&
          ((s.keyA tI).isNone || s.keyA tI == some key) && knownPrefix keyB' tsnd }

/-- A's receive successor: record the optional key, set `tcurA` to `max tcurA trcv`, and update the
correctness flag using the stored send report `tsnd`. -/
def recvAUpdate [DecidableEq I] (s : GameState StA StB I Rho) (tsnd : ℕ)
    (keyOpt : Option (ℕ × I)) (trcv : ℕ) (stA' : StA) : GameState StA StB I Rho :=
  let tcurA' := max s.tcurA trcv
  match keyOpt with
  | none =>
      { s with
        stA := stA', tcurA := tcurA',
        correct := s.correct && (trcv == tsnd) && knownPrefix s.keyA tcurA' }
  | some (tI, key) =>
      let keyA' := Function.update s.keyA tI (some key)
      { s with
        stA := stA', tcurA := tcurA', keyA := keyA',
        correct := s.correct && (trcv == tsnd) && (s.keyA tI).isNone &&
          ((s.keyB tI).isNone || s.keyB tI == some key) && knownPrefix keyA' tcurA' }

/-- The version of `recvAUpdate` for B. -/
def recvBUpdate [DecidableEq I] (s : GameState StA StB I Rho) (tsnd : ℕ)
    (keyOpt : Option (ℕ × I)) (trcv : ℕ) (stB' : StB) : GameState StA StB I Rho :=
  let tcurB' := max s.tcurB trcv
  match keyOpt with
  | none =>
      { s with
        stB := stB', tcurB := tcurB',
        correct := s.correct && (trcv == tsnd) && knownPrefix s.keyB tcurB' }
  | some (tI, key) =>
      let keyB' := Function.update s.keyB tI (some key)
      { s with
        stB := stB', tcurB := tcurB', keyB := keyB',
        correct := s.correct && (trcv == tsnd) && (s.keyB tI).isNone &&
          ((s.keyA tI).isNone || s.keyA tI == some key) && knownPrefix keyB' tcurB' }

/-! ### Fields of the send updates -/

section Fields

variable [DecidableEq I] (s : GameState StA StB I Rho) (keyOpt : Option (ℕ × I)) (ρ : Rho)
  (tsnd : ℕ)

/-- `sendAUpdate` installs A's new state. -/
theorem sendAUpdate_stA (stA' : StA) : (sendAUpdate s keyOpt ρ tsnd stA').stA = stA' := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- `sendAUpdate` keeps B's state. -/
theorem sendAUpdate_stB (stA' : StA) : (sendAUpdate s keyOpt ρ tsnd stA').stB = s.stB := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- `sendAUpdate` keeps B's key table. -/
theorem sendAUpdate_keyB (stA' : StA) : (sendAUpdate s keyOpt ρ tsnd stA').keyB = s.keyB := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- Without an emitted key, `sendAUpdate` keeps A's key table. -/
theorem sendAUpdate_keyA_none (stA' : StA) : (sendAUpdate s none ρ tsnd stA').keyA = s.keyA :=
  rfl

/-- `sendAUpdate` records an emitted key in A's key table. -/
theorem sendAUpdate_keyA_some (stA' : StA) (tI : ℕ) (key : I) :
    (sendAUpdate s (some (tI, key)) ρ tsnd stA').keyA = Function.update s.keyA tI (some key) :=
  rfl

/-- `sendBUpdate` installs B's new state. -/
theorem sendBUpdate_stB (stB' : StB) : (sendBUpdate s keyOpt ρ tsnd stB').stB = stB' := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- `sendBUpdate` keeps A's state. -/
theorem sendBUpdate_stA (stB' : StB) : (sendBUpdate s keyOpt ρ tsnd stB').stA = s.stA := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- `sendBUpdate` keeps A's key table. -/
theorem sendBUpdate_keyA (stB' : StB) : (sendBUpdate s keyOpt ρ tsnd stB').keyA = s.keyA := by
  rcases keyOpt with _ | ⟨_, _⟩ <;> rfl

/-- Without an emitted key, `sendBUpdate` keeps B's key table. -/
theorem sendBUpdate_keyB_none (stB' : StB) : (sendBUpdate s none ρ tsnd stB').keyB = s.keyB :=
  rfl

/-- `sendBUpdate` records an emitted key in B's key table. -/
theorem sendBUpdate_keyB_some (stB' : StB) (tI : ℕ) (key : I) :
    (sendBUpdate s (some (tI, key)) ρ tsnd stB').keyB = Function.update s.keyB tI (some key) :=
  rfl

end Fields

variable (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) (s : GameState StA StB I Rho)

/-! ### Outcomes of the oracles -/

section Oracles

variable [DecidableEq I]

/-- A `SendA` query runs `sendA` on A's state and maps its result: a refusal leaves the game state
unchanged and returns `none`; a result `(keyOpt, ρ, tsnd, stA')` returns
`(tsnd, keyOpt.map Prod.fst, ρ)` and writes `sendAUpdate`. -/
theorem oracleSendA_run_eq :
    (oracleSendA scka ()).run s =
      (fun out => match out with
        | none => (none, s)
        | some (keyOpt, ρ, tsnd, stA') =>
            (some (tsnd, keyOpt.map Prod.fst, ρ), sendAUpdate s keyOpt ρ tsnd stA')) <$>
        scka.sendA s.stA := by
  simp only [oracleSendA, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift,
    monadLift_self, bind_assoc, map_eq_bind_pure_comp]
  refine bind_congr fun out => ?_
  rcases out with _ | ⟨_ | ⟨tI, key⟩, ρ, tsnd, stA'⟩ <;>
    simp only [StateT.run_pure, sendAUpdate, knownPrefix, Function.comp_apply, bind_pure_comp,
        StateT.run_map, StateT.run_set, map_pure, Option.map_none, Option.map_some]

/-- The version of `oracleSendA_run_eq` for B. -/
theorem oracleSendB_run_eq :
    (oracleSendB scka ()).run s =
      (fun out => match out with
        | none => (none, s)
        | some (keyOpt, ρ, tsnd, stB') =>
            (some (tsnd, keyOpt.map Prod.fst, ρ), sendBUpdate s keyOpt ρ tsnd stB')) <$>
        scka.sendB s.stB := by
  simp only [oracleSendB, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift,
    monadLift_self, bind_assoc, map_eq_bind_pure_comp]
  refine bind_congr fun out => ?_
  rcases out with _ | ⟨_ | ⟨tI, key⟩, ρ, tsnd, stB'⟩ <;>
    simp only [StateT.run_pure, sendBUpdate, knownPrefix, Function.comp_apply, bind_pure_comp,
        StateT.run_map, StateT.run_set, map_pure, Option.map_none, Option.map_some]

/-- A send-query outcome is obtained from a supported `sendA` result: refusal gives `(none, s)`, and
acceptance gives the response paired with `sendAUpdate`. -/
theorem mem_support_oracleSendA_run_iff
    (z : Option (ℕ × Option ℕ × Rho) × GameState StA StB I Rho) :
    z ∈ support ((oracleSendA scka ()).run s) ↔
      ∃ out ∈ support (scka.sendA s.stA),
        z = match out with
          | none => (none, s)
          | some (keyOpt, ρ, tsnd, stA') =>
              (some (tsnd, keyOpt.map Prod.fst, ρ), sendAUpdate s keyOpt ρ tsnd stA') := by
  rw [oracleSendA_run_eq, support_map, Set.mem_image]
  exact exists_congr fun out => and_congr_right fun _ => eq_comm

/-- The version of `mem_support_oracleSendA_run_iff` for B. -/
theorem mem_support_oracleSendB_run_iff
    (z : Option (ℕ × Option ℕ × Rho) × GameState StA StB I Rho) :
    z ∈ support ((oracleSendB scka ()).run s) ↔
      ∃ out ∈ support (scka.sendB s.stB),
        z = match out with
          | none => (none, s)
          | some (keyOpt, ρ, tsnd, stB') =>
              (some (tsnd, keyOpt.map Prod.fst, ρ), sendBUpdate s keyOpt ρ tsnd stB') := by
  rw [oracleSendB_run_eq, support_map, Set.mem_image]
  exact exists_congr fun out => and_congr_right fun _ => eq_comm

/-- A `RecvA n` query with no recorded message `n` from B returns `none` and leaves the state
unchanged. -/
theorem oracleRecvA_run_eq_of_none {n : ℕ} (h : s.msgB n = none) :
    (oracleRecvA scka n).run s = pure (none, s) := by
  simp only [oracleRecvA, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
      pure_bind, h, StateT.run_pure]

/-- A `RecvA n` query whose delivery `recvA` refuses returns `none` and clears the correctness
flag. -/
theorem oracleRecvA_run_eq_of_refuse {n tsnd : ℕ} {ρ : Rho} (h : s.msgB n = some (ρ, tsnd))
    (hr : scka.recvA s.stA ρ = none) :
    (oracleRecvA scka n).run s = pure (none, { s with correct := false }) := by
  simp only [oracleRecvA, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
      pure_bind, h, hr, StateT.run_map, StateT.run_set, map_pure]

/-- A `RecvA n` query whose delivery `recvA` accepts with `(keyOpt, trcv, stA')` returns
`(trcv, keyOpt.map Prod.fst)` and writes `recvAUpdate`. -/
theorem oracleRecvA_run_eq_of_accept {n tsnd trcv : ℕ} {ρ : Rho} {keyOpt : Option (ℕ × I)}
    {stA' : StA} (h : s.msgB n = some (ρ, tsnd))
    (hr : scka.recvA s.stA ρ = some (keyOpt, trcv, stA')) :
    (oracleRecvA scka n).run s =
      pure (some (trcv, keyOpt.map Prod.fst), recvAUpdate s tsnd keyOpt trcv stA') := by
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    simp only [oracleRecvA, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
        pure_bind, h, hr, StateT.run_map, StateT.run_set, map_pure, Option.map_none, recvAUpdate,
        knownPrefix, Option.map_some]

/-- The version of `oracleRecvA_run_eq_of_none` for B. -/
theorem oracleRecvB_run_eq_of_none {n : ℕ} (h : s.msgA n = none) :
    (oracleRecvB scka n).run s = pure (none, s) := by
  simp only [oracleRecvB, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
      pure_bind, h, StateT.run_pure]

/-- The version of `oracleRecvA_run_eq_of_refuse` for B. -/
theorem oracleRecvB_run_eq_of_refuse {n tsnd : ℕ} {ρ : Rho} (h : s.msgA n = some (ρ, tsnd))
    (hr : scka.recvB s.stB ρ = none) :
    (oracleRecvB scka n).run s = pure (none, { s with correct := false }) := by
  simp only [oracleRecvB, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
      pure_bind, h, hr, StateT.run_map, StateT.run_set, map_pure]

/-- The version of `oracleRecvA_run_eq_of_accept` for B. -/
theorem oracleRecvB_run_eq_of_accept {n tsnd trcv : ℕ} {ρ : Rho} {keyOpt : Option (ℕ × I)}
    {stB' : StB} (h : s.msgA n = some (ρ, tsnd))
    (hr : scka.recvB s.stB ρ = some (keyOpt, trcv, stB')) :
    (oracleRecvB scka n).run s =
      pure (some (trcv, keyOpt.map Prod.fst), recvBUpdate s tsnd keyOpt trcv stB') := by
  rcases keyOpt with _ | ⟨tI, key⟩ <;>
    simp only [oracleRecvB, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get,
        pure_bind, h, hr, StateT.run_map, StateT.run_set, map_pure, Option.map_none, recvBUpdate,
        knownPrefix, Option.map_some]

/-- A `RecvA n` outcome is one of: no recorded message `n`, with the state unchanged; a delivery
that `recvA` refuses, with the correctness flag cleared; a delivery that `recvA` accepts with
`(keyOpt, trcv, stA')`, returning `(trcv, keyOpt.map Prod.fst)` and writing `recvAUpdate`. -/
theorem mem_support_oracleRecvA_run_iff (n : ℕ)
    (z : Option (ℕ × Option ℕ) × GameState StA StB I Rho) :
    z ∈ support ((oracleRecvA scka n).run s) ↔
      (s.msgB n = none ∧ z = (none, s)) ∨
      (∃ ρ tsnd, s.msgB n = some (ρ, tsnd) ∧ scka.recvA s.stA ρ = none ∧
        z = (none, { s with correct := false })) ∨
      ∃ ρ tsnd keyOpt trcv stA', s.msgB n = some (ρ, tsnd) ∧
        scka.recvA s.stA ρ = some (keyOpt, trcv, stA') ∧
        z = (some (trcv, keyOpt.map Prod.fst), recvAUpdate s tsnd keyOpt trcv stA') := by
  rcases hmsg : s.msgB n with _ | ⟨ρ, tsnd⟩
  · simp only [oracleRecvA_run_eq_of_none scka s hmsg, MonadAttach.support_pure,
      Set.mem_singleton_iff, true_and, reduceCtorEq, false_and, exists_const, exists_false, or_self,
      or_false]
  · rcases hrecv : scka.recvA s.stA ρ with _ | ⟨keyOpt, trcv, stA'⟩
    · simp only [oracleRecvA_run_eq_of_refuse scka s hmsg hrecv, MonadAttach.support_pure,
        Set.mem_singleton_iff, reduceCtorEq, false_and, Option.some.injEq, Prod.mk.injEq,
        exists_and_right, ↓existsAndEq, and_true, exists_eq_left', hrecv, true_and, exists_and_left,
        exists_false, or_false, false_or]
    · simp only [oracleRecvA_run_eq_of_accept scka s hmsg hrecv, MonadAttach.support_pure,
        Set.mem_singleton_iff, reduceCtorEq, false_and, Option.some.injEq, Prod.mk.injEq,
        exists_and_right, ↓existsAndEq, and_true, exists_eq_left', hrecv, exists_and_left, false_or]

/-- The version of `mem_support_oracleRecvA_run_iff` for B. -/
theorem mem_support_oracleRecvB_run_iff (n : ℕ)
    (z : Option (ℕ × Option ℕ) × GameState StA StB I Rho) :
    z ∈ support ((oracleRecvB scka n).run s) ↔
      (s.msgA n = none ∧ z = (none, s)) ∨
      (∃ ρ tsnd, s.msgA n = some (ρ, tsnd) ∧ scka.recvB s.stB ρ = none ∧
        z = (none, { s with correct := false })) ∨
      ∃ ρ tsnd keyOpt trcv stB', s.msgA n = some (ρ, tsnd) ∧
        scka.recvB s.stB ρ = some (keyOpt, trcv, stB') ∧
        z = (some (trcv, keyOpt.map Prod.fst), recvBUpdate s tsnd keyOpt trcv stB') := by
  rcases hmsg : s.msgA n with _ | ⟨ρ, tsnd⟩
  · simp only [oracleRecvB_run_eq_of_none scka s hmsg, MonadAttach.support_pure,
      Set.mem_singleton_iff, true_and, reduceCtorEq, false_and, exists_const, exists_false, or_self,
      or_false]
  · rcases hrecv : scka.recvB s.stB ρ with _ | ⟨keyOpt, trcv, stB'⟩
    · simp only [oracleRecvB_run_eq_of_refuse scka s hmsg hrecv, MonadAttach.support_pure,
        Set.mem_singleton_iff, reduceCtorEq, false_and, Option.some.injEq, Prod.mk.injEq,
        exists_and_right, ↓existsAndEq, and_true, exists_eq_left', hrecv, true_and, exists_and_left,
        exists_false, or_false, false_or]
    · simp only [oracleRecvB_run_eq_of_accept scka s hmsg hrecv, MonadAttach.support_pure,
        Set.mem_singleton_iff, reduceCtorEq, false_and, Option.some.injEq, Prod.mk.injEq,
        exists_and_right, ↓existsAndEq, and_true, exists_eq_left', hrecv, exists_and_left, false_or]

/-! #### Both parties with the same algorithms

For a scheme whose two parties have the same state type and the same algorithms, the A and B
versions of an oracle lemma give one lemma for the party that issues the query. The send query
of `party` reads the state of `party`, and the receive query of `party` reads the message recorded
by its peer. -/

section Symmetric

variable {St : Type} (scka : SCKAScheme ProbComp IK St St I Rho Rand) (s : GameState St St I Rho)

/-- The send query of `party`; `true` denotes A and `false` denotes B. -/
abbrev oracleSend (party : Bool) :=
  if party then oracleSendA scka else oracleSendB scka

/-- The receive query of `party`; `true` denotes A and `false` denotes B. -/
abbrev oracleRecv (party : Bool) :=
  if party then oracleRecvA scka else oracleRecvB scka

/-- The version of `oracleSendA_run_eq` for `party`, when A and B send in the same way. -/
theorem oracleSend_run_eq (hsend : scka.sendB = scka.sendA) (party : Bool) :
    (oracleSend scka party ()).run s =
      (fun out => match out with
        | none => (none, s)
        | some (keyOpt, ρ, tsnd, st') =>
            (some (tsnd, keyOpt.map Prod.fst, ρ),
              if party then sendAUpdate s keyOpt ρ tsnd st'
              else sendBUpdate s keyOpt ρ tsnd st')) <$>
        scka.sendA (if party then s.stA else s.stB) := by
  cases party
  · change (oracleSendB scka ()).run s = _
    rw [oracleSendB_run_eq, hsend]
    congr 1
    funext out
    rcases out with _ | ⟨keyOpt, ρ, tsnd, st'⟩ <;> rfl
  · change (oracleSendA scka ()).run s = _
    rw [oracleSendA_run_eq]
    congr 1
    funext out
    rcases out with _ | ⟨keyOpt, ρ, tsnd, st'⟩ <;> rfl

/-- The version of `mem_support_oracleSendA_run_iff` for `party`, when A and B send in the same
way. -/
theorem mem_support_oracleSend_run_iff (hsend : scka.sendB = scka.sendA) (party : Bool)
    (z : Option (ℕ × Option ℕ × Rho) × GameState St St I Rho) :
    z ∈ support ((oracleSend scka party ()).run s) ↔
      ∃ out ∈ support (scka.sendA (if party then s.stA else s.stB)),
        z = match out with
          | none => (none, s)
          | some (keyOpt, ρ, tsnd, st') =>
              (some (tsnd, keyOpt.map Prod.fst, ρ),
                if party then sendAUpdate s keyOpt ρ tsnd st'
                else sendBUpdate s keyOpt ρ tsnd st') := by
  rw [oracleSend_run_eq scka s hsend, support_map, Set.mem_image]
  exact exists_congr fun out => and_congr_right fun _ => eq_comm

/-- The version of `oracleRecvA_run_eq_of_none` for `party`. -/
theorem oracleRecv_run_eq_of_none {party : Bool} {n : ℕ}
    (h : (if !party then s.msgA else s.msgB) n = none) :
    (oracleRecv scka party n).run s = pure (none, s) := by
  cases party
  · exact oracleRecvB_run_eq_of_none scka s h
  · exact oracleRecvA_run_eq_of_none scka s h

/-- The version of `oracleRecvA_run_eq_of_refuse` for `party`, when A and B receive in the same
way. -/
theorem oracleRecv_run_eq_of_refuse (hrecv : scka.recvB = scka.recvA) {party : Bool} {n tsnd : ℕ}
    {ρ : Rho} (h : (if !party then s.msgA else s.msgB) n = some (ρ, tsnd))
    (hr : scka.recvA (if party then s.stA else s.stB) ρ = none) :
    (oracleRecv scka party n).run s = pure (none, { s with correct := false }) := by
  cases party
  · exact oracleRecvB_run_eq_of_refuse scka s h (hrecv ▸ hr)
  · exact oracleRecvA_run_eq_of_refuse scka s h hr

/-- The version of `oracleRecvA_run_eq_of_accept` for `party`, when A and B receive in the same
way. -/
theorem oracleRecv_run_eq_of_accept (hrecv : scka.recvB = scka.recvA) {party : Bool}
    {n tsnd trcv : ℕ} {ρ : Rho} {keyOpt : Option (ℕ × I)} {st' : St}
    (h : (if !party then s.msgA else s.msgB) n = some (ρ, tsnd))
    (hr : scka.recvA (if party then s.stA else s.stB) ρ = some (keyOpt, trcv, st')) :
    (oracleRecv scka party n).run s =
      pure (some (trcv, keyOpt.map Prod.fst),
        if party then recvAUpdate s tsnd keyOpt trcv st'
        else recvBUpdate s tsnd keyOpt trcv st') := by
  cases party
  · exact oracleRecvB_run_eq_of_accept scka s h (hrecv ▸ hr)
  · exact oracleRecvA_run_eq_of_accept scka s h hr

/-- The version of `mem_support_oracleRecvA_run_iff` for `party`, when A and B receive in the same
way. -/
theorem mem_support_oracleRecv_run_iff (hrecv : scka.recvB = scka.recvA) (party : Bool) (n : ℕ)
    (z : Option (ℕ × Option ℕ) × GameState St St I Rho) :
    z ∈ support ((oracleRecv scka party n).run s) ↔
      ((if !party then s.msgA else s.msgB) n = none ∧ z = (none, s)) ∨
      (∃ ρ tsnd, (if !party then s.msgA else s.msgB) n = some (ρ, tsnd) ∧
        scka.recvA (if party then s.stA else s.stB) ρ = none ∧
        z = (none, { s with correct := false })) ∨
      ∃ ρ tsnd keyOpt trcv st', (if !party then s.msgA else s.msgB) n = some (ρ, tsnd) ∧
        scka.recvA (if party then s.stA else s.stB) ρ = some (keyOpt, trcv, st') ∧
        z = (some (trcv, keyOpt.map Prod.fst),
          if party then recvAUpdate s tsnd keyOpt trcv st'
          else recvBUpdate s tsnd keyOpt trcv st') := by
  cases party
  · have h := mem_support_oracleRecvB_run_iff scka s n z
    rw [hrecv] at h
    exact h
  · exact mem_support_oracleRecvA_run_iff scka s n z

end Symmetric

end Oracles

/-- Every receive outcome preserves exposure, challenges and both send counters. -/
theorem oracleRecvA_flags
    {IK StA StB I Rho Rand : Type} [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    {n : ℕ} {g : GameState StA StB I Rho}
    {w : Option (ℕ × Option ℕ) × GameState StA StB I Rho}
    (hw : w ∈ support ((oracleRecvA scka n).run g)) :
    w.2.exposed = g.exposed ∧ w.2.challenged = g.challenged ∧
      w.2.nA = g.nA ∧ w.2.nB = g.nB := by
  rcases hm : g.msgB n with _ | ⟨ρ, tsnd⟩
  · rw [oracleRecvA_run_eq_of_none _ _ hm, mem_support_pure_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hr : scka.recvA g.stA ρ with _ | ⟨keyOpt, trcv, st'⟩
  · rw [oracleRecvA_run_eq_of_refuse _ _ hm hr, mem_support_pure_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [oracleRecvA_run_eq_of_accept _ _ hm hr, mem_support_pure_iff] at hw
    subst hw
    rcases keyOpt with _ | ⟨tI, key⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The version of `oracleRecvA_flags` for B, including refused and missing deliveries. -/
theorem oracleRecvB_flags
    {IK StA StB I Rho Rand : Type} [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    {n : ℕ} {g : GameState StA StB I Rho}
    {w : Option (ℕ × Option ℕ) × GameState StA StB I Rho}
    (hw : w ∈ support ((oracleRecvB scka n).run g)) :
    w.2.exposed = g.exposed ∧ w.2.challenged = g.challenged ∧
      w.2.nA = g.nA ∧ w.2.nB = g.nB := by
  rcases hm : g.msgA n with _ | ⟨ρ, tsnd⟩
  · rw [oracleRecvB_run_eq_of_none _ _ hm, mem_support_pure_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hr : scka.recvB g.stB ρ with _ | ⟨keyOpt, trcv, st'⟩
  · rw [oracleRecvB_run_eq_of_refuse _ _ hm hr, mem_support_pure_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [oracleRecvB_run_eq_of_accept _ _ hm hr, mem_support_pure_iff] at hw
    subst hw
    rcases keyOpt with _ | ⟨tI, key⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Invariants -/

/-- The uniform-randomness oracle preserves every predicate on the game state. -/
theorem oracleUnif_preservesInv (Inv : GameState StA StB I Rho → Prop) :
    QueryImpl.PreservesInv (oracleUnif StA StB I Rho) Inv :=
  fun t => StateT.preservesInv_monadLift ((QueryImpl.ofLift unifSpec ProbComp) t) Inv

/-- If the send and receive oracles preserve `Inv`, then so does every query of the correctness
game. -/
theorem sckaCorrectnessImpl_preservesInv [DecidableEq I]
    {Inv : GameState StA StB I Rho → Prop}
    (hSendA : QueryImpl.PreservesInv (oracleSendA scka) Inv)
    (hSendB : QueryImpl.PreservesInv (oracleSendB scka) Inv)
    (hRecvA : QueryImpl.PreservesInv (oracleRecvA scka) Inv)
    (hRecvB : QueryImpl.PreservesInv (oracleRecvB scka) Inv) :
    QueryImpl.PreservesInv (sckaCorrectnessImpl scka) Inv :=
  ((((oracleUnif_preservesInv Inv).add hSendA).add hSendB).add hRecvA).add hRecvB

/-- No query of the correctness game sets a false correctness flag back to true. -/
theorem sckaCorrectnessImpl_preserves_correct_eq_false [DecidableEq I] :
    QueryImpl.PreservesInv (sckaCorrectnessImpl scka)
      (fun s : GameState StA StB I Rho => s.correct = false) := by
  refine sckaCorrectnessImpl_preservesInv scka ?_ ?_ ?_ ?_
  · intro _ s hs z hz
    obtain ⟨out, -, rfl⟩ := (mem_support_oracleSendA_run_iff scka s z).1 hz
    rcases out with _ | ⟨_ | ⟨tI, key⟩, ρ, tsnd, stA'⟩ <;> simp only [hs, sendAUpdate,
        Bool.false_and]
  · intro _ s hs z hz
    obtain ⟨out, -, rfl⟩ := (mem_support_oracleSendB_run_iff scka s z).1 hz
    rcases out with _ | ⟨_ | ⟨tI, key⟩, ρ, tsnd, stB'⟩ <;> simp only [hs, sendBUpdate,
        Bool.false_and]
  · intro n s hs z hz
    rcases (mem_support_oracleRecvA_run_iff scka s n z).1 hz with
      ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, keyOpt, -, -, -, -, rfl⟩
    · exact hs
    · rfl
    · rcases keyOpt with _ | ⟨tI, key⟩ <;> simp only [recvAUpdate, hs, Bool.false_and]
  · intro n s hs z hz
    rcases (mem_support_oracleRecvB_run_iff scka s n z).1 hz with
      ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, keyOpt, -, -, -, -, rfl⟩
    · exact hs
    · rfl
    · rcases keyOpt with _ | ⟨tI, key⟩ <;> simp only [recvBUpdate, hs, Bool.false_and]

/-- The known-prefix check holds exactly when every positive epoch through `n` has a key. -/
theorem knownPrefix_eq_true_iff {key : ℕ → Option I} {n : ℕ} :
    knownPrefix key n = true ↔ ∀ t, 0 < t → t ≤ n → key t ≠ none := by
  rw [knownPrefix, List.all_eq_true]
  constructor
  · intro h t hpos hle
    have ht := h t (List.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
    simpa only [ne_eq, hpos.ne', decide_false, Bool.false_or, Option.isSome_iff_ne_none] using ht
  · intro h t ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [decide_true, Bool.true_or]
    · simpa only [hpos.ne', decide_false, Bool.false_or, Option.isSome_iff_ne_none, ne_eq] using
        h t hpos (Nat.lt_succ_iff.mp (List.mem_range.mp ht))

/-- `knownPrefix key n` holds when every epoch from `1` to `n` has a key. -/
theorem knownPrefix_eq_true {key : ℕ → Option I} {n : ℕ}
    (hkey : ∀ t, 0 < t → t ≤ n → key t ≠ none) :
    knownPrefix key n = true :=
  knownPrefix_eq_true_iff.2 hkey

/-- Assigning `some k` at any index preserves `knownPrefix key n`. -/
theorem knownPrefix_update_some {key : ℕ → Option I} {n : ℕ}
    (h : knownPrefix key n = true) (tI : ℕ) (k : I) :
    knownPrefix (Function.update key tI (some k)) n = true := by
  apply knownPrefix_eq_true
  intro t hpos hle
  by_cases ht : t = tI
  · subst t
    simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [Function.update_of_ne ht]
    exact knownPrefix_eq_true_iff.1 h t hpos hle

/-- If `key` has keys for exactly the epochs from `1` through `c`, then recording a key for epoch
`c + 1` gives keys for exactly the epochs from `1` through `c + 1`. -/
theorem update_succ_ne_none_iff {key : ℕ → Option I} {c : ℕ}
    (hkey : ∀ t, key t ≠ none ↔ 0 < t ∧ t ≤ c) (k : I) (t : ℕ) :
    Function.update key (c + 1) (some k) t ≠ none ↔ 0 < t ∧ t ≤ c + 1 := by
  by_cases ht : t = c + 1
  · subst t
    simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, lt_add_iff_pos_left,
        Order.lt_add_one_iff, zero_le, Std.le_refl, and_self]
  · rw [Function.update_of_ne ht, hkey t]
    omega

/-- A correctness query of `scka` raises the send count `nA + nB` by at most one if it is a send
query, and does not raise it otherwise. -/
theorem correctnessImpl_sends_step [DecidableEq I]
    (t : (sckaCorrectnessSpec Rho).Domain) (s : GameState StA StB I Rho)
    (z : (sckaCorrectnessSpec Rho).Range t × GameState StA StB I Rho)
    (hz : z ∈ support ((sckaCorrectnessImpl scka t).run s)) :
    z.2.nA + z.2.nB ≤ s.nA + s.nB + if isSendQuery t then 1 else 0 := by
  rcases t with ((((n | u) | u) | n) | n)
  · have hs : z.2 = s := oracleUnif_preservesInv (· = s) n s rfl z hz
    simp only [hs, isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, Std.le_refl]
  · cases u
    obtain ⟨out, _, rfl⟩ := (mem_support_oracleSendA_run_iff scka s z).mp hz
    rcases out with _ | ⟨_ | ⟨_, _⟩, _, _, _⟩
    · simp only [isSendQuery, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
    all_goals simp only [sendAUpdate, isSendQuery, ↓reduceIte]; omega
  · cases u
    obtain ⟨out, _, rfl⟩ := (mem_support_oracleSendB_run_iff scka s z).mp hz
    rcases out with _ | ⟨_ | ⟨_, _⟩, _, _, _⟩
    · simp only [isSendQuery, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
    all_goals simp only [sendBUpdate, isSendQuery, ↓reduceIte]; omega
  · rcases (mem_support_oracleRecvA_run_iff scka s n z).mp hz with
      ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _ | ⟨_, _⟩, _, _, _, _, rfl⟩
    all_goals simp only [isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, Std.le_refl,
        recvAUpdate]
  · rcases (mem_support_oracleRecvB_run_iff scka s n z).mp hz with
      ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _ | ⟨_, _⟩, _, _, _, _, rfl⟩
    all_goals simp only [isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero, Std.le_refl,
        recvBUpdate]

/-! ### Correctness from a potential bound -/

/-- If, from every supported initial game state, the expected indicator of a false correctness
flag after running `adv` is at most `B`, then `1 - Pr[correctnessExp scka adv = true] ≤ B`. -/
theorem correctness_error_le_of_wp_le [DecidableEq I] (adv : SCKACorrectnessAdversary Rho)
    (B : ℝ≥0∞)
    (h : ∀ ik ∈ support scka.initKeyGen, ∀ stA ∈ support (scka.initA ik),
      ∀ stB ∈ support (scka.initB ik),
        wp ((simulateQ (sckaCorrectnessImpl scka) adv).run (initGameState stA stB))
          (fun z => if z.2.correct then 0 else 1) ≤ B) :
    1 - Pr{let x ← correctnessExp scka adv}[x = true] ≤ B := by
  have hexp : correctnessExp scka adv =
      scka.initKeyGen >>= fun ik => scka.initA ik >>= fun stA => scka.initB ik >>= fun stB =>
        (fun z => z.2.correct) <$>
          (simulateQ (sckaCorrectnessImpl scka) adv).run (initGameState stA stB) := by
    simp only [correctnessExp, bind_pure_comp, map_eq_bind_pure_comp]
  have hle : Pr{let x ← correctnessExp scka adv}[x = false] ≤
      wp (correctnessExp scka adv) (fun b => if b then 0 else 1) := by
    exact prEvent_le_wp _ _ _ fun b hb => by simp only [hb, Bool.false_eq_true, ↓reduceIte,
        Std.le_refl]
  rw [← OracleComp.prEvent_eq_false_eq_one_sub]
  refine hle.trans ?_
  rw [hexp, wp_bind]
  refine wp_le_const_of_support _ fun ik hik => ?_
  rw [wp_bind]
  refine wp_le_const_of_support _ fun stA hA => ?_
  rw [wp_bind]
  refine wp_le_const_of_support _ fun stB hB => ?_
  rw [wp_map, Function.comp_def]
  exact h ik hik stA hA stB hB

/-- The distribution of the initial game state of the correctness game of `scka`. -/
def initDist : ProbComp (GameState StA StB I Rho) := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  return initGameState stA stB

/-- Let `s₀` be a game state. Then `s₀` is a supported initial game state of `scka` if and only
if `s₀ = initGameState stA stB` for a supported initial key `ik` and supported initial party
states `stA` and `stB` for `ik`. -/
theorem mem_support_initDist {s₀ : GameState StA StB I Rho} :
    s₀ ∈ support (initDist scka) ↔
      ∃ ik ∈ support scka.initKeyGen, ∃ stA ∈ support (scka.initA ik),
        ∃ stB ∈ support (scka.initB ik), initGameState stA stB = s₀ := by
  simp only [initDist, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, eq_comm]

/-- Let `adv` be a correctness adversary. Then `correctnessExp scka adv` runs `adv` from a game
state sampled by `initDist scka` and returns the correctness flag of the final state. -/
theorem correctnessExp_eq [DecidableEq I] (adv : SCKACorrectnessAdversary Rho) :
    correctnessExp scka adv = (fun z => z.2.correct) <$>
      (initDist scka >>= fun s₀ => (simulateQ (sckaCorrectnessImpl scka) adv).run s₀) := by
  simp only [correctnessExp, initDist, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]

/-- A potential bound for the correctness of `scka` with error `ε` per send: the generic
`OracleComp.PotentialBound` for the correctness oracles of `scka`, the initial distribution
`initDist scka`, the bad states with a false correctness flag, and the send queries as the counted
queries. -/
-- ANCHOR: PotentialBound
abbrev PotentialBound [DecidableEq I] (ε : ℝ≥0∞) :=
  OracleComp.PotentialBound (sckaCorrectnessImpl scka) (initDist scka)
    (fun s => s.correct = false) (fun t => isSendQuery (Rho := Rho) t = true) ε
-- ANCHOR_END: PotentialBound

/-- States obtainable by finitely many correctness queries from a possible initial state. -/
inductive Reachable [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    GameState StA StB I Rho → Prop where
  | init {s : GameState StA StB I Rho} (hs : s ∈ support (initDist scka)) : Reachable scka s
  | step {s : GameState StA StB I Rho} (hs : Reachable scka s)
      (t : (sckaCorrectnessSpec Rho).Domain) {z}
      (hz : z ∈ support ((sckaCorrectnessImpl scka t).run s)) : Reachable scka z.2

/-- Every invariant of the correctness game holds at every reachable state. -/
theorem Reachable.invariant [DecidableEq I] {scka : SCKAScheme ProbComp IK StA StB I Rho Rand}
    {s : GameState StA StB I Rho} (hs : Reachable scka s) {Inv : GameState StA StB I Rho → Prop}
    (init : ∀ u ∈ support (initDist scka), Inv u)
    (pres : QueryImpl.PreservesInv (sckaCorrectnessImpl scka) Inv) : Inv s := by
  induction hs with
  | init h => exact init _ h
  | step _ t hz ih => exact pres t _ ih _ hz

/-- Let `V` be a potential on game states that is `0` at every possible initial game state and at
least `1` when the correctness flag is false. Assume that, from every reachable game state, a send
query raises the expected potential by at most `ε` and other queries do not raise it. Then
`Reachable scka` and `V` form a potential bound for `scka` with error `ε`. -/
-- ANCHOR: PotentialBound_ofReachable
def PotentialBound.ofReachable [DecidableEq I] {ε : ℝ≥0∞}
    (V : GameState StA StB I Rho → ℝ≥0∞)
    (init : ∀ s ∈ support (initDist scka), V s = 0)
    (one_le : ∀ s, s.correct = false → 1 ≤ V s)
    (step : ∀ (t : (sckaCorrectnessSpec Rho).Domain) s, Reachable scka s →
      wp ((sckaCorrectnessImpl scka t).run s) (fun z => V z.2) ≤
        V s + if isSendQuery (Rho := Rho) t then ε else 0) :
    PotentialBound scka ε
-- ANCHOR_END: PotentialBound_ofReachable
    where
  Inv := Reachable scka
  V := V
  one_le := one_le
  init s hs := ⟨.init hs, init s hs⟩
  pres t _ hs _ hz := .step hs t hz
  step := step

/-- Let `Inv ik` be a predicate on game states for each initial key `ik`, and let `V` be a
potential on game states. Let `V` be at least `1` when the correctness flag is false, let every
initial game state for `ik` satisfy `Inv ik` and have potential `0`, let every query preserve each
`Inv ik`, and let a send query raise the expected potential by at most `ε` and other queries not
raise it, on states of `Inv ik`. Then `fun s => ∃ ik, Inv ik s` and `V` form a potential bound for
`scka` with error `ε`.

The existential hides the initial key: a state may satisfy `Inv ik` for several keys. The
correctness bound needs no more, because `V` and the step bound do not depend on the key. -/
def PotentialBound.ofKeyed [DecidableEq I] {ε : ℝ≥0∞}
    (Inv : IK → GameState StA StB I Rho → Prop) (V : GameState StA StB I Rho → ℝ≥0∞)
    (one_le : ∀ s : GameState StA StB I Rho, s.correct = false → 1 ≤ V s)
    (init : ∀ ik ∈ support scka.initKeyGen, ∀ stA ∈ support (scka.initA ik),
      ∀ stB ∈ support (scka.initB ik),
        Inv ik (initGameState stA stB) ∧ V (initGameState stA stB) = 0)
    (pres : ∀ ik, QueryImpl.PreservesInv (sckaCorrectnessImpl scka) (Inv ik))
    (step : ∀ ik (t : (sckaCorrectnessSpec Rho).Domain) s, Inv ik s →
      wp ((sckaCorrectnessImpl scka t).run s) (fun z => V z.2) ≤
        V s + if isSendQuery (Rho := Rho) t then ε else 0) :
    PotentialBound scka ε where
  Inv s := ∃ ik, Inv ik s
  V := V
  one_le := one_le
  init s₀ hs₀ := by
    obtain ⟨ik, hik, stA, hA, stB, hB, rfl⟩ := (mem_support_initDist scka).mp hs₀
    obtain ⟨hinv, h0⟩ := init ik hik stA hA stB hB
    exact ⟨⟨ik, hinv⟩, h0⟩
  pres t s₀ := fun ⟨ik, hs₀⟩ z hz => ⟨ik, pres ik t s₀ hs₀ z hz⟩
  step t s₀ := fun ⟨ik, hs₀⟩ => step ik t s₀ hs₀

/-- Let `pb` be a potential bound for `scka` with error `ε` per send. Then every adversary
`adv` with at most `q` send queries in total across both parties satisfies
`1 - Pr[correctnessExp scka adv = true] ≤ q · ε`. -/
-- ANCHOR: correctness_error_le_of_potential
theorem correctness_error_le_of_potential [DecidableEq I] {ε : ℝ≥0∞}
    (pb : PotentialBound scka ε)
    (adv : SCKACorrectnessAdversary Rho) (q : ℕ) (hq : SendQueryBound adv q) :
    1 - Pr{let x ← correctnessExp scka adv}[x = true] ≤ q * ε
-- ANCHOR_END: correctness_error_le_of_potential
    := by
  rw [← OracleComp.prEvent_eq_false_eq_one_sub, correctnessExp_eq]
  simpa only [prEvent_map, Function.comp_def] using pb.probEvent_bad_le adv q hq

end SCKAScheme

/-! ### Running the uniform-sampling oracle -/

namespace SCKAScheme

/-- The uniform-sampling oracle keeps the state. -/
lemma oracleUnif_run_eq {StA StB I Rho : Type} (n : ℕ) (s : GameState StA StB I Rho) :
    (SCKAScheme.oracleUnif StA StB I Rho n).run s =
      (fun x => (x, s)) <$> ((QueryImpl.ofLift unifSpec ProbComp) n) := by
  simp only [oracleUnif, QueryImpl.liftTarget, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply,
      QueryImpl.mk_apply, StateT.run_monadLift, monadLift_self, bind_pure_comp,
      map_eq_bind_pure_comp]

/-- `oracleUnif` commutes with any map `f` on game states. -/
theorem oracleUnif_run_map {StA StB I Rho : Type}
    (f : GameState StA StB I Rho → GameState StA StB I Rho) (n : ℕ)
    (s : GameState StA StB I Rho) :
    (oracleUnif StA StB I Rho n).run (f s) =
      Prod.map id f <$> (oracleUnif StA StB I Rho n).run s := by
  rw [oracleUnif_run_eq, oracleUnif_run_eq, Functor.map_map]
  rfl

end SCKAScheme
