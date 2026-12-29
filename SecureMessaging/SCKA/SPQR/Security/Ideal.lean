/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Security.Hybrids
public import SecureMessaging.SCKA.SPQR.Security.Invariant
public import SecureMessaging.SCKA.SPQR.Correctness
public import ToVCVio.OracleComp.EvalDist
public import ToVCVio.OracleComp.SimSemantics.StateT.BadFlag

/-!
# The ideal game of SPQR and its hybrids

This module defines the ideal game of the SPQR security proof, in which the encapsulation-key
sender of an epoch obtains the key recorded by its peer instead of decapsulating. It bounds the
indistinguishability advantage of an SCKA adversary by the distance between the first and the
last hybrid of this game.

**Games.** Let `scka := scheme P auth sampleInitKey`, and let `V := vuln P AuthState`.

- The *real game* `G_b` is the SCKA security game of `scka` with the challenge bit fixed to `b`
  (`indExpFixedBit scka adv b V V`).
- The *ideal game* `I_b` is `G_b` with SPQR run over the ideal operations of `Security.Basic`
  (`idealExp`).
- The *ideal hybrid* `H_i` is the ideal game in which an eligible challenge at an epoch `t`
  returns a uniform key if `t ≤ i`, and the epoch key that the parties output for `t` otherwise.
  Let `p_i := Pr[H_i = true]`.
- The *stopped game* `stoppedGame impl e adv ik` runs `adv` against the oracles `impl` from the
  initial game state of the initial key `ik`, and returns `false` at the first exposure of the
  epoch `e`.

**Main results.** Assume that the stream decoders are sound and that `adv` makes at most `q` sends
(`SCKAScheme.SecuritySendQueryBound adv q`). Let `ε` be the correctness error of the KEM.

- `|Pr[G_b = true] - Pr[I_b = true]| ≤ q · ε` (`security_correctness_endpoint_le`).
- A run of `G_b` ends with a failed correctness assertion with probability at most `q · ε`
  (`correctness_failure_le_security`).
- `Pr[H_q = true] = Pr[I_true = true]` (`prEvent_idealExp_hybrid_last`).
- `AdvInd_SCKA(scka, adv) ≤ |p_0 - p_q| / 2 + q · ε` (`security_ind_le_hybrid_gap`).

`Reduction.Reductions` expresses `p_0 - p_q` in terms of the experiments of three adversaries,
against the KEM, the key-derivation function `P.kdfOK`, and the authenticator.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic

namespace SPQR

open Chunked

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)

/-- The initial game state for the initial key `ik`. -/
def initState (ik : InitKey) : GameState P AuthState :=
  SCKAScheme.initGameState (initA P auth ik) (initB P auth ik)

/-- The *stopped game* of the security oracles `impl` at the epoch `e`: it runs `adv` against `impl`
from the initial game state of `ik`, and returns `false` at the first query that exposes `e`. -/
abbrev stoppedGame
    (impl : QueryImpl (securitySpec P AuthState) (StateT (GameState P AuthState) ProbComp))
    (e : ℕ) (adv : SecurityAdversary P AuthState) (ik : InitKey) : ProbComp Bool :=
  stoppedRun impl (SCKAScheme.isExposed e) adv (initState auth ik)

/-- The invariant of the SPQR correctness proof (`SPQR.Correctness`): `Braid.CorrectnessInv` of
the translated state, and `Ct1AckInv`. -/
def CorrectnessInv (ik : InitKey) (s : GameState P AuthState) : Prop :=
  Braid.CorrectnessInv (P := P.toBraid) auth ik s.toBraid ∧ Ct1AckInv s

/-! ### The failure flag and the score

The proof of `|Pr[G_b = true] - Pr[I_b = true]| ≤ q · ε` tracks the failure potential of the
correctness proof (`SPQR.Correctness`) with a flag, which is set once the potential reaches `1`.
-/

section Potential

variable [DecidableEq P.K] [DecidableEq P.EpochKey]

/-- The failure potential of the SPQR correctness proof: `Braid.failurePotential` of the
translated state. -/
noncomputable def failurePotential (s : GameState P AuthState) : ℝ≥0∞ :=
  Braid.failurePotential s.toBraid

open scoped Classical in
/-- The failure flag of the state `s`: whether `failurePotential s = 1`. -/
noncomputable def badPotential (s : GameState P AuthState) : Bool :=
  decide (failurePotential s = 1)

/-- The failure flag is unset exactly when the failure potential is not `1`. -/
private theorem badPotential_eq_false_iff (s : GameState P AuthState) :
    badPotential s = false ↔ failurePotential s ≠ 1 := by
  simp only [badPotential, decide_eq_false_iff_not, ne_eq]

/-- A state whose failure flag is unset has `correct = true`. -/
private theorem correct_of_badPotential_eq_false {s : GameState P AuthState}
    (h : badPotential s = false) : s.correct = true := by
  rw [badPotential_eq_false_iff] at h
  by_contra hc
  exact h (by simp only [failurePotential, Braid.failurePotential, toBraid_correct, hc,
      Bool.false_eq_true, ↓reduceIte])

/-- The score of a tracked state, which pairs a game state with a flag: `1` if the flag is set,
and the failure potential of the game state otherwise. -/
noncomputable def trackedScore (p : GameState P AuthState × Bool) : ℝ≥0∞ :=
  if p.2 then 1 else failurePotential p.1

/-- The score is at most `1`. -/
private theorem trackedScore_le_one (p : GameState P AuthState × Bool) : trackedScore p ≤ 1 := by
  unfold trackedScore
  split_ifs
  · exact le_rfl
  · exact Braid.failurePotential_le_one _

/-- A state paired with its own failure flag scores its failure potential. -/
private theorem trackedScore_bad (s : GameState P AuthState) :
    trackedScore (s, badPotential s) = failurePotential s := by
  unfold trackedScore badPotential
  by_cases h : failurePotential s = 1 <;> simp only [h, decide_true, ↓reduceIte, decide_false,
      Bool.false_eq_true]

/-- The failure potential does not depend on the set `exposed`. -/
private theorem failurePotential_exposed (s : GameState P AuthState) (exposed : Finset ℕ) :
    failurePotential { s with exposed := exposed } = failurePotential s := by
  cases s
  rfl

/-- The failure potential does not depend on the set `challenged`. -/
private theorem failurePotential_challenged (s : GameState P AuthState) (challenged : Finset ℕ) :
    failurePotential { s with challenged := challenged } = failurePotential s := by
  cases s
  rfl

/-- The failure potential of the initial game state is `0`. -/
private theorem failurePotential_initState (ik : InitKey) :
    failurePotential (initState auth ik) = 0 := by
  simp only [failurePotential, initState, toBraid_initGameState]
  simp only [Braid.failurePotential, SCKAScheme.initGameState, Braid.initA, Braid.initB, ↓reduceIte,
      Braid.currentEpochFailure, Braid.State.epoch, Braid.State.controlPosition, ne_eq,
      not_true_eq_false, Braid.pairFailure]

/-- The failure flag is unset at the initial game state. -/
private theorem badPotential_initState (ik : InitKey) : badPotential
    (initState auth ik) = false := by
  rw [badPotential_eq_false_iff, failurePotential_initState]
  exact zero_ne_one

/-- The tracked invariant holds at the initial tracked state. -/
private theorem tracked_initState_inv (ik : InitKey) :
    trackedInv (CorrectnessInv auth ik) badPotential (initState auth ik, false) :=
  Or.inr ⟨⟨Or.inr ⟨_, Braid.transcriptConsistent_initGameState (P := P.toBraid) auth ik⟩,
    ct1AckInv_initGameState auth ik⟩, badPotential_initState auth ik⟩

end Potential

/-! ### Replacing an update that no reachable state performs -/

section UpdateAt

/-- From a state whose epoch is not `t`, the leaking send over `authAt auth t U` is the leaking
send over `auth`. -/
private theorem sendRleakWith_authAt_of_ne (t : ℕ) (U : AuthState → AuthState)
    (ops : Ops P) {st : PartyState P AuthState} (h : st.epoch ≠ t) :
    sendRleakWith (authAt auth t U) ops st = sendRleakWith auth ops st := by
  cases st
  case headerReceived core dec =>
    simp only [PartyState.epoch] at h
    simp only [sendRleakWith, authAt_update_of_ne auth t U _ h, bind_pure_comp]
  all_goals rfl

/-- The version of `sendRleakWith_authAt_of_ne` for the receive. -/
private theorem recvWith_authAt_of_ne (t : ℕ) (U : AuthState → AuthState)
    (ops : Ops P) {st : PartyState P AuthState} (h : st.epoch ≠ t)
    (msg : Message P.Sym) :
    recvWith (authAt auth t U) ops st msg = recvWith auth ops st msg := by
  cases st
  case ekSentCt1Received core dec =>
    simp only [PartyState.epoch] at h
    obtain ⟨me, payload⟩ := msg
    cases payload
    case ct2 chunk =>
      by_cases hme : me = core.ep
      · subst hme
        simp only [recvWith, ↓reduceIte, recvCt2With, authAt_update_of_ne auth t U _ h,
            authAt_verifyCiphertext]
      · simp only [recvWith, hme, ↓reduceIte]
        rcases Nat.lt_or_gt_of_ne hme with hlt | hgt
        · simp only [recv, PartyState.epoch, hlt, ↓reduceIte]
        · simp only [recv, PartyState.epoch, not_lt.mpr hgt.le, ↓reduceIte, hgt]
    all_goals rfl
  all_goals
    obtain ⟨me, payload⟩ := msg
    cases payload <;> rfl

/-- Under `Inv auth s`, both parties have positive epochs. -/
private theorem Inv.epoch_pos {s : GameState P AuthState} (h : Inv auth s) (party : Bool) :
    0 < (s.stateAt party).epoch := by
  obtain ⟨⟨ik, T, hT⟩, -⟩ := h
  have := (Braid.TranscriptInv.pairBounds (P := P.toBraid) auth hT party).2.2.1
  simpa only [gt_iff_lt, GameState.toBraid_stateAt, PartyState.toBraid_epoch] using this

end UpdateAt

/-! ### The games -/

section Games

/-- The scheme of the ideal game at the game state `s`: SPQR over `idealOps (Ops.real P) s`, where
the generator of an epoch obtains the key that its peer recorded in `s` instead of decapsulating. -/
abbrev idealSchemeOf (s : GameState P AuthState) :=
  schemeWith auth (idealOps (Ops.real P) s) sampleInitKey

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey]

/-- The oracles of the real game `G_b`: the security oracles of the constant scheme assignment
`fun _ => scheme P auth sampleInitKey`, with the constant challenge mode `b`. -/
abbrev realImpl (b : Bool) :=
  SCKAScheme.modeImpl (fun _ : GameState P AuthState => scheme P auth sampleInitKey)
    (vuln P AuthState) (vuln P AuthState) (fun _ => b)

/-- The oracles of the ideal game `I_mode`, for the challenge mode `mode`. -/
abbrev idealImpl (mode : ℕ → Bool) :=
  SCKAScheme.modeImpl (idealSchemeOf auth sampleInitKey) (vuln P AuthState)
    (vuln P AuthState) mode

/-- The ideal game `I_mode`: it draws `ik ← sampleInitKey` and runs `adv` against
`idealImpl mode` from `initState auth ik`. -/
def idealExp (mode : ℕ → Bool) (adv : SecurityAdversary P AuthState) : ProbComp Bool := do
  let ik ← sampleInitKey
  (simulateQ (idealImpl auth sampleInitKey mode) adv).run' (initState auth ik)

/-- The stopped hybrid: the stopped game at the epoch `e` of the oracles
`idealImpl (hybridMode i)` of the ideal hybrid `H_i`. -/
def stoppedHybridExp (adv : SecurityAdversary P AuthState) (i e : ℕ) (ik : InitKey) :
    ProbComp Bool :=
  stoppedGame auth (idealImpl auth sampleInitKey (SCKAScheme.hybridMode i)) e adv ik

/-- The security oracles of `G_b` are `realImpl b`. -/
private theorem sckaSecurityImpl_eq_realImpl (b : Bool) :
    SCKAScheme.sckaSecurityImpl b (vuln P AuthState) (vuln P AuthState)
      (scheme P auth sampleInitKey) = realImpl auth sampleInitKey b := by
  refine QueryImpl.ext fun t => ?_
  funext s
  rw [SCKAScheme.sckaSecurityImpl_eq_securityImplOf]
  exact (SCKAScheme.securityImplAt_run (fun _ => scheme P auth sampleInitKey)
    (SCKAScheme.challOf fun _ => b) (vuln P AuthState) (vuln P AuthState) t s).symm

/-- `G_b` draws `ik ← sampleInitKey` and runs `adv` against `realImpl b` from
`initState auth ik`. -/
private theorem indExpFixedBit_eq (b : Bool) (adv : SecurityAdversary P AuthState) :
    SCKAScheme.indExpFixedBit (scheme P auth sampleInitKey) adv b
        (vuln P AuthState) (vuln P AuthState) =
      (do
        let ik ← sampleInitKey
        (simulateQ (realImpl auth sampleInitKey b) adv).run' (initState auth ik)) := by
  unfold SCKAScheme.indExpFixedBit
  rw [sckaSecurityImpl_eq_realImpl]
  refine bind_congr fun ik => ?_
  rw [show (scheme P auth sampleInitKey).initA ik = pure (initA P auth ik) from rfl,
    show (scheme P auth sampleInitKey).initB ik = pure (initB P auth ik) from rfl,
    pure_bind, pure_bind, StateT.run'_eq, map_eq_bind_pure_comp]
  exact bind_congr fun res => rfl

include hSound in
/-- Every query of `realImpl b` preserves `CorrectnessInv auth ik`. -/
private theorem realImpl_preserves_correctnessInv (ik : InitKey) (b : Bool) :
    QueryImpl.PreservesInv (realImpl auth sampleInitKey b) (CorrectnessInv auth ik) :=
  SCKAScheme.securityImplAt_preservesInv _ _ _ _ (CorrectnessInv auth ik)
    (fun _ X Y hs => ⟨hs.1.imp_right fun ⟨T, hT⟩ => ⟨T, hT.setFlags X Y⟩, hs.2⟩)
    (fun _ st => scheme_sendArleak_forget auth sampleInitKey st)
    (fun _ st => scheme_sendArleak_forget auth sampleInitKey st)
    (SCKAScheme.challOf_recordsChallenges _)
    (fun s hs t res hres => correctnessImpl_preserves_correctnessInv auth sampleInitKey
      hSound.hdr hSound.ek hSound.ct1 hSound.ct2 ik t s hs res hres)

include hSound in
/-- If the stream decoders are sound, every query of the ideal game preserves `Inv auth`. -/
theorem idealImpl_preservesInv (mode : ℕ → Bool) :
    QueryImpl.PreservesInv (idealImpl auth sampleInitKey mode) (Inv auth) :=
  SCKAScheme.securityImplAt_preservesInv _ _ _ _ (Inv auth)
    (fun _ X Y hs => hs.with_bookkeeping auth X Y)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (SCKAScheme.challOf_recordsChallenges _)
    (fun s hs t res hres => idealCorrectness_preserves_at auth sampleInitKey hSound
      (opsPossible_real) s hs t res hres)

/-- From a state `s` with `Inv auth s`, every query of the ideal game over `authAt auth 0 U` is the
query over `auth`, because both parties have positive epochs. -/
private theorem idealImpl_authAt_zero_run_eq (U : AuthState → AuthState) (mode : ℕ → Bool)
    (q : (securitySpec P AuthState).Domain) (s : GameState P AuthState) (hs : Inv auth s) :
    (idealImpl (authAt auth 0 U) sampleInitKey mode q).run s =
      (idealImpl auth sampleInitKey mode q).run s := by
  have hA : s.stA.epoch ≠ 0 := (Inv.epoch_pos auth hs true).ne'
  have hB : s.stB.epoch ≠ 0 := (Inv.epoch_pos auth hs false).ne'
  apply SCKAScheme.securityImplAt_congr (R := fun {_} => Eq) (hrefl := fun _ => rfl)
  · exact fun _ => by
      simp only [idealSchemeOf, schemeWith, sendWith, sendRleakWith_authAt_of_ne auth 0 U _ hA]
  · exact fun _ => by
      simp only [idealSchemeOf, schemeWith, sendWith, sendRleakWith_authAt_of_ne auth 0 U _ hB]
  · intro n _ ρ tsnd _
    simp only [idealSchemeOf, schemeWith, recvSCKAWith, recvWith_authAt_of_ne auth 0 U _ hA]
  · intro n _ ρ tsnd _
    simp only [idealSchemeOf, schemeWith, recvSCKAWith, recvWith_authAt_of_ne auth 0 U _ hB]
  · exact fun _ => SCKAScheme.oracleSendArleak_run_congr _ _ _ s (by
      simp only [idealSchemeOf, schemeWith, sendRleakWith_authAt_of_ne auth 0 U _ hA])
  · exact fun _ => SCKAScheme.oracleSendBrleak_run_congr _ _ _ s (by
      simp only [idealSchemeOf, schemeWith, sendRleakWith_authAt_of_ne auth 0 U _ hB])

include hSound in
/-- If the stream decoders are sound, replacing the update of `auth` at the epoch `0` preserves the
acceptance probability of the ideal game from `initState auth ik`, stopped by any test `stop`. -/
theorem prEvent_stoppedRun_idealImpl_authAt_zero (U : AuthState → AuthState) (mode : ℕ → Bool)
    (stop : GameState P AuthState → Bool) (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← (stoppedRun (idealImpl (authAt auth 0 U) sampleInitKey mode) stop adv
      (initState (authAt auth 0 U) ik))}[x = true] =
    Pr{let x ← (stoppedRun (idealImpl auth sampleInitKey mode) stop adv
      (initState auth ik))}[x = true] :=
  prEvent_stoppedRun_eq_of_query_eq _ _ stop (Inv auth)
    (idealImpl_preservesInv auth sampleInitKey hSound mode)
    (fun q s hs => idealImpl_authAt_zero_run_eq auth sampleInitKey U mode q s hs) adv _
    (Inv_initGameState auth ik)

include hSound in
/-- If the stream decoders are sound and `adv` makes at most `q` sends, the last ideal hybrid `H_q`
accepts as often as the ideal game `I_true`, whose eligible challenges all return uniform keys. -/
theorem prEvent_idealExp_hybrid_last (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    Pr{let x ← idealExp auth sampleInitKey (SCKAScheme.hybridMode q) adv}[x = true] =
      Pr{let x ← idealExp auth sampleInitKey (fun _ => true) adv}[x = true] := by
  simp only [idealExp, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun ik _ => ?_
  exact SCKAScheme.prEvent_hybridImpl_last_eq _ _ _ (Inv auth)
    (idealImpl_preservesInv auth sampleInitKey hSound)
    (fun s hs t hk => hs.keys_le_sends auth t hk) adv q hq (initState auth ik)
    (Inv_initGameState auth ik) rfl

/-! ### The real game and the ideal game -/

section Endpoints

variable [DecidableEq P.K]

include hSound in
/-- From a state `s` with `CorrectnessInv auth ik s` whose failure flag is unset, `realImpl b` and
`idealImpl (fun _ => b)` answer every query with the same computation. -/
private theorem realImpl_run_eq_ideal (ik : InitKey) (b : Bool)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState)
    (hs : CorrectnessInv auth ik s) (hflag : badPotential s = false) :
    (realImpl auth sampleInitKey b t).run s =
      (idealImpl auth sampleInitKey (fun _ => b) t).run s := by
  have hpot : failurePotential s ≠ 1 := (badPotential_eq_false_iff s).mp hflag
  have hcorrect := correct_of_badPotential_eq_false hflag
  obtain ⟨T, hT⟩ := hs.1.resolve_left (by simp only [toBraid_correct, hcorrect, Bool.true_eq_false,
      not_false_eq_true])
  have hcur : Braid.currentEpochFailure s.toBraid ≠ 1 := by
    simpa only [ne_eq, failurePotential, Braid.failurePotential, toBraid_correct, hcorrect,
        ↓reduceIte] using hpot
  have hdec := Braid.decaps_eq_of_currentEpochFailure_ne_one (P := P.toBraid) auth hT hcur
  apply SCKAScheme.securityImplAt_congr (R := fun {_} => Eq) (hrefl := fun _ => rfl)
  · exact fun _ => by
      simp only [scheme, idealSchemeOf, schemeWith, sendWith_idealOps, sendWith_real]
  · exact fun _ => by
      simp only [scheme, idealSchemeOf, schemeWith, sendWith_idealOps, sendWith_real]
  · intro n _ ρ tsnd hentry
    exact (recvSCKAWith_eq_recvSCKA auth _ _ _
      (recvWith_idealOps_eq_recv auth hSound (Ops.real P) (fun _ => rfl)
        hT true hentry (hdec true))).symm
  · intro n _ ρ tsnd hentry
    exact (recvSCKAWith_eq_recvSCKA auth _ _ _
      (recvWith_idealOps_eq_recv auth hSound (Ops.real P) (fun _ => rfl)
        hT false hentry (hdec false))).symm
  · exact fun _ => SCKAScheme.oracleSendArleak_run_congr _ _ _ s (by
      simp only [scheme, idealSchemeOf, schemeWith, sendRleakWith_idealOps, sendRleakWith_real])
  · exact fun _ => SCKAScheme.oracleSendBrleak_run_congr _ _ _ s (by
      simp only [scheme, idealSchemeOf, schemeWith, sendRleakWith_idealOps, sendRleakWith_real])

include hSound in
/-- The tracked oracles of `realImpl b` preserve
`trackedInv (CorrectnessInv auth ik) badPotential`. -/
private theorem tracked_realImpl_preserves (ik : InitKey) (b : Bool) :
    QueryImpl.PreservesInv (trackedImpl (realImpl auth sampleInitKey b) badPotential)
      (trackedInv (CorrectnessInv auth ik) badPotential) :=
  trackedImpl_preserves _ _ _ fun t s hs _ res hres =>
    realImpl_preserves_correctnessInv auth sampleInitKey hSound ik b t s hs res hres

include hSound in
/-- Under the tracked invariant, a query of the tracked oracles of `realImpl b` raises the expected
score by at most `ε` if it is an ordinary or leaking send, and does not raise it otherwise. -/
private theorem tracked_realImpl_score_step_le (ik : InitKey) (b : Bool)
    (t : (securitySpec P AuthState).Domain) (p : GameState P AuthState × Bool)
    (hp : trackedInv (CorrectnessInv auth ik) badPotential p) :
    wp ((trackedImpl (realImpl auth sampleInitKey b) badPotential t).run p)
        (fun res => trackedScore res.2) ≤
      trackedScore p + if SCKAScheme.sckaSecuritySpec.isSendQuery t then
        P.det.toKEM.correctnessError ProbCompRuntime.probComp else 0 := by
  by_cases hbad : p.2 = true
  · refine le_trans (wp_le_const_of_support _ fun res _ => trackedScore_le_one res.2) ?_
    simp only [trackedScore, hbad, ↓reduceIte, self_le_add_right]
  have hfalse : p.2 = false := Bool.eq_false_iff.mpr hbad
  have hs : CorrectnessInv auth ik p.1 := by
    rcases hp with hp | hp
    · exact absurd hp hbad
    · exact hp.1
  have hpEq : p = (p.1, false) := Prod.ext rfl hfalse
  rw [hpEq]
  -- On the unflagged part, the tracked score of a successor is its failure potential.
  have hrun : wp ((trackedImpl (realImpl auth sampleInitKey b) badPotential t).run
        (p.1, false)) (fun res => trackedScore res.2) =
      wp ((realImpl auth sampleInitKey b t).run p.1)
        (fun res => failurePotential res.2) := by
    change wp (do
      let y ← (realImpl auth sampleInitKey b t).run p.1
      pure (y.1, (y.2, false || badPotential y.2))) _ = _
    rw [bind_pure_comp, wp_map]
    congr 1
    funext y
    simp only [Function.comp_apply, Bool.false_or, trackedScore_bad]
  rw [hrun]
  simp only [trackedScore, Bool.false_eq_true, ↓reduceIte]
  rw [SCKAScheme.securityImplAt_run]
  rcases t with (((((t | u) | u) | t) | u) | u)
  · rw [SCKAScheme.sckaSecuritySpec.isSendQuery_OCorrectness]
    exact wp_failurePotential_query_le auth sampleInitKey hSound.hdr hSound.ek hSound.ct1 hSound.ct2
      ik t p.1 hs.1 hs.2
  · cases u
    simp only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte]
    refine SCKAScheme.oracleSendArleak_wp_le (scheme P auth sampleInitKey) _
      (scheme_sendArleak_forget auth sampleInitKey) p.1 ((vuln P AuthState).rleak p.1.stA .none)
      (fun _ _ _ _ _ _ => rfl)
      failurePotential failurePotential_exposed _ le_self_add ?_
    simpa only [failurePotential, add_apply_inl, add_apply_inr, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, SCKAScheme.isSendQuery, ↓reduceIte] using
      wp_failurePotential_query_le auth sampleInitKey hSound.hdr hSound.ek hSound.ct1 hSound.ct2 ik
        SCKAScheme.sckaCorrectnessSpec.OSendA p.1 hs.1 hs.2
  · cases u
    simp only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte]
    refine SCKAScheme.oracleSendBrleak_wp_le (scheme P auth sampleInitKey) _
      (scheme_sendArleak_forget auth sampleInitKey) p.1 ((vuln P AuthState).rleak p.1.stB .none)
      (fun _ _ _ _ _ _ => rfl)
      failurePotential failurePotential_exposed _ le_self_add ?_
    simpa only [failurePotential, add_apply_inl, add_apply_inr, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, SCKAScheme.isSendQuery, ↓reduceIte] using
      wp_failurePotential_query_le auth sampleInitKey hSound.hdr hSound.ek hSound.ct1 hSound.ct2 ik
        SCKAScheme.sckaCorrectnessSpec.OSendB p.1 hs.1 hs.2
  all_goals
    simp only [SCKAScheme.sckaSecuritySpec.isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine wp_le_const_of_support _ fun res hres => le_of_eq ?_
  · exact SCKAScheme.oracleChall_preservesInv b (fun u => failurePotential u = failurePotential p.1)
      (fun u C h => (failurePotential_challenged u C).trans h) t p.1 rfl res hres
  · exact SCKAScheme.oracleCorruptA_preservesInv (vuln P AuthState).corrupt
      (fun u => failurePotential u = failurePotential p.1)
      (fun u E h => (failurePotential_exposed u E).trans h) u p.1 rfl res hres
  · exact SCKAScheme.oracleCorruptB_preservesInv (vuln P AuthState).corrupt
      (fun u => failurePotential u = failurePotential p.1)
      (fun u E h => (failurePotential_exposed u E).trans h) u p.1 rfl res hres

include hSound in
/-- The run of `adv` against the tracked oracles of `realImpl b` from `(initState auth ik, false)`
ends with the flag set with probability at most `q · ε`. -/
private theorem tracked_realImpl_bad_le (ik : InitKey) (b : Bool)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    Pr{let res ← ((simulateQ (trackedImpl (realImpl auth sampleInitKey b) badPotential) adv).run
        (initState auth ik, false))}[res.2.2 = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp := by
  have h := tracked_bad_le_of_score_step (realImpl auth sampleInitKey b) badPotential
    (CorrectnessInv auth ik) trackedScore
    (fun t => SCKAScheme.sckaSecuritySpec.isSendQuery t = true)
    (P.det.toKEM.correctnessError ProbCompRuntime.probComp)
    (fun x hx => by simp only [trackedScore, hx, ↓reduceIte, Std.le_refl])
    (tracked_realImpl_preserves auth sampleInitKey hSound ik b)
    (tracked_realImpl_score_step_le auth sampleInitKey hSound ik b)
    adv q hq (initState auth ik) (tracked_initState_inv auth ik)
  rwa [show trackedScore (initState auth ik, false) = 0 by
    simp only [trackedScore, Bool.false_eq_true, ↓reduceIte,
        failurePotential_initState], zero_add] at h

include hSound in
/-- Correctness in the security game. If the stream decoders are sound and `adv` makes at most `q`
sends, then for each challenge bit `b` and initial key `ik`, the run of `adv` in `G_b` from
`initState auth ik` ends with `correct = false` with probability at most `q · ε`. -/
-- ANCHOR: SPQR_correctness_failure_le_security
theorem correctness_failure_le_security (b : Bool) (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) (ik : InitKey) :
    Pr{let res ← (simulateQ (SCKAScheme.sckaSecurityImpl b (vuln P AuthState)
        (vuln P AuthState) (scheme P auth sampleInitKey)) adv).run
        (initState auth ik)}[res.2.correct = false] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: SPQR_correctness_failure_le_security
    := by
  rw [sckaSecurityImpl_eq_realImpl]
  refine (prEvent_not_good_le_tracked_bad (realImpl auth sampleInitKey b) badPotential
    (fun s => CorrectnessInv auth ik s ∧ s.correct = true) (fun s => s.correct)
    (fun _ hs => hs.2) ?_ adv (initState auth ik) ?_).trans
    (tracked_realImpl_bad_le auth sampleInitKey hSound ik b adv q hq)
  · intro t p hp res hres
    rcases tracked_realImpl_preserves auth sampleInitKey hSound ik b t p
        (hp.imp_right fun h => ⟨h.1.1, h.2⟩) res hres with
      hflag | ⟨hinv, hbad⟩
    · exact Or.inl hflag
    · exact Or.inr ⟨⟨hinv, correct_of_badPotential_eq_false hbad⟩, hbad⟩
  · exact (tracked_initState_inv auth ik).imp_right fun h => ⟨⟨h.1, rfl⟩, h.2⟩

include hSound in
/-- For every initial key `ik`, the acceptance probabilities of `realImpl b` and
`idealImpl (fun _ => b)` from `initState auth ik` differ by at most `q · ε`. -/
private theorem security_correctness_endpoint_le_at (b : Bool)
    (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) (ik : InitKey) :
    Pr{let x ← ((simulateQ (realImpl auth sampleInitKey b) adv).run'
        (initState auth ik))}[x = true] ≤
      Pr{let x ← ((simulateQ (idealImpl auth sampleInitKey (fun _ => b)) adv).run'
        (initState auth ik))}[x = true] +
        (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp ∧
    Pr{let x ← ((simulateQ (idealImpl auth sampleInitKey (fun _ => b)) adv).run'
        (initState auth ik))}[x = true] ≤
      Pr{let x ← ((simulateQ (realImpl auth sampleInitKey b) adv).run'
          (initState auth ik))}[x = true] +
        (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp := by
  have hbad := tracked_realImpl_bad_le auth sampleInitKey hSound ik b adv q hq
  have h := prEvent_simulateQ_run'_bounds_of_tracked (realImpl auth sampleInitKey b)
    (idealImpl auth sampleInitKey (fun _ => b)) badPotential (CorrectnessInv auth ik)
    (tracked_realImpl_preserves auth sampleInitKey hSound ik b)
    (fun t u hu hflag => realImpl_run_eq_ideal auth sampleInitKey hSound ik b t u hu hflag)
    adv (· = true) (initState auth ik) (tracked_initState_inv auth ik)
  exact ⟨h.1.trans (add_le_add le_rfl hbad), h.2.trans (add_le_add le_rfl hbad)⟩

include hSound in
/-- If the stream decoders are sound and `adv` makes at most `q` sends, then
`|Pr[G_b = true] - Pr[I_b = true]| ≤ q · ε`, where `ε` is the correctness error of the KEM. -/
theorem security_correctness_endpoint_le (b : Bool) (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    |(Pr{let x ← (SCKAScheme.indExpFixedBit (scheme P auth sampleInitKey) adv b
        (vuln P AuthState) (vuln P AuthState))}[x = true]).toReal -
      (Pr{let x ← idealExp auth sampleInitKey (fun _ => b) adv}[x = true]).toReal| ≤
      (q : ℝ) * (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal := by
  rw [indExpFixedBit_eq, idealExp]
  have hfin : (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp ≠ ∞ :=
    ENNReal.mul_ne_top (by simp only [ne_eq, natCast_ne_top,
        not_false_eq_true]) (ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top))
  have h := abs_toReal_prEvent_bind_sub_le sampleInitKey _ _ (· = true) _ hfin
    (fun ik _ => (security_correctness_endpoint_le_at auth sampleInitKey hSound b adv q hq ik).1)
    (fun ik _ => (security_correctness_endpoint_le_at auth sampleInitKey hSound b adv q hq ik).2)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h

include hSound in
/-- If the stream decoders are sound and `adv` makes at most `q` sends, then, for the correctness
error `ε` of the KEM, `AdvInd_SCKA(scka, adv) ≤ |Pr[H_0 = true] - Pr[H_q = true]| / 2 + q · ε`. -/
theorem security_ind_le_hybrid_gap (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    SCKAScheme.sckaIndAdvantage (scheme P auth sampleInitKey) adv (vuln P AuthState)
        (vuln P AuthState) ≤
      |(Pr{let x ← (idealExp auth sampleInitKey (SCKAScheme.hybridMode 0)
          adv)}[x = true]).toReal -
        (Pr{let x ← (idealExp auth sampleInitKey (SCKAScheme.hybridMode q)
            adv)}[x = true]).toReal| / 2 +
        (q : ℝ) * (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal := by
  rw [SCKAScheme.hybridMode_zero, prEvent_idealExp_hybrid_last auth sampleInitKey hSound adv q hq,
    abs_sub_comm]
  exact SCKAScheme.sckaIndAdvantage_le_of_abs_sub_le _ adv _ _
    (fun b => (Pr{let x ← idealExp auth sampleInitKey (fun _ => b) adv}[x = true]).toReal) _
    fun b => security_correctness_endpoint_le auth sampleInitKey hSound b adv q hq

end Endpoints

end Games

end SPQR
