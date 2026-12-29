/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Security.CorrectnessOracles
public import SecureMessaging.SCKA.OppUniKEM.Security.Invariant
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Reduction.Projection
public import ToVCVio.OracleComp.SimSemantics.StateT.BadFlag

/-!
# Opp-UniKEM correctness-error endpoints

For a challenge mode `mode`, the *ideal game* `idealSecurityExp … mode adv` runs Opp-UniKEM
security with challenges answered under `mode` and party A's decapsulation replaced by party B's
recorded key `s.keyB s.stA.t`. For a fixed challenge bit `b`,
`I_b := idealSecurityExp … (fun _ => b) adv` and `G_b := SCKAScheme.indExpFixedBit … adv b …`
satisfy (`security_correctness_endpoint_le`):

`|Pr[G_b = true] - Pr[I_b = true]| ≤ q · ε`

whenever the erasure codes are correct and `SCKAScheme.SecuritySendQueryBound adv q` holds, where
`ε` is `kem.correctnessError`.
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme ErasureCodePayload ENNReal
open OracleComp.ProgramLogic

universe u

namespace oppUniKemCKA

/-! ## Ideal game -/

section

variable {m : Type → Type u} [Monad m] {K PK SK C Sym : Type}

/-- Variant of the Opp-UniKEM scheme `scheme` in which party A's receive algorithm invokes a
given deterministic decapsulation function `decapsDet : SK → C → Option K`; all other protocol
algorithms are unchanged. -/
def schemeWithDecaps (kem : KEMScheme m K PK SK C) (onoff : kem.OnOffStructure)
  [DecidableEq Sym]
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (decapsDet : SK → C → Option K) :
    SCKAScheme m Unit (StA onoff Sym) (StB onoff Sym) K (Message Sym)
      (SendRand leak.KeygenRand leak.OffRand leak.OnRand) :=
  { scheme kem onoff hDet ecEk ecCt0 ecCt1 leak with
    recvA := recvA kem onoff decapsDet ecCt0 ecCt1 }

end

namespace Security

open Reduction.Internal

variable {K PK SK C Sym : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
  (hDet : kem.DeterministicDecaps)
variable (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
variable (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
variable (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
variable (leak : kem.OnOffRandLeak onoff)

section IdealGame

include hDet in
/-- Party A's receive oracle in the ideal game.

When invoked on message index `n` in game state `s`, this oracle executes `SCKAScheme.oracleRecvA`
except that decapsulation is replaced by looking up party B's recorded key `s.keyB s.stA.t` for
A's current epoch (`none` if no key is recorded). -/
@[simps -isSimp]
def oracleRecvAIdeal [DecidableEq K] [DecidableEq Sym] :
    QueryImpl (ℕ →ₒ Option (ℕ × Option ℕ))
      (StateT (GameState onoff Sym) ProbComp) :=
  ⟨fun n => do
    let s ← (get : StateT
      (GameState onoff Sym) ProbComp
      (GameState onoff Sym))
    (SCKAScheme.oracleRecvA (schemeWithDecaps kem onoff hDet ecEk ecCt0 ecCt1 leak
      (fun _ _ => s.keyB s.stA.t)) n)⟩

include hCt0 hCt1 in
/-- Assuming the ciphertext erasure codes are correct, party A's ideal receive oracle
`oracleRecvAIdeal` preserves `reachableInv`. -/
theorem oracleRecvAIdeal_preserves_reachableInv [DecidableEq K] [DecidableEq Sym] :
    QueryImpl.PreservesInv (oracleRecvAIdeal kem onoff hDet ecEk ecCt0 ecCt1 leak)
      (reachableInv kem onoff ecEk ecCt0 ecCt1) := by
  intro n s hs res hres
  exact oracleRecvA_preserves_reachableInv_of_recv kem onoff ecEk ecCt0 hCt0
    ecCt1 hCt1 ecCt1.ec.nchunk_pos
    (schemeWithDecaps kem onoff hDet ecEk ecCt0 ecCt1 leak (fun _ _ => s.keyB s.stA.t))
    (fun _ _ => s.keyB s.stA.t) rfl n s hs (fun _ _ _ _ _ _ _ hk => hk) res hres

/-- Party A's ideal receive oracle `oracleRecvAIdeal` preserves `sendEpochInv`. -/
theorem oracleRecvAIdeal_preserves_sendEpochInv [DecidableEq K] [DecidableEq Sym] :
    QueryImpl.PreservesInv (oracleRecvAIdeal kem onoff hDet ecEk ecCt0 ecCt1 leak)
      sendEpochInv := by
  intro n s hs res hres
  exact oracleRecvA_preserves_sendEpochInv_of_recv kem onoff ecCt0 ecCt1
    (schemeWithDecaps kem onoff hDet ecEk ecCt0 ecCt1 leak (fun _ _ => s.keyB s.stA.t))
    (fun _ _ => s.keyB s.stA.t) rfl n s hs res hres

section

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

include hDet in
/-- The SCKA correctness oracle implementation in which party A's receive oracle is replaced by
`oracleRecvAIdeal`. -/
def idealCorrectnessImpl :
    QueryImpl (SCKAScheme.sckaCorrectnessSpec (Message Sym))
      (StateT (GameState onoff Sym) ProbComp) :=
  let scka := scheme kem onoff hDet ecEk ecCt0 ecCt1 leak
  SCKAScheme.oracleUnif (StA onoff Sym) (StB onoff Sym) K (Message Sym)
    + SCKAScheme.oracleSendA scka + SCKAScheme.oracleSendB scka
    + oracleRecvAIdeal kem onoff hDet ecEk ecCt0 ecCt1 leak + SCKAScheme.oracleRecvB scka

include hDet in
/-- Security oracle implementation for the ideal game under challenge mode `mode : ℕ → Bool`. -/
def idealSecurityImpl
    (mode : ℕ → Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (GameState onoff Sym) ProbComp) :=
  SCKAScheme.securityImplOf (idealCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak)
    (SCKAScheme.challOf mode)
    (exposureA kem onoff leak) (exposureB kem onoff leak)
    (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)

include hDet in
/-- The ideal security experiment: executes `adv` against `idealSecurityImpl … mode` starting from
the initial game state. -/
def idealSecurityExp
    (mode : ℕ → Bool) (adv : SecurityAdversary leak Sym) : ProbComp Bool :=
  (simulateQ (idealSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak mode) adv).run'
    (Reduction.Internal.initialGame kem onoff)

omit [SampleableType K] in
/-- Evaluated at state `s`, `idealCorrectnessImpl` coincides with `sckaCorrectnessImpl` instantiated
on `schemeWithDecaps` using the constant lookup `fun _ _ => s.keyB s.stA.t`. -/
private theorem idealCorrectnessImpl_run_eq
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (s : GameState onoff Sym) :
    (idealCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak t).run s =
      (SCKAScheme.sckaCorrectnessImpl (schemeWithDecaps kem onoff hDet ecEk ecCt0 ecCt1 leak
        (fun _ _ => s.keyB s.stA.t)) t).run s := by
  rcases t with ((((n | u) | u) | n) | n) <;> rfl

omit [SampleableType K] in
/-- Ideal correctness queries leave `exposed` and `challenged` unchanged. -/
private theorem idealCorrectnessImpl_securitySets_eq
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (s : GameState onoff Sym)
    (res : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Range t ×
      GameState onoff Sym)
    (hres : res ∈ support ((idealCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak t).run s)) :
    res.2.exposed = s.exposed ∧ res.2.challenged = s.challenged := by
  rw [idealCorrectnessImpl_run_eq] at hres
  exact SCKAScheme.correctnessImpl_securitySets_eq _ t s res hres

omit [SampleableType K] in
include hEk hCt0 hCt1 in
/-- Assuming the erasure codes are correct, every query of `idealCorrectnessImpl` preserves
`reachableInv`. -/
theorem idealCorrectnessImpl_preserves_reachableInv :
    QueryImpl.PreservesInv (idealCorrectnessImpl kem onoff hDet ecEk ecCt0 ecCt1 leak)
      (reachableInv kem onoff ecEk ecCt0 ecCt1) := by
  intro t s hs res hres
  rcases t with ((((n | u) | u) | n) | n)
  · exact SCKAScheme.oracleUnif_preservesInv _ n s hs res hres
  · exact oracleSendA_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt1 leak
      ecEk.ec.nchunk_pos u s hs res hres
  · exact oracleSendB_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt0.ec.nchunk_pos
      ecCt1 ecCt1.ec.nchunk_pos leak u s hs res hres
  · exact oracleRecvAIdeal_preserves_reachableInv kem onoff hDet ecEk ecCt0 hCt0 ecCt1 hCt1
      leak n s hs res hres
  · exact oracleRecvB_preserves_reachableInv kem onoff hDet ecEk hEk ecEk.ec.nchunk_pos
      ecCt0 ecCt1 leak n s hs res hres

end

/-- Two decapsulation functions give equal A-receives when they agree on reached ciphertexts. -/
private theorem recvA_eq_of_decaps_agrees [DecidableEq Sym]
    (decaps decaps' : SK → C → Option K)
    (stA : StA onoff Sym) (msg : Message Sym)
    (hdec : ∀ dk ct0 ch ct1 ack,
      stA.dkA = some dk → stA.ct0 = some ct0 →
      msg = (some ch, ack, stA.t, some 1) →
      ecCt1.decode (insert ch stA.lch) = some ct1 →
      decaps dk (onoff.split.symm (ct0, ct1)) = decaps' dk (onoff.split.symm (ct0, ct1))) :
    recvA kem onoff decaps ecCt0 ecCt1 stA msg =
      recvA kem onoff decaps' ecCt0 ecCt1 stA msg := by
  rcases msg with ⟨ch, ack, t, bit⟩
  by_cases ht : t = stA.t
  · subst t
    cases hc : ch with
    | none =>
      cases hct : stA.ct0 <;> simp only [recvA, ↓reduceIte, hct, Bool.and_eq_true, beq_iff_eq,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true]
    | some chunk =>
      cases hb : bit with
      | none =>
        cases hct : stA.ct0 <;> simp only [recvA, ↓reduceIte, hct, Bool.and_eq_true, beq_iff_eq,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true]
      | some bit =>
        fin_cases bit
        · cases hct : stA.ct0 <;> cases hdecode : ecCt0.decode (insert chunk stA.lch) <;>
            simp only [recvA, ↓reduceIte, hct, Fin.zero_eta, Fin.isValue, hdecode, Bool.and_eq_true,
                beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true]
        · cases hct1 : ecCt1.decode (insert chunk stA.lch) with
          | none => cases hct : stA.ct0 <;> simp only [recvA, ↓reduceIte, hct, Fin.mk_one,
              Fin.isValue, hct1, Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
              Option.bind_some, and_true]
          | some ct1 =>
            cases hd : stA.dkA with
            | none => cases hct : stA.ct0 <;> simp only [recvA, ↓reduceIte, hct, Fin.mk_one,
                Fin.isValue, hct1, hd, Bool.and_eq_true, beq_iff_eq, Option.pure_def,
                Option.bind_eq_bind, Option.bind_some, Option.bind_none]
            | some dk =>
              cases hct : stA.ct0 with
              | none => simp only [recvA, ↓reduceIte, hct, Fin.mk_one, Fin.isValue, hct1, hd,
                  Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
                  Option.bind_some, Option.bind_none]
              | some ct0 =>
                have heq := hdec dk ct0 chunk ct1 ack hd hct
                  (by simp only [hc, hb, Fin.mk_one, Fin.isValue]) hct1
                simp only [recvA, ↓reduceIte, hct, Fin.mk_one, Fin.isValue, hct1, hd, heq,
                    Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
                    Option.bind_some, Option.bind_none, Nat.add_eq_left, one_ne_zero, and_false]
  · have ht' : stA.t ≠ t := Ne.symm ht
    simp only [recvA, ht', ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

include hDet in
/-- Conditions under which A's decapsulation agrees with B's recorded key: correct online code,
`reachableInv`, and `CurrentKEMCorrect`. -/
private def IdealReceiveConditions
    (s : GameState onoff Sym) : Prop :=
  ecCt1.ec.Correct ∧ reachableInv kem onoff ecEk ecCt0 ecCt1 s ∧
    CurrentKEMCorrect kem onoff hDet s

/-- Under `IdealReceiveConditions`, completing A's online ciphertext decapsulates to B's recorded
key for `s.stA.t`. -/
private theorem honest_recvA_decapsulation_eq_recorded [DecidableEq Sym]
    (s : GameState onoff Sym)
    (hs : IdealReceiveConditions kem onoff hDet ecEk ecCt0 ecCt1 s)
    (n : ℕ) (msg : Message Sym) (epoch : ℕ) (hentry : s.msgB n = some (msg, epoch))
    (dk : SK) (ct0 : onoff.C₀) (ch : ℕ × Sym) (ct1 : onoff.C₁) (ack : Ack)
    (hdk : s.stA.dkA = some dk) (hct0 : s.stA.ct0 = some ct0)
    (hmsg : msg = (some ch, ack, s.stA.t, some 1))
    (hdecode : ecCt1.decode (insert ch s.stA.lch) = some ct1) :
    hDet.decapsDet dk (onoff.split.symm (ct0, ct1)) = s.keyB s.stA.t := by
  rcases hs with ⟨hCt1, hs, hc⟩
  obtain ⟨T, hT⟩ := hs
  subst msg
  have hhon := hT.msgB n _ hentry
  obtain ⟨online, key, i, hon, hch⟩ : ∃ online key i,
      (T s.stA.t).on = some (online, key) ∧ ch = ecCt1.encode online i := by
    simpa only [exists_and_left, exists_and_right] using hhon.2
  obtain ⟨_, I, hlch, hcard⟩ :
      (∃ st, (T s.stA.t).off = some (st, ct0)) ∧
      ∃ I, s.stA.lch = payloadChunks ecCt1 online I ∧ I.card < ecCt1.ec.nchunk := by
    simpa only [ChunksAConsistent, hct0, hon] using hT.chunksA
  have hstep := decode_insert_honest ecCt1 hCt1 online I i hcard
  have heq : online = ct1 := by
    rw [hch, hlch] at hdecode
    rcases hstep with ⟨_, hn⟩ | ⟨_, hsome⟩
    · simp only [hn, reduceCtorEq] at hdecode
    · exact Option.some.inj (hsome.symm.trans hdecode)
  subst ct1
  have htbound := hT.msgBEpoch n _ epoch hentry
  change s.stA.t ≤ s.stB.t at htbound
  have htAB := Nat.le_antisymm htbound hT.epochs.1
  have hct1B : s.stB.ct1 = some online := by
    have h := hT.onB
    rw [← htAB, hon] at h
    exact h.symm
  have hk : s.keyB s.stA.t = some key := by
    rw [hT.keyB]
    simp only [EpochTranscript.key, hon, Option.map_some]
  exact (hc dk ct0 online key hdk hct0 hct1B hk).trans hk.symm

/-- Under `IdealReceiveConditions`, A's receive oracle agrees between `G_b` and `I_b`. -/
private theorem oracleRecvA_eq_ideal [DecidableEq K] [DecidableEq Sym]
    (n : ℕ) (s : GameState onoff Sym)
    (hs : IdealReceiveConditions kem onoff hDet ecEk ecCt0 ecCt1 s) :
    (SCKAScheme.oracleRecvA (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) n).run s =
      (oracleRecvAIdeal kem onoff hDet ecEk ecCt0 ecCt1 leak n).run s := by
  change (SCKAScheme.oracleRecvA _ n).run s =
    (SCKAScheme.oracleRecvA (schemeWithDecaps kem onoff hDet ecEk ecCt0 ecCt1 leak
      (fun _ _ => s.keyB s.stA.t)) n).run s
  cases hentry : s.msgB n with
  | none => simp only [SCKAScheme.oracleRecvA, bind_pure_comp, QueryImpl.mk_apply, StateT.run_bind,
      StateT.run_get, pure_bind, hentry, StateT.run_pure]
  | some entry =>
    rcases entry with ⟨msg, epoch⟩
    have heq := recvA_eq_of_decaps_agrees kem onoff ecCt0 ecCt1 hDet.decapsDet
      (fun _ _ => s.keyB s.stA.t) s.stA msg
      (honest_recvA_decapsulation_eq_recorded kem onoff hDet ecEk ecCt0 ecCt1
        s hs n msg epoch hentry)
    simp only [SCKAScheme.oracleRecvA, scheme, schemeWithDecaps, StateT.run_bind,
      StateT.run_get, pure_bind, hentry, heq]

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Under `IdealReceiveConditions`, every query of `G_b` and `I_b` agrees from `s`. -/
private theorem securityImpl_eq_ideal_of_current (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (s : GameState onoff Sym)
    (hs : IdealReceiveConditions kem onoff hDet ecEk ecCt0 ecCt1 s) :
    (SCKAScheme.sckaSecurityImpl b (exposureA (Sym := Sym) kem onoff leak)
      (exposureB (Sym := Sym) kem onoff leak)
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run s =
      (idealSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak (fun _ => b) t).run s := by
  rw [SCKAScheme.sckaSecurityImpl_eq_securityImplOf]
  refine SCKAScheme.securityImplOf_run_eq _ _ _ _ _ _ _ s ?_ (fun _ => rfl) t
  intro t
  rcases t with ((((n | u) | u) | n) | n)
  all_goals simp only [idealCorrectnessImpl, SCKAScheme.sckaCorrectnessImpl,
    QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  exact oracleRecvA_eq_ideal kem onoff hDet ecEk ecCt0 ecCt1 leak n s hs

end IdealGame

/-! ## KEM failure probability

`trackedSecurityImpl b` augments `G_b` with a sticky failure flag set once `currentKEMFailure`
detects completed KEM material whose decapsulation disagrees with party B's recorded key. The
supermartingale score `trackedFailureScore` (`1` when flagged, else `currentFailurePotential`)
bounds the flag probability after `q` sends by `q · ε`.
-/

section FailureProbability

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

include hDet in
/-- Security oracles of `G_b` augmented with a sticky KEM-failure flag (`trackedImpl`). -/
def trackedSecurityImpl (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT
        (GameState onoff Sym × Bool)
        ProbComp) :=
  trackedImpl
    (SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak) (exposureB kem onoff leak)
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
    (currentKEMFailure kem onoff hDet)

include hEk hCt0 hCt1 in
/-- Assuming correct erasure codes, every query of `trackedSecurityImpl` preserves `trackedInv`. -/
theorem trackedSecurityImpl_preserves (b : Bool) :
    QueryImpl.PreservesInv (trackedSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak b)
      (trackedInv kem onoff hDet ecEk ecCt0 ecCt1) := by
  apply OracleComp.trackedImpl_preserves _ _ (reachableInv kem onoff ecEk ecCt0 ecCt1)
  intro t s hreach hfail res hres
  have hc := currentKEMFailure_eq_false_implies_current kem onoff hDet ecEk ecCt0 ecCt1
    s hreach hfail
  exact securityImpl_preserves_reachableInv kem onoff hDet ecEk hEk
    ecCt0 hCt0 ecCt1 hCt1 leak b t s hreach hc res hres

/-- From `(s, false)` with `reachableInv` and `currentKEMFailure = false`, A's tracked leaking send
raises `trackedFailureScore` by at most `factorCorrectnessError`. -/
private theorem tracked_sendArleak_score_le (b : Bool)
    (s : GameState onoff Sym)
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hf : currentKEMFailure kem onoff hDet s = false) :
    wp
      ((trackedSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak b
        SCKAScheme.sckaSecuritySpec.OSendArleak).run (s, false))
      (fun res => trackedFailureScore kem onoff res.2) ≤
      trackedFailureScore kem onoff (s, false) + factorCorrectnessError kem onoff := by
  change wp (do
    let y ← (SCKAScheme.oracleSendArleak vulnRleakA
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
    pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) _ ≤ _
  rw [bind_pure_comp, wp_map, Function.comp_def]
  apply SCKAScheme.oracleSendArleak_wp_le
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) vulnRleakA
      (sendArleak_forget kem onoff ecEk leak) s (leakEpochsA s.stA)
      (score := fun state => trackedFailureScore kem onoff
        (state, false || currentKEMFailure kem onoff hDet state))
      (c := trackedFailureScore kem onoff (s, false) + factorCorrectnessError kem onoff)
  · intro key msg epoch state coins hout
    exact sendArleak_exposure kem onoff ecEk leak s.stA
      key msg epoch state coins hout
  · intro state exposed
    rfl
  · simp only [hf, Bool.or_self, self_le_add_right]
  · have h := tracked_sendA_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak s hs hf
    change wp (do
      let y ← (SCKAScheme.oracleSendA
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) _ ≤ _ at h
    simpa only [bind_pure_comp, wp_map, Function.comp_def] using h

/-- B version of `tracked_sendArleak_score_le`. -/
private theorem tracked_sendBrleak_score_le (b : Bool)
    (s : GameState onoff Sym)
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hf : currentKEMFailure kem onoff hDet s = false) :
    wp
      ((trackedSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak b
        SCKAScheme.sckaSecuritySpec.OSendBrleak).run (s, false))
      (fun res => trackedFailureScore kem onoff res.2) ≤
      trackedFailureScore kem onoff (s, false) + factorCorrectnessError kem onoff := by
  change wp (do
    let y ← (SCKAScheme.oracleSendBrleak vulnRleakB
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
    pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) _ ≤ _
  rw [bind_pure_comp, wp_map, Function.comp_def]
  apply SCKAScheme.oracleSendBrleak_wp_le
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) vulnRleakB
      (sendBrleak_forget kem onoff ecCt0 ecCt1 leak) s (leakEpochsB s.stB)
      (score := fun state => trackedFailureScore kem onoff
        (state, false || currentKEMFailure kem onoff hDet state))
      (c := trackedFailureScore kem onoff (s, false) + factorCorrectnessError kem onoff)
  · intro key msg epoch state coins hout
    exact sendBrleak_exposure kem onoff ecCt0 ecCt1 leak s.stB
      key msg epoch state coins hout
  · intro state exposed
    rfl
  · simp only [hf, Bool.or_self, self_le_add_right]
  · have h := tracked_sendB_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak s hs hf
    change wp (do
      let y ← (SCKAScheme.oracleSendB
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) ()).run s
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) _ ≤ _ at h
    simpa only [bind_pure_comp, wp_map, Function.comp_def] using h

/-- Under `trackedInv`, one tracked security query raises expected `trackedFailureScore` by at most
`factorCorrectnessError` on sends and `0` otherwise. -/
private theorem trackedSecurity_score_step_le (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (p : GameState onoff Sym × Bool)
    (hp : trackedInv kem onoff hDet ecEk ecCt0 ecCt1 p) :
    wp ((trackedSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak b t).run p)
      (fun res => trackedFailureScore kem onoff res.2) ≤
      trackedFailureScore kem onoff p +
        if SCKAScheme.sckaSecuritySpec.isSendQuery t then factorCorrectnessError kem onoff
        else 0 := by
  by_cases hbad : p.2 = true
  · refine (wp_le_const_of_support (c := 1) _ fun res _ => ?_).trans ?_
    · exact trackedFailureScore_le_one kem onoff res.2
    · simp only [trackedFailureScore, hbad, ↓reduceIte, self_le_add_right]
  have hfalse : p.2 = false := Bool.eq_false_iff.mpr hbad
  have hgood : reachableInv kem onoff ecEk ecCt0 ecCt1 p.1 ∧
      currentKEMFailure kem onoff hDet p.1 = false := by
    rcases hp with hp | hp
    · exact False.elim (hbad hp)
    · exact hp
  have hpEq : p = (p.1, false) := Prod.ext rfl hfalse
  rw [hpEq]
  rcases t with (((((t | u) | u) | t) | u) | u)
  · rw [SCKAScheme.sckaSecuritySpec.isSendQuery_OCorrectness]
    exact tracked_score_step_le kem onoff hDet ecEk ecCt0 ecCt1 leak t (p.1, false)
      (Or.inr hgood)
  · cases u
    simpa only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte] using
      tracked_sendArleak_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak b p.1 hgood.1 hgood.2
  · cases u
    simpa only [SCKAScheme.sckaSecuritySpec.isSendQuery, ↓reduceIte] using
      tracked_sendBrleak_score_le kem onoff hDet ecEk ecCt0 ecCt1 leak b p.1 hgood.1 hgood.2
  all_goals
    simp only [SCKAScheme.sckaSecuritySpec.isSendQuery, Bool.false_eq_true, ↓reduceIte, add_zero]
    apply wp_le_const_of_support _
    intro res hres
    change res ∈ support (do
      let y ← (SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak) (exposureB kem onoff leak)
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) _).run p.1
      pure (y.1, (y.2, false || currentKEMFailure kem onoff hDet y.2))) at hres
    rw [mem_support_bind_iff] at hres
    obtain ⟨y, hy, hres⟩ := hres
    simp only [mem_support_pure_iff] at hres
    subst res
    let J := fun s : GameState onoff Sym =>
      currentKEMFailure kem onoff hDet s = false ∧
      currentFailurePotential kem onoff s = currentFailurePotential kem onoff p.1
    have hj : J p.1 := ⟨hgood.2, rfl⟩
    suffices hout : J y.2 by
      exact le_of_eq (by simp only [trackedFailureScore, add_apply_inl, add_apply_inr, hout.1,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hout.2])
  · apply SCKAScheme.oracleChall_preservesInv b J ?_ t p.1 hj y hy
    intro state challenged hstate
    exact hstate
  · apply SCKAScheme.oracleCorruptA_preservesInv (vulnCorrA kem onoff) J ?_ u p.1 hj y hy
    intro state exposed hstate
    exact hstate
  · apply SCKAScheme.oracleCorruptB_preservesInv (vulnCorrB kem onoff) J ?_ u p.1 hj y hy
    intro state exposed hstate
    exact hstate

include hEk hCt0 hCt1 in
/-- Assuming the erasure codes are correct, for every bit `b` and SCKA adversary `adv` satisfying
`SCKAScheme.SecuritySendQueryBound adv q`, the tracked execution of `G_b` from
`(initialGame, false)` satisfies `Pr[bad_final = true] ≤ q · ε`, where `bad_final` is its final
failure flag. -/
theorem kem_failure_probability_le (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    Pr{let res ← ((simulateQ (trackedSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak b) adv).run
        (initialGame (Sym := Sym) kem onoff, false))}[res.2.2 = true] ≤
      (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp := by
  have hpres := trackedSecurityImpl_preserves kem onoff hDet ecEk hEk ecCt0 hCt0
    ecCt1 hCt1 leak b
  have hinit := tracked_initial_inv kem onoff hDet ecEk ecCt0 ecCt1
    ecEk.ec.nchunk_pos ecCt0.ec.nchunk_pos
  have hscore₀ : trackedFailureScore kem onoff
      (initialGame (Sym := Sym) kem onoff, false) = 0 := by
    simp only [trackedFailureScore, Bool.false_eq_true, ↓reduceIte, currentFailurePotential,
        initialGame, SCKAScheme.initGameState, initialA, initialB, Option.isSome_none, Option.map₂,
        Option.map_none, Option.bind_fun_none]
  have hbound := OracleComp.tracked_bad_le_of_score_step
    (SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak) (exposureB kem onoff leak)
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
    (currentKEMFailure kem onoff hDet) (reachableInv kem onoff ecEk ecCt0 ecCt1)
    (trackedFailureScore kem onoff) (fun t => SCKAScheme.sckaSecuritySpec.isSendQuery t = true)
    (factorCorrectnessError kem onoff)
    (by intro p hp; simp only [trackedFailureScore, hp, ↓reduceIte, Std.le_refl]) hpres
    (trackedSecurity_score_step_le kem onoff hDet ecEk ecCt0 ecCt1 leak b)
    adv q hq (initialGame kem onoff) hinit
  simpa only [trackedSecurityImpl, hscore₀, zero_add, factorCorrectnessError_eq] using hbound

end FailureProbability

/-! ## Comparison bound -/

section ComparisonBound

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- `indExpFixedBit` equals `.run' initialGame` on `sckaSecurityImpl`. -/
private theorem indExpFixedBit_eq_run' (b : Bool)
    (adv : SecurityAdversary leak Sym) :
    SCKAScheme.indExpFixedBit (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) adv b
      (exposureA kem onoff leak) (exposureB kem onoff leak) =
      (simulateQ (SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak)
        (exposureB kem onoff leak)
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)) adv).run' (initialGame kem onoff) := by
  simp only [SCKAScheme.indExpFixedBit, scheme, initKeyGen, initA, initB, bind_pure_comp,
      map_eq_bind_pure_comp, pure_bind, initialGame, initialA, initialB, StateT.run'_eq]

include hEk hCt0 hCt1 in
/-- Assuming correct erasure codes and `SCKAScheme.SecuritySendQueryBound adv q`, the real game
`G_b` and ideal game `I_b` satisfy `|Pr[G_b = true] - Pr[I_b = true]| ≤ q · ε`. -/
theorem security_correctness_endpoint_le (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    |(Pr{let x ← (SCKAScheme.indExpFixedBit
        (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) adv b
        (exposureA kem onoff leak) (exposureB kem onoff leak))}[x = true]).toReal -
      (Pr{let x ← (idealSecurityExp kem onoff hDet ecEk ecCt0 ecCt1 leak
        (fun _ => b) adv)}[x = true]).toReal| ≤
      (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal := by
  rw [indExpFixedBit_eq_run', idealSecurityExp]
  have hbad := kem_failure_probability_le kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1
    leak b adv q hq
  have h := OracleComp.prEvent_simulateQ_run'_bounds_of_tracked
    (SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak) (exposureB kem onoff leak)
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
    (idealSecurityImpl kem onoff hDet ecEk ecCt0 ecCt1 leak (fun _ => b))
    (currentKEMFailure kem onoff hDet) (reachableInv kem onoff ecEk ecCt0 ecCt1)
    (trackedSecurityImpl_preserves kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1 leak b)
    (fun t u hr hf => securityImpl_eq_ideal_of_current kem onoff hDet ecEk ecCt0 ecCt1 leak b t u
      ⟨hCt1, hr,
        currentKEMFailure_eq_false_implies_current kem onoff hDet ecEk ecCt0 ecCt1 u hr hf⟩)
    adv (· = true) (initialGame kem onoff)
    (tracked_initial_inv kem onoff hDet ecEk ecCt0 ecCt1 ecEk.ec.nchunk_pos ecCt0.ec.nchunk_pos)
  have hfin : (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp ≠ ∞ :=
    ENNReal.mul_ne_top (by simp only [ne_eq, natCast_ne_top,
        not_false_eq_true]) (ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top))
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, hfin⟩)
    (h.1.trans (add_le_add le_rfl hbad))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, hfin⟩)
    (h.2.trans (add_le_add le_rfl hbad))
  rw [ENNReal.toReal_add (prEvent_ne_top _) hfin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hl hr
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end ComparisonBound

end Security

end oppUniKemCKA
