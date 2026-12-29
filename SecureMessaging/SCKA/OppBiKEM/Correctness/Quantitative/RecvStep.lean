/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppBiKEM.Correctness.Quantitative.Core
public import SecureMessaging.SCKA.OppBiKEM.Correctness.MainInvariant.Game
public import SecureMessaging.SCKA.OppBiKEM.Correctness.RecvFacts
public import ToVCVio.OracleComp.SimSemantics.StateT.BadFlag

/-!
# Opp-BiKEM-CKA — One-step score bound for non-send queries

This module proves the non-send case of the one-step bound of `Quantitative.Main`, whose
notation it uses. From a state satisfying the main invariant that is not bad, a receive
changes neither the failure potential `V` nor `bad`, and the uniform oracle changes nothing,
so every non-send query keeps the expected tracked score `S` at most its initial value
(`tracked_nonSend_score_le`). From a state with the flag set, the score stays `1`
(`tracked_step_score_le_of_flag`).
-/

@[expose] public section

open OracleComp KEMScheme ENNReal
open OracleComp.ProgramLogic

namespace oppBiKemCKA

variable {K PK SK C Sym : Type}

section Local

variable {kem : KEMScheme ProbComp K PK SK C} {hDet : kem.DeterministicDecaps}
  {ecEk : ErasureCodePayload PK Sym} {ecCt : ErasureCodePayload C Sym}
  {T : Transcript kem} {roleR : Role} {stR stS : State PK SK C Sym}
  {msgsR msgsS : ℕ → Option (Message Sym × ℕ)} {keyR keyS : ℕ → Option K}
  {tcurR tcurS : ℕ}

/-- A successful receive leaves the retained ciphertext in place or clears it. -/
lemma recv_ct_eq_or_none [DecidableEq Sym] (ρ : Message Sym)
    (key? : Option (ℕ × K)) (trcv : ℕ) (stR' : State PK SK C Sym)
    (hout : recv roleR kem hDet ecEk ecCt stR ρ = some (key?, trcv, stR')) :
    stR'.res.ct = stR.res.ct ∨ stR'.res.ct = none := by
  have hfin : ∀ (q : ℤ) (ekPeer' : ℤ → Option PK) (dk' : List (ℤ × SK))
      (chunks' : Finset (ℕ × Sym)) (ack' : Acknowledgements),
      (recvFinish roleR stR q ekPeer' dk' chunks' ack').res.ct = stR.res.ct ∨
        (recvFinish roleR stR q ekPeer' dk' chunks' ack').res.ct = none := by
    intro q ekPeer' dk' chunks' ack'
    simp only [recvFinish]
    split_ifs <;> simp only [or_true, true_or]
  rw [recv_eq_recvSpec] at hout
  unfold recvSpec at hout
  dsimp only at hout
  split_ifs at hout with h1 h2 h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨-, -, rfl⟩ := hout
    exact Or.inl rfl
  · rcases hd : (insertChunkAndDecode ecEk stR.req.receivedChunks ρ.ch).2 with _ | pk <;>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at hout <;>
      obtain ⟨-, -, rfl⟩ := hout <;>
      exact hfin _ _ _ _ _
  · rcases hd : (insertChunkAndDecode ecCt stR.req.receivedChunks ρ.ch).2 with _ | c <;>
      simp only [hd] at hout
    · simp only [Option.some.injEq, Prod.mk.injEq] at hout
      obtain ⟨-, -, rfl⟩ := hout
      exact hfin _ _ _ _ _
    · rcases hl : stR.req.dk.lookup (recvReq stR ρ) with _ | sk <;>
        simp only [hl, Option.bind_eq_bind, Option.bind] at hout
      · exact absurd hout (by simp only [reduceCtorEq, not_false_eq_true])
      · rcases hk : hDet.decapsDet sk c with _ | k <;> simp only [hk] at hout
        · exact absurd hout (by simp only [reduceCtorEq, not_false_eq_true])
        · simp only [Option.some.injEq, Prod.mk.injEq] at hout
          obtain ⟨-, -, rfl⟩ := hout
          exact hfin _ _ _ _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨-, -, rfl⟩ := hout
    exact hfin _ _ _ _ _

variable (hR : PartyInv roleR ecEk ecCt T stR stS msgsR keyR keyS tcurR)
  (hS : PartyInv roleR.peer ecEk ecCt T stS stR msgsS keyS keyR tcurS)

include hR hS

/-- A receive leaves the receiver's pending potential unchanged: a secret key is dropped only
when its epoch is decapsulated, after the peer has encapsulated to it (term `0`), and the own
public key is dropped only once the peer has decoded it. -/
lemma pendingPotential_recv_receiver [DecidableEq K] [DecidableEq Sym]
    {n : ℕ} {ρ : Message Sym} {tsnd : ℕ} (_hmsg : msgsS n = some (ρ, tsnd))
    (key? : Option (ℕ × K)) (trcv : ℕ) (stR' : State PK SK C Sym)
    (hout : recv roleR kem hDet ecEk ecCt stR ρ = some (key?, trcv, stR'))
    {tcur' : ℕ} (hR' : PartyInv roleR ecEk ecCt T stR' stS msgsR (recordKey keyR key?) keyS tcur') :
    pendingPotential hDet stR' stS keyS = pendingPotential hDet stR stS keyS := by
  have hfacts := recv_success_state_facts roleR kem hDet ecEk ecCt stR ρ key? trcv stR' hout
  obtain ⟨-, hres, -, -, -, -, -, -, hdknone⟩ := hfacts
  have hek := recv_local_publicKey_eq_or_none roleR kem hDet ecEk ecCt stR ρ key? trcv stR' hout
  -- the peer's decoded copy and the own copy are the same public key
  have hterm : ∀ e sk, (e, sk) ∈ stR'.req.dk → (e, sk) ∈ stR.req.dk →
      pendingTerm hDet stR' stS keyS (e, sk) = pendingTerm hDet stR stS keyS (e, sk) := by
    intro e sk hmem' hmem
    rcases hek with hek | hek
    · exact pendingTerm_congr hDet (e, sk) rfl rfl hek
    · obtain ⟨-, -, -, -, pk, hkp⟩ := hR'.dk_T e sk hmem'
      have he : e = stR'.res.resEpoch + roleR.offset := by
        rcases hR'.dk_shape with hnil | ⟨sk', hone⟩
        · rw [hnil] at hmem'; cases hmem'
        · rw [hone] at hmem'
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
          exact hmem'.1
      rcases hR'.ek_acked hek with hnone | hack
      · rw [← he, hkp] at hnone; cases hnone
      · rw [← he] at hack
        have hsome := hR'.ekRec_req e hack (hR'.dk_T e sk hmem').1
        obtain ⟨pk', hpk'⟩ := Option.isSome_iff_exists.mp hsome
        exact pendingTerm_congr_of_ekPeer hDet (e, sk) rfl hpk' hpk'
  rcases key? with _ | ⟨tI, k⟩
  · have hdk : stR'.req.dk = stR.req.dk := hdknone rfl
    unfold pendingPotential
    rw [hdk]
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨e, sk⟩ := p
    exact hterm e sk (by rw [hdk]; exact hp) hp
  · obtain ⟨-, -, -, -, hin, hfilter, -, -, -⟩ :=
      recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
    rcases hR.dk_shape with hnil | ⟨sk, hone⟩
    · rw [pendingPotential_nil hDet (by rw [hfilter, hnil]; rfl), pendingPotential_nil hDet hnil]
    · -- the single retained key is the decapsulated one, and its term was already `0`
      have hq : stR.res.resEpoch + roleR.offset = stR'.req.reqEpoch := by
        obtain ⟨-, -, -, -, -, -, -, -, sk', c, hlk, -, -⟩ :=
          recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
        rw [hone] at hlk
        by_contra hne
        have hne' : (stR'.req.reqEpoch == stR.res.resEpoch + roleR.offset) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hne h.symm)
        simp only [List.lookup, hne', reduceCtorEq] at hlk
      have hdk' : stR'.req.dk = [] := by
        rw [hfilter, hone]
        simp only [hq, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true,
            List.filter_cons_of_neg, List.filter_nil]
      rw [pendingPotential_nil hDet hdk', pendingPotential_singleton hDet hone]
      refine (pendingTerm_of_key_some hDet ?_).symm
      have henc := hR'.ctRec_req_enc _ hin (by
          have := hR.dk_T _ sk (by rw [hone]; exact List.mem_singleton_self _)
          rw [hq] at this; exact this.2.1) hR'.req_parity
      obtain ⟨⟨c, k'⟩, hck⟩ := Option.isSome_iff_exists.mp henc
      have hkey := peerKey_eq_key_of_dk hR hS _ sk (by rw [hone]; exact List.mem_singleton_self _)
      rw [hkey, EpochTranscript.key, hq, hck]
      simp only [Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]

/-- A receive leaves the peer's pending potential unchanged: the receiver records keys only at
its requester parity, never at the peer's key epoch, and a peer key it newly installs there is
the public key the peer itself retains. -/
lemma pendingPotential_recv_peer [DecidableEq K] [DecidableEq Sym] {ρ : Message Sym}
    (key? : Option (ℕ × K)) (trcv : ℕ) (stR' : State PK SK C Sym)
    (hout : recv roleR kem hDet ecEk ecCt stR ρ = some (key?, trcv, stR'))
    {tcur' : ℕ} (hR' : PartyInv roleR ecEk ecCt T stR' stS msgsR (recordKey keyR key?) keyS tcur') :
    pendingPotential hDet stS stR' (recordKey keyR key?) = pendingPotential hDet stS stR keyR := by
  rcases hS.dk_shape with hnil | ⟨sk, hone⟩
  · rw [pendingPotential_nil hDet hnil, pendingPotential_nil hDet hnil]
  rw [pendingPotential_singleton hDet hone, pendingPotential_singleton hDet hone]
  set e := stS.res.resEpoch + roleR.peer.offset with he
  have hmem : (e, sk) ∈ stS.req.dk := by rw [hone]; exact List.mem_singleton_self _
  obtain ⟨hpar, hpos, -, -, pk, hkp⟩ := hS.dk_T e sk hmem
  have hkey : recordKey keyR key? e.toNat = keyR e.toNat := by
    rcases key? with _ | ⟨tI, k⟩
    · rfl
    · obtain ⟨-, -, htI, -, -, -, -, -, -⟩ :=
        recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
      have hqpar := hR'.req_parity
      have hqpos : 0 < stR'.req.reqEpoch := by
        obtain ⟨-, -, -, -, hin, -, -, -, sk', c, hlk, -, -⟩ :=
          recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
        have hmem' : (stR'.req.reqEpoch, sk') ∈ stR.req.dk := by
          obtain ⟨before, after, hlist, -⟩ := List.lookup_eq_some_iff.mp hlk
          simp only [hlist, List.mem_append, List.mem_cons, true_or, or_true]
        exact (hR.dk_T _ sk' hmem').2.1
      have hne : e.toNat ≠ tI := by
        rw [htI]
        intro h
        have h1 := Int.toNat_of_nonneg (le_of_lt hpos)
        have h2 := Int.toNat_of_nonneg (le_of_lt hqpos)
        have : e = stR'.req.reqEpoch := by omega
        rw [this] at hpar
        cases roleR <;> simp only [Role.peer, Role.reqParity] at hpar hqpar <;> omega
      simp only [recordKey, Function.update_of_ne hne]
  rcases recv_peerKeys_origin roleR kem hDet ecEk ecCt stR ρ key? trcv stR' hout e with heq | hpe
  · exact pendingTerm_congr hDet (e, sk) hkey heq rfl
  · -- the receiver may have installed the peer's key at exactly this epoch
    cases hbefore : stR.res.ekPeer e with
    | some pk₀ =>
        have hstable := recv_peerKeys_stable roleR kem hDet ecEk ecCt stR ρ key? trcv stR' hout e
          (by rw [hbefore]; rfl)
        exact pendingTerm_congr hDet (e, sk) hkey hstable rfl
    | none =>
        by_cases hk : keyR e.toNat = none
        · -- the own copy is retained, and the installed copy is the same public key
          have hek : stS.req.ek = some pk := by
            cases hx : stS.req.ek with
            | some pk' =>
                obtain ⟨sk', hkp'⟩ := hS.ek_T pk' hx
                rw [← he, hkp] at hkp'
                simp only [Option.some.injEq, Prod.mk.injEq] at hkp'
                rw [hkp'.1]
            | none =>
                exfalso
                rcases hS.ek_acked hx with hnone | hack
                · rw [← he, hkp] at hnone; cases hnone
                · rw [← he] at hack
                  have := hS.ekRec_req e hack hpar
                  rw [hbefore] at this; cases this
          have hbefore' : pendingTerm hDet stS stR keyR (e, sk) =
              keypairFailure kem hDet pk sk :=
            pendingTerm_of_ek hDet hk hbefore hek
          rw [hbefore']
          cases hafter : stR'.res.ekPeer e with
          | none => exact pendingTerm_of_ek hDet (by rw [hkey]; exact hk) hafter hek
          | some pk' =>
              obtain ⟨sk', hkp'⟩ := hR'.ekPeer_T e pk' hafter
              rw [hkp] at hkp'
              simp only [Option.some.injEq, Prod.mk.injEq] at hkp'
              rw [pendingTerm_of_ekPeer hDet (by rw [hkey]; exact hk) hafter, hkp'.1]
        · rw [pendingTerm_of_key_some hDet (peerKey := recordKey keyR key?)
              (by rw [hkey]; exact hk),
            pendingTerm_of_key_some hDet (peerKey := keyR) hk]

/-- If `kemFailureAt` holds for neither party before a receive, it holds for neither party
after it. -/
lemma kemFailure_recv [DecidableEq K] [DecidableEq Sym] {ρ : Message Sym}
    (key? : Option (ℕ × K)) (trcv : ℕ) (stR' : State PK SK C Sym)
    (hout : recv roleR kem hDet ecEk ecCt stR ρ = some (key?, trcv, stR'))
    {tcur' : ℕ} (hR' : PartyInv roleR ecEk ecCt T stR' stS msgsR (recordKey keyR key?) keyS tcur')
    (hfailR : kemFailureAt hDet stR stS keyS = false)
    (hfailS : kemFailureAt hDet stS stR keyR = false) :
    kemFailureAt hDet stR' stS keyS = false ∧
      kemFailureAt hDet stS stR' (recordKey keyR key?) = false := by
  obtain ⟨-, hres, -, -, -, -, -, -, hdknone⟩ :=
    recv_success_state_facts roleR kem hDet ecEk ecCt stR ρ key? trcv stR' hout
  refine ⟨?_, ?_⟩
  · -- the receiver's secret keys only shrink
    rcases hR'.dk_shape with hnil | ⟨sk, hone⟩
    · exact kemFailureAt_eq_false_of hDet (Or.inl (by rw [hnil]; rfl))
    · have hsub : stR'.req.dk = stR.req.dk := by
        rcases key? with _ | ⟨tI, k⟩
        · exact hdknone rfl
        · obtain ⟨-, -, -, -, -, hfilter, -, -, -⟩ :=
            recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
          exfalso
          -- after a decapsulation the key list is empty
          rcases hR.dk_shape with hnil₀ | ⟨sk₀, hone₀⟩
          · rw [hfilter, hnil₀] at hone; cases hone
          · obtain ⟨-, -, -, -, -, -, -, -, sk', c, hlk, -, -⟩ :=
              recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
            rw [hone₀] at hlk
            have hq : stR.res.resEpoch + roleR.offset = stR'.req.reqEpoch := by
              by_contra hne
              have hne' : (stR'.req.reqEpoch == stR.res.resEpoch + roleR.offset) = false :=
                beq_eq_false_iff_ne.mpr (fun h => hne h.symm)
              simp only [List.lookup, hne', reduceCtorEq] at hlk
            rw [hfilter, hone₀] at hone
            simp only [hq, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true,
                List.filter_cons_of_neg, List.filter_nil, List.ne_cons_self] at hone
      rw [← hfailR]
      exact kemFailureAt_congr hDet rfl (by rw [hsub]) rfl rfl
  · rcases recv_ct_eq_or_none ρ key? trcv stR' hout with hct | hct
    · rw [← hfailS]
      refine kemFailureAt_congr hDet hres rfl hct ?_
      -- the receiver writes its table only at its requester parity, the peer reads its
      -- responder epoch
      rcases key? with _ | ⟨tI, k⟩
      · rfl
      · obtain ⟨-, -, htI, -, -, -, -, -, sk', c, hlk, -, -⟩ :=
          recv_emitted_key_facts roleR kem hDet ecEk ecCt stR ρ tI k trcv stR' hout
        have hmem' : (stR'.req.reqEpoch, sk') ∈ stR.req.dk := by
          obtain ⟨before, after, hlist, -⟩ := List.lookup_eq_some_iff.mp hlk
          simp only [hlist, List.mem_append, List.mem_cons, true_or, or_true]
        obtain ⟨hqpar, hqpos, -, -, -⟩ := hR.dk_T _ sk' hmem'
        have hrespar := hR.res_parity
        have hlow := hR.res_lower
        have hne : stR.res.resEpoch.toNat ≠ tI := by
          rw [htI]
          intro h
          by_cases hneg : stR.res.resEpoch ≤ 0
          · have : stR.res.resEpoch.toNat = 0 := Int.toNat_eq_zero.mpr hneg
            rw [this] at h
            have := Int.toNat_of_nonneg (le_of_lt hqpos)
            omega
          · have h1 := Int.toNat_of_nonneg (le_of_lt (not_le.mp hneg))
            have h2 := Int.toNat_of_nonneg (le_of_lt hqpos)
            have : stR.res.resEpoch = stR'.req.reqEpoch := by omega
            rw [this] at hrespar
            cases roleR <;> simp only [Role.reqParity, Role.resParity] at hrespar hqpar <;> omega
        simp only [recordKey, Function.update_of_ne hne]
    · exact kemFailureAt_eq_false_of hDet (Or.inr (Or.inl hct))

end Local

/-! ### The step bounds for non-send queries -/

section Step

variable [DecidableEq K] [DecidableEq Sym]
  (kem : KEMScheme ProbComp K PK SK C) (hDet : kem.DeterministicDecaps)
  (ecEk : ErasureCodePayload PK Sym) (ecCt : ErasureCodePayload C Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : kem.RandLeak)

/-- `Ô`: the correctness-game handler of Opp-BiKEM-CKA, tracked with the flag set by
`kemFailure hDet`. -/
abbrev trackedBiKem :=
  trackedImpl (SCKAScheme.sckaCorrectnessImpl (scheme kem hDet ecEk ecCt leak)) (kemFailure hDet)

omit [DecidableEq Sym] in
/-- If `s` is not bad, every transcript consistent with `s` is decapsulation-ready for both
parties. -/
lemma decapsReady_of_noFailure
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hfail : kemFailure hDet s = false) (T : Transcript kem)
    (hA : PartyInv .A ecEk ecCt T s.stA s.stB s.msgA s.keyA s.keyB s.tcurA)
    (hB : PartyInv .B ecEk ecCt T s.stB s.stA s.msgB s.keyB s.keyA s.tcurB) :
    DecapsReady .A hDet T s.stA ∧ DecapsReady .B hDet T s.stB := by
  obtain ⟨hfA, hfB⟩ := (kemFailure_eq_false_iff hDet s).mp hfail
  exact ⟨fun q hq hp => decaps_of_noFailure hA hB hfA q hq hp,
    fun q hq hp => decaps_of_noFailure hB hA hfB q hq hp⟩

include hEk hCt in
/-- Let `t` be a query and `s` a game state. Assume:

* `ecEk` and `ecCt` are correct erasure codes;
* `GameInv s`;
* `kemFailure hDet s = false`.

Then every outcome of `t` from `s` satisfies `GameInv`. This is the step hypothesis of
`trackedImpl_preserves`. -/
lemma gameInv_step_of_noFailure (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false) :
    ∀ z ∈ support ((SCKAScheme.sckaCorrectnessImpl (scheme kem hDet ecEk ecCt leak) t).run s),
      GameInv kem ecEk ecCt z.2 :=
  gameInv_step_of kem hDet ecEk ecCt hEk hCt leak t s hs
    (fun T hA hB => decapsReady_of_noFailure kem hDet ecEk ecCt s hfail T hA hB)

/-- From a state with the flag set, one query keeps the expected tracked score within
`S(s, true) + ε` for every allowance `ε`: the flag stays set, so the score stays `1`. -/
lemma tracked_step_score_le_of_flag (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (ε : ℝ≥0∞) :
    wp ((trackedBiKem kem hDet ecEk ecCt leak t).run (s, true))
        (fun z => trackedScore hDet z.2) ≤
      trackedScore hDet (s, true) + ε := by
  rw [trackedScore_true]
  refine le_add_right ?_
  refine wp_le_const_of_support _ ?_
  intro z hz
  change z ∈ support
    ((SCKAScheme.sckaCorrectnessImpl (scheme kem hDet ecEk ecCt leak) t).run s >>=
      fun y => pure (y.1, (y.2, true || kemFailure hDet y.2))) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, -, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst hz
  simp only [trackedScore, Bool.true_or, ↓reduceIte, Std.le_refl]

include hEk hCt in
/-- From a state satisfying the main invariant that is not bad, every outcome of `RecvA` has the
same failure potential and is not bad. -/
lemma recvA_score_eq (n : ℕ)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false)
    (y : Option (ℕ × Option ℕ) × SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K
      (Message Sym))
    (hy : y ∈ support ((SCKAScheme.oracleRecvA (scheme kem hDet ecEk ecCt leak) n).run s)) :
    failurePotential hDet y.2 = failurePotential hDet s ∧ kemFailure hDet y.2 = false := by
  obtain ⟨hcorrect, T, hA, hB⟩ := hs
  obtain ⟨hfA, hfB⟩ := (kemFailure_eq_false_iff hDet s).mp hfail
  rcases (SCKAScheme.mem_support_oracleRecvA_run_iff _ s n y).1 hy with
    ⟨-, rfl⟩ | ⟨ρ, tsnd, hmsg, hrecv, rfl⟩ | ⟨ρ, tsnd, key?, trcv, stA', hmsg, hrecv, rfl⟩
  · exact ⟨rfl, hfail⟩
  · exact ⟨rfl, hfail⟩
  · have hrecv' : recv .A kem hDet ecEk ecCt s.stA ρ = some (key?, trcv, stA') := hrecv
    have hready := decapsReady_of_noFailure kem hDet ecEk ecCt s hfail T hA hB
    obtain ⟨-, hall⟩ := partyInv_recv_step hA hB hmsg hEk hCt
      (fun hq => hready.1 _ hq (recv_tRes_parity (roleR := .A) hB hmsg))
    obtain ⟨-, -, -, hA', -⟩ := hall key? trcv stA' hrecv'
    have h1 := pendingPotential_recv_receiver hA hB hmsg key? trcv stA' hrecv' hA'
    have h2 := pendingPotential_recv_peer hA hB key? trcv stA' hrecv' hA'
    have h3 := kemFailure_recv hA hB key? trcv stA' hrecv' hA' hfA hfB
    refine ⟨?_, ?_⟩
    · rcases key? with _ | ⟨tI, k⟩ <;>
        simp only [failurePotential, SCKAScheme.recvAUpdate] <;>
        simp only [recordKey] at h1 h2 <;>
        rw [h1, h2]
    · rcases key? with _ | ⟨tI, k⟩ <;>
        simp only [kemFailure, SCKAScheme.recvAUpdate] <;>
        simp only [recordKey] at h3 <;>
        simp only [h3.1, h3.2, Bool.or_self]

include hEk hCt in
/-- From a state satisfying the main invariant that is not bad, every outcome of `RecvB` has the
same failure potential and is not bad. -/
lemma recvB_score_eq (n : ℕ)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false)
    (y : Option (ℕ × Option ℕ) × SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K
      (Message Sym))
    (hy : y ∈ support ((SCKAScheme.oracleRecvB (scheme kem hDet ecEk ecCt leak) n).run s)) :
    failurePotential hDet y.2 = failurePotential hDet s ∧ kemFailure hDet y.2 = false := by
  obtain ⟨hcorrect, T, hA, hB⟩ := hs
  obtain ⟨hfA, hfB⟩ := (kemFailure_eq_false_iff hDet s).mp hfail
  rcases (SCKAScheme.mem_support_oracleRecvB_run_iff _ s n y).1 hy with
    ⟨-, rfl⟩ | ⟨ρ, tsnd, hmsg, hrecv, rfl⟩ | ⟨ρ, tsnd, key?, trcv, stB', hmsg, hrecv, rfl⟩
  · exact ⟨rfl, hfail⟩
  · exact ⟨rfl, hfail⟩
  · have hrecv' : recv .B kem hDet ecEk ecCt s.stB ρ = some (key?, trcv, stB') := hrecv
    have hready := decapsReady_of_noFailure kem hDet ecEk ecCt s hfail T hA hB
    obtain ⟨-, hall⟩ := partyInv_recv_step hB hA hmsg hEk hCt
      (fun hq => hready.2 _ hq (recv_tRes_parity (roleR := .B) hA hmsg))
    obtain ⟨-, -, -, hB', -⟩ := hall key? trcv stB' hrecv'
    have h1 := pendingPotential_recv_receiver hB hA hmsg key? trcv stB' hrecv' hB'
    have h2 := pendingPotential_recv_peer hB hA key? trcv stB' hrecv' hB'
    have h3 := kemFailure_recv hB hA key? trcv stB' hrecv' hB' hfB hfA
    refine ⟨?_, ?_⟩
    · rcases key? with _ | ⟨tI, k⟩ <;>
        simp only [failurePotential, SCKAScheme.recvBUpdate] <;>
        simp only [recordKey] at h1 h2 <;>
        rw [h1, h2]
    · rcases key? with _ | ⟨tI, k⟩ <;>
        simp only [kemFailure, SCKAScheme.recvBUpdate] <;>
        simp only [recordKey] at h3 <;>
        simp only [h3.2, h3.1, Bool.or_self]

include hEk hCt in
/-- From `(s, false)` with `s` satisfying the main invariant and not bad, every non-send query
keeps the expected tracked score at most `S(s, false)`. -/
lemma tracked_nonSend_score_le (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (hNonSend : ¬ SCKAScheme.isSendQuery t = true)
    (s : SCKAScheme.GameState (StA PK SK C Sym) (StB PK SK C Sym) K (Message Sym))
    (hs : GameInv kem ecEk ecCt s) (hfail : kemFailure hDet s = false) :
    wp ((trackedBiKem kem hDet ecEk ecCt leak t).run (s, false))
        (fun z => trackedScore hDet z.2) ≤
      trackedScore hDet (s, false) := by
  refine wp_le_const_of_support _ ?_
  intro z hz
  change z ∈ support
    ((SCKAScheme.sckaCorrectnessImpl (scheme kem hDet ecEk ecCt leak) t).run s >>=
      fun y => pure (y.1, (y.2, false || kemFailure hDet y.2))) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst hz
  rw [trackedScore_false]
  rcases t with (((m | ⟨⟩) | ⟨⟩) | m) | m
  · have hy₀ : y ∈ support ((SCKAScheme.oracleUnif (StA PK SK C Sym) (StB PK SK C Sym) K
        (Message Sym) m).run s) := hy
    have hy' : y ∈ Set.range fun a : unifSpec.Range m => (a, s) := by
      simpa only [OracleSpec.add_apply_inl, Set.mem_range, SCKAScheme.oracleUnif,
          QueryImpl.ofLift_eq_id', QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
          StateT.run_monadLift, monadLift_self, bind_pure_comp, MonadAttach.support_map,
          support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id,
          Set.image_univ] using hy₀
    obtain ⟨r, hr⟩ := Set.mem_range.mp hy'
    subst hr
    simp only [trackedScore, hfail, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Std.le_refl]
  · exact absurd (by simp only [SCKAScheme.isSendQuery]) hNonSend
  · exact absurd (by simp only [SCKAScheme.isSendQuery]) hNonSend
  · obtain ⟨h1, h2⟩ := recvA_score_eq kem hDet ecEk ecCt hEk hCt leak m s hs hfail y hy
    simp only [trackedScore, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr, h2, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, h1, Std.le_refl]
  · obtain ⟨h1, h2⟩ := recvB_score_eq kem hDet ecEk ecCt hEk hCt leak m s hs hfail y hy
    simp only [trackedScore, OracleSpec.add_apply_inr, h2, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, h1, Std.le_refl]

end Step

end oppBiKemCKA
