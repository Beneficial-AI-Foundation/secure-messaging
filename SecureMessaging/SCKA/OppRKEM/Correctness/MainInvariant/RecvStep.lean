/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Recv

/-!
# Opp-RKEM invariant under honest receives

## Definitions

* An *honest receive* delivers a message `ρ` recorded with sending epoch `tsnd` in the
  sender's message table.
* The deterministic receive procedure `recv` takes the receiver's local state and `ρ`.
  On success it returns an optional shared key with its epoch, a reported epoch and
  the new local state.

## Results

Assume correct erasure codes and deterministic decapsulation. If both parties satisfy
`PartyInv` for a valid transcript with the receiver's public parameter, every honest receive
succeeds, reports the recorded sending epoch and preserves both invariants (`partyInv_recv_step`).
-/

@[expose] public section

open ErasureCodePayload

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-! ## Decapsulation of a recorded ciphertext -/

/-- Decapsulation at requester epoch `q` preserves both party invariants. The receiver
acknowledges the ciphertext, erases its decapsulation key, records the shared key for `q`
and stores the sender's updated encapsulation key for `q + 1`. -/
lemma partyInv_decaps_local
    {roleR : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st₁ stS : State Par EK DK CT Sym}
    {msgsR msgsS : ℕ → Option (Message Sym × ℕ)} {ownKey keyS : ℕ → Option K}
    {tcur tcurS : ℕ}
    (h₁ : PartyInv roleR ecEk ecCt T st₁ stS msgsR ownKey tcur)
    (hS₁ : PartyInv roleR.peer ecEk ecCt T stS st₁ msgsS keyS tcurS)
    (q : ℤ) (hq : st₁.req.reqEpoch = q) (hqpos : 0 < q) (hqpar : q % 2 = reqParity roleR)
    (round : RKEMScheme.ChainRound EK DK CT K)
    (henc : (T q).enc = some round) (hbuf : st₁.req.receivedChunks = ∅) :
    PartyInv roleR ecEk ecCt T
        { st₁ with
          req := { st₁.req with dk := st₁.req.dk.filter (fun p => p.1 != q) }
          res := { st₁.res with
            ekPeer := Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) }
          ack := { st₁.ack with ctRec := insert q st₁.ack.ctRec } }
        stS msgsR (Function.update ownKey q.toNat (some round.receiverKey)) tcur ∧
      PartyInv roleR.peer ecEk ecCt T stS
        { st₁ with
          req := { st₁.req with dk := st₁.req.dk.filter (fun p => p.1 != q) }
          res := { st₁.res with
            ekPeer := Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) }
          ack := { st₁.ack with ctRec := insert q st₁.ack.ctRec } }
        msgsS keyS tcurS := by
  have hqnat : ∀ e : ℤ, 0 < e → e.toNat = q.toNat → e = q := by
    intro e he h
    have h1 := Int.toNat_of_nonneg (le_of_lt he)
    have h2 := Int.toNat_of_nonneg (le_of_lt hqpos)
    omega
  have hrespar := h₁.res_parity
  have hresne : st₁.res.resEpoch ≠ q := by
    intro h
    rw [h] at hrespar
    parity_omega roleR
  have hsub : st₁.ack.ctRec ⊆ insert q st₁.ack.ctRec := Finset.subset_insert _ _
  have hekSome : ∀ e, (st₁.res.ekPeer e).isSome = true →
      (Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e).isSome = true := by
    intro e he
    by_cases heq : e = q + 1
    · subst e; simp
    · rw [Function.update_of_ne heq]; exact he
  refine ⟨?_, ?_⟩
  · refine { h₁ with
        init_acks := ⟨hsub h₁.init_acks.1, hsub h₁.init_acks.2⟩
        dk_exact := ?_
        enc_current := fun c' h => (h₁.enc_current c' h).imp_right (fun h' => hsub h')
        ct_acked := ?_
        ekPeer_T := ?_
        ekPeer_parity := ?_
        key_zero := ?_
        key_res := ?_
        key_req := ?_
        ctRec_req_enc := ?_
        ctRec_req_le := ?_
        ctRec_res_peer := ?_
        ctRec_res_le := ?_
        ctRec_req_closed := fun t ht hp hlt => hsub (h₁.ctRec_req_closed t ht hp hlt)
        ctRec_res_closed := fun t ht hp hlt => hsub (h₁.ctRec_res_closed t ht hp hlt)
        ekRec_res := fun e he hp hpar => hekSome e (h₁.ekRec_res e he hp hpar)
        buffer := bufferConsistent_of_empty _ _ _ _ hbuf
        tcur_le := h₁.tcur_le.trans (Acknowledgements.sendingHorizon_mono _ _ hsub)
        msgs := fun j ρ' t' hj => (h₁.msgs j ρ' t' hj).mono rfl le_rfl hsub (fun _ h => h)
        msgs_stale := h₁.msgs_stale }
    · intro e
      change (st₁.req.dk.filter fun p => p.1 != q).lookup e = _
      rw [EpochTable.lookup_filter_ne, h₁.dk_exact]
      by_cases heq : e = q <;> simp [heq, Finset.mem_insert]
    · intro hin
      simp only [Finset.mem_insert] at hin
      rcases hin with h | h
      · exact absurd h hresne
      · exact h₁.ct_acked h
    · intro e ek he
      change Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e = some ek at he
      change T.ekPeer (insert q st₁.ack.ctRec) e = some ek
      by_cases heq : e = q + 1
      · subst e
        rw [Function.update_self] at he
        rw [T.ekPeer_insert_current st₁.ack.ctRec hqpos henc, he]
      · rw [Function.update_of_ne heq] at he
        rw [T.ekPeer_insert_of_ne st₁.ack.ctRec q e heq]
        exact h₁.ekPeer_T e ek he
    · intro e he
      change (Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e).isSome = true at he
      by_cases heq : e = q + 1
      · subst e
        parity_omega roleR
      · rw [Function.update_of_ne heq] at he
        exact h₁.ekPeer_parity e he
    · rw [Function.update_of_ne (by omega)]
      exact h₁.key_zero
    · intro e he hp
      have hne : e.toNat ≠ q.toNat := by
        intro h
        have := hqnat e he h
        subst this
        parity_omega roleR
      rw [Function.update_of_ne hne]
      exact h₁.key_res e he hp
    · intro e he hp
      by_cases heq : e = q
      · subst heq
        rw [Function.update_self, ite_eq_left (Finset.mem_insert_self _ _),
          EpochTranscript.receivedKey, henc]
        rfl
      · have hne : e.toNat ≠ q.toNat := fun h => heq (hqnat e he h)
        rw [Function.update_of_ne hne, h₁.key_req e he hp]
        simp only [Finset.mem_insert, heq, false_or]
    · intro t ht hpos hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · rw [henc]; rfl
      · exact h₁.ctRec_req_enc t ht hpos hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact le_of_eq hq.symm
      · exact h₁.ctRec_req_le t ht hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exfalso
        parity_omega roleR
      · exact h₁.ctRec_res_peer t ht hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exfalso
        parity_omega roleR
      · exact h₁.ctRec_res_le t ht hp
  · exact { hS₁ with
        ctRec_res_peer := fun t ht hp => hsub (hS₁.ctRec_res_peer t ht hp)
        ekRec_req := fun e he hp hpar => hekSome e (hS₁.ekRec_req e he hp hpar)
        msgs_stale := fun j ρ' t' hj hlt hfl => hsub (hS₁.msgs_stale j ρ' t' hj hlt hfl) }

/-! ## Honest receives -/

section Receive

variable {roleR : Role} {rkem : RKEMScheme ProbComp Par EK DK CT K}
  {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK}
  {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
  {T : Transcript EK DK CT K} {stR stS : State Par EK DK CT Sym}
  {msgsR msgsS : ℕ → Option (Message Sym × ℕ)} {keyR keyS : ℕ → Option K}
  {tcurR tcurS : ℕ}
  (hR : PartyInv roleR ecEk ecCt T stR stS msgsR keyR tcurR)
  (hS : PartyInv roleR.peer ecEk ecCt T stS stR msgsS keyS tcurS)
  {n : ℕ} {ρ : Message Sym} {tsnd : ℕ} (hmsg : msgsS n = some (ρ, tsnd))

include hR hS hmsg

/-- If the payload yields no key or ciphertext, it suffices to check that the new buffer
contains chunks of the expected payload. -/
private lemma partyInv_recv_buffer (hns : ¬ ρ.tRes < stR.req.reqEpoch)
    (chunks : Finset (ℕ × Sym))
    (hbuf : BufferConsistent ecEk ecCt T
      (recvFinish stR ρ.tRes stR.res.ekPeer stR.req.dk chunks (incorporateAck stR.ack ρ))) :
    let st' := recvFinish stR ρ.tRes stR.res.ekPeer stR.req.dk chunks (incorporateAck stR.ack ρ)
    PartyInv roleR ecEk ecCt T st' stS msgsR keyR (max tcurR ρ.sendingEpoch) ∧
      PartyInv roleR.peer ecEk ecCt T stS st' msgsS keyS tcurS := by
  refine partyInv_recv_noKey hR hS hmsg hns _ _ chunks (fun _ _ => rfl)
    (recv_ekPeer_T hR hS hmsg) ?_ rfl (fun _ h => h) (fun _ ht hnot => absurd ht hnot) hbuf
  exact hR.ekPeer_parity

/-- Decoding the peer's fresh encapsulation key fills the empty slot for the next epoch
and adds its acknowledgement. -/
private lemma partyInv_recv_ek (hns : ¬ ρ.tRes < stR.req.reqEpoch)
    (hmissing : (stR.res.ekPeer (ρ.tRes + 1)).isNone = true)
    (hnot : ρ.tRes ∉ stR.ack.ctRec)
    {ek : EK} {dk : DK} (hpair : (T (ρ.tRes + 1)).keypair = some (ek, dk)) :
    let ack := incorporateAck stR.ack ρ
    let ekPeer := Function.update stR.res.ekPeer (ρ.tRes + 1) (some ek)
    let st' := recvFinish stR ρ.tRes ekPeer stR.req.dk ∅
      { ack with ekRec := insert (ρ.tRes + 1) ack.ekRec }
    PartyInv roleR ecEk ecCt T st' stS msgsR keyR (max tcurR ρ.sendingEpoch) ∧
      PartyInv roleR.peer ecEk ecCt T stS st' msgsS keyS tcurS := by
  have hpos := recv_tRes_pos_of_keypair hR hS hmsg (by rw [hpair]; rfl) hmissing
  obtain ⟨-, -, -, hpar⟩ := recv_parity_facts hR hS hmsg
  refine partyInv_recv_noKey hR hS hmsg hns _ _ ∅ ?_ ?_ ?_ rfl (Finset.subset_insert _ _) ?_
    (bufferConsistent_of_empty _ _ _ _ rfl)
  · intro e he
    apply Function.update_of_ne
    rintro rfl
    simp [Option.isNone_iff_eq_none.mp hmissing] at he
  · intro e ek' he
    by_cases h : e = ρ.tRes + 1
    · subst e
      rw [Function.update_self, Option.some.injEq] at he
      subst ek'
      rw [recv_ekPeer_unchanged hS hmsg _ hpar, T.ekPeer_next_of_not_mem _ hpos hnot, hpair]
      rfl
    · rw [Function.update_of_ne h] at he
      exact recv_ekPeer_T hR hS hmsg e ek' he
  · intro e he
    by_cases h : e = ρ.tRes + 1
    · subst e
      exact hpar
    · rw [Function.update_of_ne h] at he
      exact hR.ekPeer_parity e he
  · intro e he hprev
    obtain rfl := (Finset.mem_insert.mp he).resolve_right hprev
    exact ⟨hpar, by rw [Function.update_self]; rfl⟩

/-- An honest message can always be processed. The resulting states satisfy both party
invariants, and any key output by the receiver is new at its epoch. -/
private lemma recv_success [DecidableEq Sym] (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (hvalid : T.Valid rkem hDet ik) (hpar : stR.par = ik.1) :
    ∃ key? st', recv roleR rkem hDet ecEk ecCt stR ρ = some (key?, ρ.sendingEpoch, st') ∧
      (∀ t k, key? = some (t, k) → keyR t = none) ∧
      PartyInv roleR ecEk ecCt T st' stS msgsR (recordKey keyR key?) (max tcurR ρ.sendingEpoch) ∧
      PartyInv roleR.peer ecEk ecCt T stS st' msgsS keyS tcurS := by
  rw [recv_eq_recvSpec]
  unfold recvSpec
  by_cases hst : ρ.tRes < stR.req.reqEpoch
  · simp only [hst, ite_true]
    exact ⟨none, _, rfl, by simp, partyInv_recv_stale hR hS hmsg hst⟩
  simp only [hst, ite_false, recvReq_eq_tRes hR hS hmsg hst]
  have hbuffer := partyInv_recv_buffer hR hS hmsg hst
  have hsame := hbuffer _ (recv_buffer_unchanged hR hS hmsg hst)
  -- Chunks of the peer's encapsulation key for the next epoch.
  by_cases hek : (stR.res.ekPeer (ρ.tRes + 1)).isNone = true ∧ ρ.bit = some 0
  · rw [ite_eq_left hek]
    obtain ⟨hnot, ek, dk, i, I, hpair, hch, hbuf, hcard⟩ :=
      recv_buffer_ek hR hS hmsg hst hek.2 hek.1
    rw [hch, hbuf]
    simp only [insertChunkAndDecode]
    rcases decode_insert_honest ecEk hEk ek I i hcard with ⟨hlt, hdec⟩ | ⟨_, hdec⟩
    · rw [hdec]
      refine ⟨none, _, rfl, by simp, hbuffer _ ?_⟩
      apply bufferConsistent_recvFinish
      simp only [recvAck_req_iff hS hmsg _ (recv_tRes_parity hS hmsg),
        hnot, ite_false, hek.1, ite_true, hpair]
      exact ⟨_, insert_payloadChunks ecEk ek I i, hlt⟩
    · rw [hdec]
      exact ⟨none, _, rfl, by simp, partyInv_recv_ek hR hS hmsg hst hek.1 hnot hpair⟩
  rw [ite_eq_right hek]
  -- Chunks of the ciphertext for the current requester epoch.
  by_cases hct : ρ.tRes ∉ (incorporateAck stR.ack ρ).ctRec ∧ ρ.bit = some 1
  · rw [ite_eq_left hct]
    rcases hch : ρ.ch with _ | ch
    · exact ⟨none, _, rfl, by simp, hsame⟩
    have hnot : ρ.tRes ∉ stR.ack.ctRec := fun h => hct.1 (incorporateAck_ctRec_mono _ _ h)
    obtain ⟨ek, hek'⟩ := Option.isSome_iff_exists.mp (recv_bit1_ekPeer hR hS hmsg hct.2)
    obtain ⟨round, i, I, henc, rfl, hbuf, hcard⟩ :=
      recv_buffer_ct hR hS hmsg hst hct.2 hnot ch hch
    rw [hbuf]
    simp only [insertChunkAndDecode]
    rcases decode_insert_honest ecCt hCt round.ciphertext I i hcard with ⟨hlt, hdec⟩ | ⟨_, hdec⟩
    · rw [hdec]
      refine ⟨none, _, rfl, by simp, hbuffer _ ?_⟩
      apply bufferConsistent_recvFinish
      simp only [hct.1, ite_false, hek', Option.isNone_some, Bool.false_eq_true, henc]
      exact ⟨_, insert_payloadChunks ecCt round.ciphertext I i, hlt⟩
    -- The complete ciphertext decapsulates to the key in the transcript.
    rw [hdec]
    have hqpar := recv_tRes_parity hS hmsg
    have hpos := hvalid.enc_pos _ round henc
    obtain ⟨peer, hpeer, _⟩ := hvalid.enc_inputs _ round henc
    have hdk := T.dk_eq_of_updatedPair hpeer
    have hlk : stR.req.dk.lookup ρ.tRes = some peer.2 := by
      rw [hR.dk_exact, ite_eq_left ⟨hqpar, hnot⟩, hdk]
    have hdecaps := hvalid.decaps_eq roleR stR.ack.ctRec henc hqpar hnot hdk
      (hR.ekPeer_T _ ek hek')
    simp only [hlk, Option.bind_eq_bind, Option.bind_some, hek', hpar, hdecaps]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · intro t k h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hR.key_req _ hpos hqpar, ite_eq_right hnot]
    · obtain ⟨hR', hS'⟩ := hbuffer ∅ (bufferConsistent_of_empty _ _ _ _ rfl)
      have hne : stR.res.resEpoch ≠ ρ.tRes := by
        have hp := hR.res_parity
        parity_omega roleR
      simpa only [recvFinish, Finset.mem_insert, hne, false_or, recordKey_some] using
        partyInv_decaps_local hR' hS' ρ.tRes rfl hpos hqpar round henc rfl
  · rw [ite_eq_right hct]
    exact ⟨none, _, rfl, by simp, hsame⟩

/-- An honest receive succeeds and preserves both party invariants.

* The reported epoch `trcv` equals the recorded sending epoch `tsnd`.
* If the receiver's previous game epoch was `tcurR`, its key table now covers epochs
  `1` through `max tcurR tsnd`.
* If the receiver outputs a key `k` for epoch `e`, its slot `e` was empty. If all recorded
  rounds agree, the sender's slot `e` is empty or contains `k`. -/
lemma partyInv_recv_step [DecidableEq Sym] (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (hvalid : T.Valid rkem hDet ik) (hpar : stR.par = ik.1) :
    (∃ key? trcv stR', recv roleR rkem hDet ecEk ecCt stR ρ = some (key?, trcv, stR')) ∧
    ∀ key? trcv stR', recv roleR rkem hDet ecEk ecCt stR ρ = some (key?, trcv, stR') →
      trcv = tsnd ∧
      (List.range (max tcurR trcv + 1)).all
        (fun t => t = 0 || (recordKey keyR key? t).isSome) = true ∧
      (∀ tI k, key? = some (tI, k) → keyR tI = none ∧
        (T.Agrees → keyS tI = none ∨ keyS tI = some k)) ∧
      PartyInv roleR ecEk ecCt T stR' stS msgsR (recordKey keyR key?) (max tcurR trcv) ∧
      PartyInv roleR.peer ecEk ecCt T stS stR' msgsS keyS tcurS := by
  obtain ⟨key?, st', hrecv, hfresh, hR', hS'⟩ := recv_success hR hS hmsg hEk hCt hvalid hpar
  refine ⟨⟨_, _, _, hrecv⟩, ?_⟩
  intro key trcv st'' h
  simp only [hrecv, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨(recv_msgInv hS hmsg).epoch.symm, knownPrefix_of_partyInv hR' hS' _ hR'.tcur_le,
    ?_, hR', hS'⟩
  intro t k hk
  exact ⟨hfresh t k hk, fun ha => keys_compatible hR' hS' ha t k (by simp [hk])⟩

end Receive

end oppRkemCKA
