/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Decaps

/-!
# Preservation under honest receives

Assume both party invariants hold for a valid transcript and both erasure codes are correct.
For every message recorded by the sender, the receiver reports its sending epoch and
preserves both invariants. The parties' keys agree whenever the recorded RKEM rounds agree.
-/

@[expose] public section

open ErasureCodePayload

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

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
  intro e he
  exact ⟨hR.ekPeer_parity e he, (hR.ekPeer_le e he).trans (by omega)⟩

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
      rw [recv_public_unchanged hS hmsg _ hpar, T.public_next_of_not_mem _ hpos hnot, hpair]
      rfl
    · rw [Function.update_of_ne h] at he
      exact recv_ekPeer_T hR hS hmsg e ek' he
  · intro e he
    by_cases h : e = ρ.tRes + 1
    · subst e
      exact ⟨hpar, le_rfl⟩
    · rw [Function.update_of_ne h] at he
      exact ⟨hR.ekPeer_parity e he, (hR.ekPeer_le e he).trans (by omega)⟩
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
      recv_buffer_pk hR hS hmsg hst hek.2 hek.1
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
    have hdk := T.secret_eq_of_updatedPair hpeer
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
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hqpar <;> omega
      simpa only [recvFinish, Finset.mem_insert, hne, false_or, recordKey_some] using
        partyInv_decaps_local hR' hS' ρ.tRes rfl hpos hqpar hct.1 round henc rfl
  · rw [ite_eq_right hct]
    exact ⟨none, _, rfl, by simp, hsame⟩

/-- Honest receives succeed and preserve both party invariants. The receiver reports the
sending epoch `tsnd` and knows the keys for epochs `1` through `max tcurR tsnd`. Any output
key is new to the receiver and, under transcript agreement, matches the peer's key if present. -/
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
