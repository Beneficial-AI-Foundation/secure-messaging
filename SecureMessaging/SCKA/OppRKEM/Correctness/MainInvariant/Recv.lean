/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant

/-!
# Opp-RKEM receive invariant

A receive first records the peer's acknowledgements. A stale message stops there
(`partyInv_recv_stale`). Otherwise the receiver processes the chunk and removes acknowledged
payloads. Before any decapsulation, `partyInv_recv_noKey` preserves both party invariants
and the transcript.
-/

@[expose] public section

open OracleComp ErasureCodePayload

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Membership in the ciphertext acknowledgements after processing a message's flags. -/
lemma mem_recvAck_ctRec (ack : Acknowledgements) (ρ : Message Sym) (t : ℤ) :
    t ∈ (incorporateAck ack ρ).ctRec ↔ t ∈ ack.ctRec ∨ (ρ.ack.ctRec = true ∧ t = ρ.tReq) := by
  unfold incorporateAck
  by_cases h : ρ.ack.ctRec = true <;> simp [h, or_comm]

/-- Membership in the public-key acknowledgements after processing a message's flags. -/
lemma mem_recvAck_ekRec (ack : Acknowledgements) (ρ : Message Sym) (t : ℤ) :
    t ∈ (incorporateAck ack ρ).ekRec ↔
      t ∈ ack.ekRec ∨ (ρ.ack.ekRec = true ∧ t = ρ.tReq + 1) := by
  unfold incorporateAck
  by_cases h : ρ.ack.ekRec = true <;> simp [h, or_comm]

/-- An empty chunk buffer is consistent with every transcript, whatever the rest of the state. -/
lemma bufferConsistent_of_empty (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (T : Transcript EK DK CT K)
    (st : State Par EK DK CT Sym) (h : st.req.receivedChunks = ∅) :
    BufferConsistent ecEk ecCt T st := by
  unfold BufferConsistent
  have hpk : ∀ (M : Type) (ecp : ErasureCodePayload M Sym) (m : M),
      ∃ I : Finset (Fin ecp.ec.N), (∅ : Finset (ℕ × Sym)) = payloadChunks ecp m I ∧
        I.card < ecp.ec.nchunk := by
    intro M ecp m
    refine ⟨∅, ?_, by simpa using ecp.ec.nchunk_pos⟩
    simp [payloadChunks, ErasureCode.encodeChunks]
  split_ifs <;> (try split) <;> simp only [h] <;> exact hpk _ _ _

section Receive

variable {roleR : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
  {T : Transcript EK DK CT K} {stR stS : State Par EK DK CT Sym}
  {msgsR msgsS : ℕ → Option (Message Sym × ℕ)} {keyR keyS : ℕ → Option K}
  {tcurR tcurS : ℕ}
  (hR : PartyInv roleR ecEk ecCt T stR stS msgsR keyR tcurR)
  (hS : PartyInv roleR.peer ecEk ecCt T stS stR msgsS keyS tcurS)
  {n : ℕ} {ρ : Message Sym} {tsnd : ℕ} (hmsg : msgsS n = some (ρ, tsnd))

include hR hS hmsg

omit hR in
/-- The received message is honest with respect to the peer's state. -/
lemma recv_msgInv : MessageInv roleR.peer ecEk ecCt T stS ρ tsnd := hS.msgs n ρ tsnd hmsg

omit hR in
/-- The carried responder epoch has the receiver's requester parity. -/
lemma recv_tRes_parity : ρ.tRes % 2 = roleR.reqParity := by
  simpa using (recv_msgInv hS hmsg).res_parity

omit hR in
/-- The carried requester epoch has the receiver's responder parity. -/
lemma recv_tReq_parity : ρ.tReq % 2 = roleR.resParity := by
  simpa using (recv_msgInv hS hmsg).req_parity

omit hR in
/-- The carried responder epoch is at most two ahead of the receiver's requester epoch. -/
lemma recv_tRes_le : ρ.tRes ≤ stR.req.reqEpoch + 2 :=
  (recv_msgInv hS hmsg).res_le.trans hS.res_le_peer_req

/-- The carried requester epoch is at most the receiver's responder epoch. -/
lemma recv_tReq_le : ρ.tReq ≤ stR.res.resEpoch :=
  (recv_msgInv hS hmsg).req_le.trans hR.peer_req_le_res

/-- For a non-stale message, the receiver's new requester epoch is the message's responder
epoch `ρ.tRes`. -/
lemma recvReq_eq_tRes (hns : ¬ ρ.tRes < stR.req.reqEpoch) : recvReq stR ρ = ρ.tRes := by
  have h1 := recv_tRes_le hS hmsg
  have h2 := recv_tRes_parity hS hmsg
  have h3 := hR.req_parity
  unfold recvReq
  split_ifs with hlt <;> omega

/-- If the message advances the receiver's requester epoch, the receiver has already
acknowledged its current requester epoch. -/
lemma recv_advance_prev (hadv : stR.req.reqEpoch < ρ.tRes) :
    stR.req.reqEpoch ∈ stR.ack.ctRec := by
  have hle := (recv_msgInv hS hmsg).res_le
  by_cases hpos : 0 < stR.req.reqEpoch
  · have hpar : stR.req.reqEpoch % 2 = roleR.peer.resParity := by
      simpa using hR.req_parity
    have hmem := hS.ctRec_res_closed stR.req.reqEpoch hpos hpar (hadv.trans_le hle)
    exact hS.ctRec_res_peer _ hmem hpar
  · have hlow := hR.req_lower
    have hinit := hR.init_acks
    have : stR.req.reqEpoch = -1 ∨ stR.req.reqEpoch = 0 := by omega
    rcases this with h | h <;> rw [h] <;> simp [hinit.1, hinit.2]

omit hR in
/-- The peer has recorded each ciphertext acknowledgement it sends. -/
lemma recv_flag_ct_peer (hfl : ρ.ack.ctRec = true) : ρ.tReq ∈ stS.ack.ctRec :=
  (recv_msgInv hS hmsg).ct_flag hfl

/-- The peer holds the encapsulation key it acknowledges at a positive epoch. -/
lemma recv_flag_ek_peerKey (hfl : ρ.ack.ekRec = true) (hpos : 0 < ρ.tReq + 1) :
    (stS.res.ekPeer (ρ.tReq + 1)).isSome = true := by
  have h := (recv_msgInv hS hmsg).ek_flag hfl
  have hpar : (ρ.tReq + 1) % 2 = roleR.peer.resParity := by
    have := recv_tReq_parity hS hmsg
    cases roleR <;> simp only [Role.peer, Role.resParity] at this ⊢ <;> omega
  exact hS.ekRec_res _ h hpos hpar

/-- If the message is a ciphertext message (`ρ.bit = some 1`), the receiver has decoded the
peer's public key for epoch `ρ.tRes + 1`. -/
lemma recv_bit1_ekPeer (hbit : ρ.bit = some 1) :
    (stR.res.ekPeer (ρ.tRes + 1)).isSome = true := by
  have m := recv_msgInv hS hmsg
  have h := m.bit1_acked hbit
  have hpos := m.bit1_pos hbit
  have hpar : (ρ.tRes + 1) % 2 = roleR.peer.reqParity := by
    have := recv_tRes_parity hS hmsg
    cases roleR <;> simp only [Role.peer, Role.reqParity] at this ⊢ <;> omega
  exact hS.ekRec_req _ h (by omega) hpar

/-- Every positive epoch up to the message's sending epoch is acknowledged after processing its
flags. -/
lemma recv_sendingEpoch_mem (s : ℤ) (hs : 0 < s) (hle : s ≤ ρ.sendingEpoch) :
    s ∈ (incorporateAck stR.ack ρ).ctRec := by
  have m := recv_msgInv hS hmsg
  have hmemS := m.sendingEpoch_mem s hs hle
  rw [mem_recvAck_ctRec]
  rcases PartyInv.parity_cases roleR s with hp | hp
  · left
    exact hS.ctRec_res_peer s hmemS (by simpa using hp)
  · obtain ⟨hle', heq⟩ := m.sendingEpoch_req s hs hle (by simpa using hp)
    rcases hle'.eq_or_lt with h | h
    · exact Or.inr ⟨heq h, h⟩
    · exact Or.inl (hR.ctRec_res_closed s hs hp (h.trans_le (recv_tReq_le hR hS hmsg)))

/-- The message's sending epoch is at most the sending horizon of any acknowledgement set
that includes the header flags. -/
lemma recv_sendingEpoch_le (ack' : Acknowledgements)
    (hsub : (incorporateAck stR.ack ρ).ctRec ⊆ ack'.ctRec) :
    ρ.sendingEpoch ≤ ack'.sendingHorizon := by
  by_cases h0 : ρ.sendingEpoch = 0
  · rw [h0]; exact Nat.zero_le _
  have hpos : (0 : ℤ) < ρ.sendingEpoch := by omega
  have hmem : (ρ.sendingEpoch : ℤ) ∈ ack'.ctRec :=
    hsub (recv_sendingEpoch_mem hR hS hmsg _ hpos le_rfl)
  have hmem' : (ρ.sendingEpoch : ℤ) - 1 ∈ ack'.ctRec := by
    by_cases h1 : ρ.sendingEpoch = 1
    · rw [h1]
      simpa using hsub (incorporateAck_ctRec_mono _ _ hR.init_acks.2)
    · exact hsub (recv_sendingEpoch_mem hR hS hmsg _ (by omega) (by omega))
  unfold Acknowledgements.sendingHorizon
  have hfilt : (ρ.sendingEpoch : ℤ) ∈ ack'.ctRec.filter (fun t => t - 1 ∈ ack'.ctRec) :=
    Finset.mem_filter.mpr ⟨hmem, hmem'⟩
  have := Finset.le_sup (f := Int.toNat) hfilt
  simpa using this

/-- The receiver's game epoch and the message's sending epoch are both at most the sending
horizon of any acknowledgement set that includes the header flags. -/
lemma recv_tcur_le (ack' : Acknowledgements)
    (hsub : (incorporateAck stR.ack ρ).ctRec ⊆ ack'.ctRec) :
    max tcurR ρ.sendingEpoch ≤ ack'.sendingHorizon := by
  refine max_le ?_ (recv_sendingEpoch_le hR hS hmsg ack' hsub)
  exact hR.tcur_le.trans (Acknowledgements.sendingHorizon_mono _ _
    ((incorporateAck_ctRec_mono _ _).trans hsub))

/-! ## Transfer of message honesty to a later state of the same party -/

omit hR hS hmsg in
/-- At fixed responder epoch, advancing the requester epoch and adding acknowledgements
preserve honesty of recorded messages. -/
lemma MessageInv.mono {role : Role} {st st' : State Par EK DK CT Sym} {ρ' : Message Sym} {tsnd' : ℕ}
    (h : MessageInv role ecEk ecCt T st ρ' tsnd')
    (hres : st'.res.resEpoch = st.res.resEpoch) (hreq : st.req.reqEpoch ≤ st'.req.reqEpoch)
    (hct : st.ack.ctRec ⊆ st'.ack.ctRec) (hek : st.ack.ekRec ⊆ st'.ack.ekRec) :
    MessageInv role ecEk ecCt T st' ρ' tsnd' :=
  { h with
    res_le := hres ▸ h.res_le
    req_le := h.req_le.trans hreq
    ct_flag := fun hf => hct (h.ct_flag hf)
    ek_flag := fun hf => hek (h.ek_flag hf)
    bit1_acked := fun hb => hek (h.bit1_acked hb)
    sendingEpoch_mem := fun s hs hle => hct (h.sendingEpoch_mem s hs hle) }

/-! ## The post-state of a receive that emits no key -/

/-- The sender's requester epochs are the receiver's responder epochs and conversely. -/
lemma recv_parity_facts :
    ρ.tReq % 2 = roleR.resParity ∧ ρ.tRes % 2 = roleR.reqParity ∧
      (ρ.tReq + 1) % 2 = roleR.reqParity ∧
      (ρ.tRes + 1) % 2 = roleR.resParity := by
  have h1 := recv_tReq_parity hS hmsg
  have h2 := recv_tRes_parity hS hmsg
  refine ⟨h1, h2, ?_, ?_⟩ <;>
    cases roleR <;> simp only [Role.reqParity, Role.resParity] at h1 h2 ⊢ <;> omega

omit hR in
/-- Header acknowledgements cannot update a peer key at the receiver's responder parity. -/
lemma recv_public_unchanged (e : ℤ) (he : e % 2 = roleR.resParity) :
    T.public (incorporateAck stR.ack ρ).ctRec e = T.public stR.ack.ctRec e := by
  have hp := recv_tReq_parity hS hmsg
  have hne : e - 1 ≠ ρ.tReq := by
    cases roleR <;> simp only [Role.resParity] at he hp <;> omega
  simp only [Transcript.public, mem_recvAck_ctRec, hne, and_false, or_false]

/-- Existing peer keys still have the transcript projection after reading the header. -/
lemma recv_ekPeer_T (e : ℤ) (pk : EK) (hek : stR.res.ekPeer e = some pk) :
    T.public (incorporateAck stR.ack ρ).ctRec e = some pk := by
  rw [recv_public_unchanged hS hmsg e (hR.ekPeer_parity e (by rw [hek]; rfl))]
  exact hR.ekPeer_T e pk hek

omit hR in
/-- The header can acknowledge a ciphertext only at a responder epoch of the receiver. -/
lemma recvAck_req_iff (t : ℤ) (hp : t % 2 = roleR.reqParity) :
    t ∈ (incorporateAck stR.ack ρ).ctRec ↔ t ∈ stR.ack.ctRec := by
  have hp' := recv_tReq_parity hS hmsg
  have hne : t ≠ ρ.tReq := by
    cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hp' <;> omega
  simp only [mem_recvAck_ctRec, hne, and_false, or_false]

/-- Every ciphertext flag from an earlier responder epoch is already recorded or repeated
in the received message. -/
private lemma recv_earlier_ct_flag {j : ℕ} {ρ' : Message Sym} {t' : ℕ}
    (hj : msgsS j = some (ρ', t')) (hlt : ρ'.tRes < ρ.tRes) (hfl : ρ'.ack.ctRec = true) :
    ρ'.tReq ∈ (incorporateAck stR.ack ρ).ctRec := by
  rw [mem_recvAck_ctRec]
  obtain ⟨hle, hflag⟩ := hS.msgs_flag_mono j n ρ' ρ t' tsnd hj hmsg hlt hfl
  rcases hle.eq_or_lt with heq | hlt'
  · exact Or.inr ⟨hflag heq, heq⟩
  left
  by_cases hpos : 0 < ρ'.tReq
  · exact hR.ctRec_res_closed _ hpos (recv_tReq_parity hS hj)
      (hlt'.trans_le (recv_tReq_le hR hS hmsg))
  · have hlow := (recv_msgInv hS hj).req_lower
    have : ρ'.tReq = -1 ∨ ρ'.tReq = 0 := by omega
    rcases this with h | h <;> rw [h] <;> simp [hR.init_acks.1, hR.init_acks.2]

/-- Advancing the receiver's requester epoch preserves the sender's invariant if the
receiver keeps its existing peer keys and records exactly the header's ciphertext flags. -/
private lemma partyInv_recv_noKey_peer (hns : ¬ ρ.tRes < stR.req.reqEpoch)
    (ekPeer' : ℤ → Option EK) (ack' : Acknowledgements) (chunks' : Finset (ℕ × Sym))
    (hstable : ∀ e, (stR.res.ekPeer e).isSome = true → ekPeer' e = stR.res.ekPeer e)
    (hct : ack'.ctRec = (incorporateAck stR.ack ρ).ctRec) :
    PartyInv roleR.peer ecEk ecCt T stS
      (recvFinish stR ρ.tRes ekPeer' stR.req.dk chunks' ack') msgsS keyS tcurS := by
  refine { hS with
    res_le_peer_req := hS.res_le_peer_req.trans (add_le_add (not_lt.mp hns) le_rfl)
    peer_req_le_res := (recv_msgInv hS hmsg).res_le
    ctRec_res_peer := ?_
    ekRec_req := ?_
    msgs_stale := ?_ }
  · intro t ht hp
    change t ∈ ack'.ctRec
    rw [hct]
    exact incorporateAck_ctRec_mono _ _ (hS.ctRec_res_peer t ht hp)
  · intro t ht hpos hp
    have h := hS.ekRec_req t ht hpos hp
    change (ekPeer' t).isSome = true
    rwa [hstable t h]
  · intro j ρ' t' hj hlt hfl
    change ρ'.tReq ∈ ack'.ctRec
    rw [hct]
    exact recv_earlier_ct_flag hR hS hmsg hj hlt hfl

/-- Receiving a non-stale message without emitting a key preserves both party invariants
when the new keys, acknowledgements and chunk buffer agree with the transcript. -/
lemma partyInv_recv_noKey (hns : ¬ ρ.tRes < stR.req.reqEpoch)
    (ekPeer' : ℤ → Option EK) (ack' : Acknowledgements) (chunks' : Finset (ℕ × Sym))
    (hstable : ∀ e, (stR.res.ekPeer e).isSome = true → ekPeer' e = stR.res.ekPeer e)
    (hekT : ∀ e pk, ekPeer' e = some pk → T.public ack'.ctRec e = some pk)
    (hekpar : ∀ e, (ekPeer' e).isSome = true →
      e % 2 = roleR.resParity ∧ e ≤ ρ.tRes + 1)
    (hct : ack'.ctRec = (incorporateAck stR.ack ρ).ctRec)
    (hek : (incorporateAck stR.ack ρ).ekRec ⊆ ack'.ekRec)
    (heknew : ∀ t ∈ ack'.ekRec, t ∉ (incorporateAck stR.ack ρ).ekRec →
      t % 2 = roleR.resParity ∧ (ekPeer' t).isSome = true)
    (hbuf : BufferConsistent ecEk ecCt T
      (recvFinish stR ρ.tRes ekPeer' stR.req.dk chunks' ack')) :
    PartyInv roleR ecEk ecCt T (recvFinish stR ρ.tRes ekPeer' stR.req.dk chunks' ack')
        stS msgsR keyR (max tcurR ρ.sendingEpoch) ∧
      PartyInv roleR.peer ecEk ecCt T stS
        (recvFinish stR ρ.tRes ekPeer' stR.req.dk chunks' ack') msgsS keyS tcurS := by
  obtain ⟨-, hpRes, hpReqO, -⟩ := recv_parity_facts hR hS hmsg
  have hqle : stR.req.reqEpoch ≤ ρ.tRes := not_lt.mp hns
  have hqle2 := recv_tRes_le hS hmsg
  have hreqpar := hR.req_parity
  have htReqle := recv_tReq_le hR hS hmsg
  have hctsub : stR.ack.ctRec ⊆ ack'.ctRec := by
    rw [hct]
    exact incorporateAck_ctRec_mono _ _
  have heksub : stR.ack.ekRec ⊆ ack'.ekRec := (incorporateAck_ekRec_mono _ _).trans hek
  have hmemreq : ∀ t, t % 2 = roleR.reqParity → (t ∈ ack'.ctRec ↔ t ∈ stR.ack.ctRec) := by
    intro t hp
    rw [hct, recvAck_req_iff hS hmsg t hp]
  set st' := recvFinish stR ρ.tRes ekPeer' stR.req.dk chunks' ack'
  have hst'res : st'.res.resEpoch = stR.res.resEpoch := rfl
  have hst'req : st'.req.reqEpoch = ρ.tRes := rfl
  have hst'ack : st'.ack = ack' := rfl
  have hst'ekPeer : st'.res.ekPeer = ekPeer' := rfl
  have hst'ct : st'.res.ct = if stR.res.resEpoch ∈ ack'.ctRec then none else stR.res.ct := rfl
  have hst'ek : st'.req.ek =
      if stR.res.resEpoch + 1 ∈ ack'.ekRec then none else stR.req.ek := rfl
  refine ⟨?_, partyInv_recv_noKey_peer hR hS hmsg hns ekPeer' ack' chunks' hstable hct⟩
  refine { hR with
    req_parity := hpRes
    req_lower := hR.req_lower.trans hqle
    init_acks := ⟨hctsub hR.init_acks.1, hctsub hR.init_acks.2⟩
    init_ek_acks := ⟨heksub hR.init_ek_acks.1, heksub hR.init_ek_acks.2⟩
    ek_T := ?_
    dk_exact := ?_
    ek_acked := ?_
    enc_current := ?_
    ct_T := ?_
    ct_acked := ?_
    enc_ekRec := fun e he henc => heksub (hR.enc_ekRec e he henc)
    enc_prevCt := fun e he henc => hctsub (hR.enc_prevCt e he henc)
    ekPeer_T := hekT
    ekPeer_parity := fun e he => (hekpar e he).1
    ekPeer_le := fun e he => (hekpar e he).2
    key_req := ?_
    ctRec_req_enc := ?_
    ctRec_req_le := ?_
    ctRec_res_peer := ?_
    ctRec_res_le := ?_
    ctRec_req_closed := ?_
    ctRec_res_closed := fun t ht hp hlt => hctsub (hR.ctRec_res_closed t ht hp hlt)
    ekRec_res := ?_
    ekRec_req := ?_
    buffer := hbuf
    tcur_le := recv_tcur_le hR hS hmsg ack' (by rw [hct])
    msgs := fun j ρ' t' hj => (hR.msgs j ρ' t' hj).mono rfl hqle hctsub heksub }
  · intro pk hpk
    rw [hst'ek] at hpk
    split at hpk
    · contradiction
    · exact hR.ek_T pk hpk
  · intro e
    change stR.req.dk.lookup e =
      if e % 2 = roleR.reqParity ∧ e ∉ ack'.ctRec then T.secret e else none
    rw [hR.dk_exact]
    by_cases hp : e % 2 = roleR.reqParity
    · simp only [hp, true_and, hmemreq e hp]
    · simp [hp]
  · intro hek
    rw [hst'ek] at hek
    change (T (stR.res.resEpoch + 1)).keypair = none ∨
      stR.res.resEpoch + 1 ∈ ack'.ekRec
    by_cases h : stR.res.resEpoch + 1 ∈ ack'.ekRec
    · exact Or.inr h
    · rw [ite_eq_right h] at hek
      exact (hR.ek_acked hek).imp_right (fun h' => heksub h')
  · intro round henc
    rw [hst'res] at henc
    rw [hst'ct, hst'ack]
    by_cases hin : stR.res.resEpoch ∈ ack'.ctRec
    · exact Or.inr hin
    · rw [ite_eq_right hin]
      exact (hR.enc_current round henc).imp_right (fun h => hctsub h)
  · intro c hc
    rw [hst'ct] at hc
    split at hc
    · contradiction
    · exact hR.ct_T c hc
  · intro hin
    exact ite_eq_left (show stR.res.resEpoch ∈ ack'.ctRec from hin)
  · intro e he hp
    change keyR e.toNat = if e ∈ ack'.ctRec then (T e).receivedKey else none
    simp only [hR.key_req e he hp, hmemreq e hp]
  · intro t ht hpos hp
    rw [hst'ack, hmemreq t hp] at ht
    exact hR.ctRec_req_enc t ht hpos hp
  · intro t ht hp
    rw [hst'ack, hmemreq t hp] at ht
    rw [hst'req]
    exact (hR.ctRec_req_le t ht hp).trans hqle
  · intro t ht hp
    rw [hst'ack, hct, mem_recvAck_ctRec] at ht
    rcases ht with h | ⟨hfl, rfl⟩
    · exact hR.ctRec_res_peer t h hp
    · exact recv_flag_ct_peer hS hmsg hfl
  · intro t ht hp
    rw [hst'ack, hct, mem_recvAck_ctRec] at ht
    rw [hst'res]
    rcases ht with h | ⟨-, rfl⟩
    · exact hR.ctRec_res_le t h hp
    · exact htReqle
  · intro t ht hp hlt
    rw [hst'req] at hlt
    apply hctsub
    have hle : t ≤ stR.req.reqEpoch := by
      cases roleR <;> simp only [Role.reqParity] at hp hpRes hreqpar <;> omega
    rcases lt_or_eq_of_le hle with hlt' | rfl
    · exact hR.ctRec_req_closed t ht hp hlt'
    · exact recv_advance_prev hR hS hmsg (by omega)
  · intro t ht hpos hp
    rw [hst'ack] at ht
    rw [hst'ekPeer]
    by_cases hold : t ∈ (incorporateAck stR.ack ρ).ekRec
    · rw [mem_recvAck_ekRec] at hold
      rcases hold with h | ⟨-, rfl⟩
      · have := hR.ekRec_res t h hpos hp
        rw [hstable t this]
        exact this
      · exfalso
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hpReqO <;> omega
    · exact (heknew t ht hold).2
  · intro t ht hpos hp
    rw [hst'ack] at ht
    by_cases hold : t ∈ (incorporateAck stR.ack ρ).ekRec
    · rw [mem_recvAck_ekRec] at hold
      rcases hold with h | ⟨hfl, rfl⟩
      · exact hR.ekRec_req t h hpos hp
      · exact recv_flag_ek_peerKey hR hS hmsg hfl hpos
    · exfalso
      have := (heknew t ht hold).1
      cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp this <;> omega

omit hR hS hmsg in
/-- The receive-state constructor exposes exactly the buffer consistency conditions. -/
lemma bufferConsistent_recvFinish (st : State Par EK DK CT Sym) (q : ℤ)
    (ekPeer' : ℤ → Option EK) (dk' : List (ℤ × DK)) (chunks' : Finset (ℕ × Sym))
    (ack' : Acknowledgements)
    (h : if q ∈ ack'.ctRec then chunks' = ∅
      else if (ekPeer' (q + 1)).isNone = true then
        match (T (q + 1)).keypair with
        | none => chunks' = ∅
        | some (pk, _) => ∃ I, chunks' = payloadChunks ecEk pk I ∧ I.card < ecEk.ec.nchunk
      else
        match (T q).enc with
        | none => chunks' = ∅
        | some round => ∃ I, chunks' = payloadChunks ecCt round.ciphertext I ∧
          I.card < ecCt.ec.nchunk) :
    BufferConsistent ecEk ecCt T (recvFinish st q ekPeer' dk' chunks' ack') := h

/-! ## The buffer before a payload chunk is processed -/

/-- A new public-key payload has a positive responder epoch if its peer key is absent. -/
lemma recv_tRes_pos_of_keypair (hkp : ((T (ρ.tRes + 1)).keypair).isSome = true)
    (hnone : (stR.res.ekPeer (ρ.tRes + 1)).isNone = true) : 0 < ρ.tRes := by
  have hpos := hS.keypair_pos _ hkp
  by_contra hn
  have heq : ρ.tRes = 0 := by omega
  have hp := recv_tRes_parity hS hmsg
  have hpar : (1 : ℤ) % 2 = roleR.resParity := by
    cases roleR <;> simp_all [Role.reqParity, Role.resParity]
  have hsome := hR.ekRec_res 1 hR.init_ek_acks.2 (by omega) hpar
  rw [heq, zero_add, Option.isNone_iff_eq_none] at hnone
  rw [hnone] at hsome
  cases hsome

/-- If the receiver has acknowledged the positive epoch `ρ.tRes`, it has decoded the peer's
public key for `ρ.tRes + 1`. -/
lemma recv_ekPeer_of_ctRec (hpos : 0 < ρ.tRes) (hin : ρ.tRes ∈ stR.ack.ctRec) :
    (stR.res.ekPeer (ρ.tRes + 1)).isSome = true := by
  have hpar := recv_tRes_parity hS hmsg
  have henc := hR.ctRec_req_enc _ hin hpos hpar
  have hparS : ρ.tRes % 2 = roleR.peer.resParity := by simpa using hpar
  have hek := hS.enc_ekRec _ hparS henc
  have hparS' : (ρ.tRes + 1) % 2 = roleR.peer.reqParity := by
    cases roleR <;> simp only [Role.peer, Role.reqParity] at hpar ⊢ <;> omega
  exact hS.ekRec_req _ hek (by omega) hparS'

/-- The old buffer is consistent at the received epoch before processing a chunk.
If the requester epoch advances, the buffer is empty. -/
lemma recv_buffer_unchanged (hns : ¬ ρ.tRes < stR.req.reqEpoch) :
    BufferConsistent ecEk ecCt T
      (recvFinish stR ρ.tRes stR.res.ekPeer stR.req.dk stR.req.receivedChunks
        (incorporateAck stR.ack ρ)) := by
  by_cases hadv : stR.req.reqEpoch < ρ.tRes
  · have hprev := recv_advance_prev hR hS hmsg hadv
    have hbuf := hR.buffer
    unfold BufferConsistent at hbuf
    rw [ite_eq_left hprev] at hbuf
    exact bufferConsistent_of_empty _ _ _ _ hbuf
  · have hq : stR.req.reqEpoch = ρ.tRes := by omega
    have hiff := recvAck_req_iff hS hmsg _ (recv_tRes_parity hS hmsg)
    have hbuf := hR.buffer
    unfold BufferConsistent at hbuf ⊢
    simp only [recvFinish, hiff]
    rw [hq] at hbuf
    exact hbuf

/-- Until the receiver decodes the peer's key, the buffer and the incoming key chunk
belong to the same encapsulation key for epoch `ρ.tRes + 1`. -/
lemma recv_buffer_pk (hns : ¬ ρ.tRes < stR.req.reqEpoch) (hbit : ρ.bit = some 0)
    (hnone : (stR.res.ekPeer (ρ.tRes + 1)).isNone = true) :
    ρ.tRes ∉ stR.ack.ctRec ∧
    ∃ pk sk i I, (T (ρ.tRes + 1)).keypair = some (pk, sk) ∧
      ρ.ch = some (ecEk.encode pk i) ∧
      stR.req.receivedChunks = payloadChunks ecEk pk I ∧ I.card < ecEk.ec.nchunk := by
  have m := recv_msgInv hS hmsg
  obtain ⟨pk, sk, i, hkp, hch⟩ := m.pk_chunk hbit
  have hpos := recv_tRes_pos_of_keypair hR hS hmsg (by rw [hkp]; rfl) hnone
  have hqnot : ρ.tRes ∉ stR.ack.ctRec := by
    intro hin
    have := recv_ekPeer_of_ctRec hR hS hmsg hpos hin
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at this
    cases this
  have hbuf := recv_buffer_unchanged hR hS hmsg hns
  have hiff := recvAck_req_iff hS hmsg _ (recv_tRes_parity hS hmsg)
  simp only [BufferConsistent, recvFinish, hiff, hqnot, ite_false, hnone, ite_true,
    hkp] at hbuf
  obtain ⟨I, hI, hcard⟩ := hbuf
  exact ⟨hqnot, pk, sk, i, I, hkp, hch, hI, hcard⟩

/-- Until the receiver acknowledges the ciphertext, the buffer and the incoming ciphertext
chunk belong to the same ciphertext for epoch `ρ.tRes`. -/
lemma recv_buffer_ct (hns : ¬ ρ.tRes < stR.req.reqEpoch) (hbit : ρ.bit = some 1)
    (hqnot : ρ.tRes ∉ stR.ack.ctRec) (ch : ℕ × Sym) (hch : ρ.ch = some ch) :
    ∃ round i I, (T ρ.tRes).enc = some round ∧ ch = ecCt.encode round.ciphertext i ∧
      stR.req.receivedChunks = payloadChunks ecCt round.ciphertext I ∧ I.card < ecCt.ec.nchunk := by
  have m := recv_msgInv hS hmsg
  obtain ⟨round, i, henc, hchi⟩ := m.ct_chunk hbit ch hch
  have hsome := recv_bit1_ekPeer hR hS hmsg hbit
  have hbuf := recv_buffer_unchanged hR hS hmsg hns
  have hiff := recvAck_req_iff hS hmsg _ (recv_tRes_parity hS hmsg)
  have hnotnone : (stR.res.ekPeer (ρ.tRes + 1)).isNone = false := by
    simpa using hsome
  simp only [BufferConsistent, recvFinish, hiff, hqnot, ite_false, hnotnone,
    Bool.false_eq_true, henc] at hbuf
  obtain ⟨I, hI, hcard⟩ := hbuf
  exact ⟨round, i, I, henc, hchi, hI, hcard⟩

/-! ## The stale case -/

/-- A stale receive can add only an encapsulation-key acknowledgement. Both party
invariants are preserved. -/
lemma partyInv_recv_stale (hst : ρ.tRes < stR.req.reqEpoch) :
    PartyInv roleR ecEk ecCt T { stR with ack := incorporateAck stR.ack ρ } stS msgsR keyR
        (max tcurR ρ.sendingEpoch) ∧
      PartyInv roleR.peer ecEk ecCt T stS { stR with ack := incorporateAck stR.ack ρ } msgsS keyS
        tcurS := by
  have hct : (incorporateAck stR.ack ρ).ctRec = stR.ack.ctRec := by
    ext t
    rw [mem_recvAck_ctRec]
    constructor
    · rintro (h | ⟨hfl, rfl⟩)
      · exact h
      · exact hS.msgs_stale n ρ tsnd hmsg hst hfl
    · exact Or.inl
  have hack : incorporateAck stR.ack ρ =
      { stR.ack with ekRec := (incorporateAck stR.ack ρ).ekRec } := by
    exact congrArg (fun flags => Acknowledgements.mk (incorporateAck stR.ack ρ).ekRec flags) hct
  have heksub := incorporateAck_ekRec_mono stR.ack ρ
  have htcur := recv_tcur_le hR hS hmsg (incorporateAck stR.ack ρ) (fun _ h => h)
  obtain ⟨-, -, hpReqO, -⟩ := recv_parity_facts hR hS hmsg
  rw [hack] at htcur ⊢
  refine ⟨?_, { hS with }⟩
  refine { hR with
    init_ek_acks := ⟨heksub hR.init_ek_acks.1, heksub hR.init_ek_acks.2⟩
    ek_acked := fun hek => (hR.ek_acked hek).imp_right (fun h' => heksub h')
    enc_ekRec := fun e he henc => heksub (hR.enc_ekRec e he henc)
    ekRec_res := ?_
    ekRec_req := ?_
    tcur_le := htcur
    msgs := fun j ρ' t' hj => (hR.msgs j ρ' t' hj).mono rfl le_rfl (fun _ h => h) heksub }
  · intro t ht hpos hp
    rw [mem_recvAck_ekRec] at ht
    rcases ht with h | ⟨-, rfl⟩
    · exact hR.ekRec_res t h hpos hp
    · exfalso
      cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hpReqO <;> omega
  · intro t ht hpos hp
    rw [mem_recvAck_ekRec] at ht
    rcases ht with h | ⟨hfl, rfl⟩
    · exact hR.ekRec_req t h hpos hp
    · exact recv_flag_ek_peerKey hR hS hmsg hfl hpos

end Receive

end oppRkemCKA
