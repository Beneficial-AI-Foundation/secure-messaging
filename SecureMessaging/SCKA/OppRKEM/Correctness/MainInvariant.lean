/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript
public import SecureMessaging.SCKA.OppRKEM.Correctness.Recv
public import SecureMessaging.SCKA.Correctness

/-!
# Opp-RKEM transcript invariant

The invariant relates both local states and the correctness game's message and key tables to
one transcript. Fresh and updated public keys are distinguished by receipt of the preceding
ciphertext. A party may retain both its current secret key and one future secret key.
-/

@[expose] public section

open ErasureCodePayload

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- The pending buffer is an honest below-threshold subset of the expected payload. -/
def BufferConsistent (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (T : Transcript EK DK CT K) (st : State Par EK DK CT Sym) : Prop :=
  if st.req.reqEpoch ∈ st.ack.ctRec then st.req.receivedChunks = ∅
  else if (st.res.ekPeer (st.req.reqEpoch + 1)).isNone then
    match (T (st.req.reqEpoch + 1)).keypair with
    | none => st.req.receivedChunks = ∅
    | some (pk, _) => ∃ I, st.req.receivedChunks = payloadChunks ecEk pk I ∧
        I.card < ecEk.ec.nchunk
  else
    match (T st.req.reqEpoch).enc with
    | none => st.req.receivedChunks = ∅
    | some round => ∃ I, st.req.receivedChunks = payloadChunks ecCt round.ciphertext I ∧
        I.card < ecCt.ec.nchunk

/-- A recorded message contains only transcript payloads and justified acknowledgements. -/
structure MessageInv (role : Role) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (T : Transcript EK DK CT K)
    (st : State Par EK DK CT Sym) (msg : Message Sym) (tsnd : ℕ) : Prop where
  epoch : tsnd = msg.sendingEpoch
  res_parity : msg.tRes % 2 = role.resParity
  req_parity : msg.tReq % 2 = role.reqParity
  res_le : msg.tRes ≤ st.res.resEpoch
  req_le : msg.tReq ≤ st.req.reqEpoch
  res_lower : -1 ≤ msg.tRes
  req_lower : -1 ≤ msg.tReq
  pk_chunk : msg.bit = some 0 → ∃ pk sk i,
    (T (msg.tRes + 1)).keypair = some (pk, sk) ∧ msg.ch = some (ecEk.encode pk i)
  ct_chunk : msg.bit = some 1 → ∀ ch, msg.ch = some ch → ∃ round i,
    (T msg.tRes).enc = some round ∧ ch = ecCt.encode round.ciphertext i
  no_chunk : msg.bit = none → msg.ch = none
  ct_flag : msg.ack.ctRec = true → msg.tReq ∈ st.ack.ctRec
  ek_flag : msg.ack.ekRec = true → msg.tReq + 1 ∈ st.ack.ekRec
  bit1_acked : msg.bit = some 1 → msg.tRes + 1 ∈ st.ack.ekRec
  bit1_pos : msg.bit = some 1 → 0 < msg.tRes
  sendingEpoch_mem : ∀ e : ℤ, 0 < e → e ≤ msg.sendingEpoch → e ∈ st.ack.ctRec
  sendingEpoch_req : ∀ e : ℤ, 0 < e → e ≤ msg.sendingEpoch → e % 2 = role.reqParity →
    e ≤ msg.tReq ∧ (e = msg.tReq → msg.ack.ctRec = true)

/-- Local protocol state, transit messages, and emitted keys agree with the transcript. -/
structure PartyInv (role : Role) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (T : Transcript EK DK CT K)
    (st peer : State Par EK DK CT Sym) (ownMsgs : ℕ → Option (Message Sym × ℕ))
    (ownKey : ℕ → Option K) (tcur : ℕ) : Prop where
  res_parity : st.res.resEpoch % 2 = role.resParity
  req_parity : st.req.reqEpoch % 2 = role.reqParity
  res_lower : -1 ≤ st.res.resEpoch
  req_lower : -1 ≤ st.req.reqEpoch
  init_acks : (-1 : ℤ) ∈ st.ack.ctRec ∧ (0 : ℤ) ∈ st.ack.ctRec
  init_ek_acks : (0 : ℤ) ∈ st.ack.ekRec ∧ (1 : ℤ) ∈ st.ack.ekRec
  res_le_peer_req : st.res.resEpoch ≤ peer.req.reqEpoch + 2
  peer_req_le_res : peer.req.reqEpoch ≤ st.res.resEpoch
  keypair_pos : ∀ e, (T e).keypair.isSome = true → 0 < e
  keypair_future : ∀ e, e % 2 = role.reqParity → st.res.resEpoch + 1 < e →
    (T e).keypair = none
  ek_T : ∀ pk, st.req.ek = some pk →
    ∃ sk, (T (st.res.resEpoch + 1)).keypair = some (pk, sk)
  dk_exact : ∀ e, st.req.dk.lookup e =
    if e % 2 = role.reqParity ∧ e ∉ st.ack.ctRec then T.secret e else none
  updated_exact : ∀ e, 0 < e → e % 2 = role.reqParity →
    (e ∈ st.req.updated ↔ e = 1 ∨ (T (e - 1)).enc.isSome = true)
  ek_acked : st.req.ek = none →
    (T (st.res.resEpoch + 1)).keypair = none ∨ st.res.resEpoch + 1 ∈ st.ack.ekRec
  keypair_current : 0 < st.res.resEpoch + 1 →
    (T (st.res.resEpoch + 1)).keypair.isSome = true
  enc_future : ∀ e, e % 2 = role.resParity → st.res.resEpoch < e → (T e).enc = none
  enc_current : ∀ round, (T st.res.resEpoch).enc = some round →
    st.res.ct = some round.ciphertext ∨ st.res.resEpoch ∈ st.ack.ctRec
  ct_T : ∀ ct, st.res.ct = some ct → ∃ round,
    (T st.res.resEpoch).enc = some round ∧ round.ciphertext = ct
  ct_acked : st.res.resEpoch ∈ st.ack.ctRec → st.res.ct = none
  enc_ekRec : ∀ e, e % 2 = role.resParity → (T e).enc.isSome = true →
    e + 1 ∈ st.ack.ekRec
  enc_prevCt : ∀ e, e % 2 = role.resParity → (T e).enc.isSome = true →
    e - 1 ∈ st.ack.ctRec
  ekPeer_T : ∀ e pk, st.res.ekPeer e = some pk → T.public st.ack.ctRec e = some pk
  ekPeer_parity : ∀ e, (st.res.ekPeer e).isSome = true → e % 2 = role.resParity
  ekPeer_le : ∀ e, (st.res.ekPeer e).isSome = true → e ≤ st.req.reqEpoch + 1
  key_zero : ownKey 0 = none
  key_res : ∀ e : ℤ, 0 < e → e % 2 = role.resParity → ownKey e.toNat = (T e).key
  key_req : ∀ e : ℤ, 0 < e → e % 2 = role.reqParity →
    ownKey e.toNat = if e ∈ st.ack.ctRec then (T e).receivedKey else none
  ctRec_req_enc : ∀ e ∈ st.ack.ctRec, 0 < e → e % 2 = role.reqParity →
    (T e).enc.isSome = true
  ctRec_req_le : ∀ e ∈ st.ack.ctRec, e % 2 = role.reqParity → e ≤ st.req.reqEpoch
  ctRec_res_peer : ∀ e ∈ st.ack.ctRec, e % 2 = role.resParity → e ∈ peer.ack.ctRec
  ctRec_res_le : ∀ e ∈ st.ack.ctRec, e % 2 = role.resParity → e ≤ st.res.resEpoch
  ctRec_req_closed : ∀ e : ℤ, 0 < e → e % 2 = role.reqParity → e < st.req.reqEpoch →
    e ∈ st.ack.ctRec
  ctRec_res_closed : ∀ e : ℤ, 0 < e → e % 2 = role.resParity → e < st.res.resEpoch →
    e ∈ st.ack.ctRec
  ekRec_res : ∀ e ∈ st.ack.ekRec, 0 < e → e % 2 = role.resParity →
    (st.res.ekPeer e).isSome = true
  ekRec_req : ∀ e ∈ st.ack.ekRec, 0 < e → e % 2 = role.reqParity →
    (peer.res.ekPeer e).isSome = true
  buffer : BufferConsistent ecEk ecCt T st
  tcur_le : tcur ≤ st.ack.sendingHorizon
  msgs : ∀ n msg tsnd, ownMsgs n = some (msg, tsnd) → MessageInv role ecEk ecCt T st msg tsnd
  msgs_flag_mono : ∀ n n' msg msg' tsnd tsnd', ownMsgs n = some (msg, tsnd) →
    ownMsgs n' = some (msg', tsnd') → msg.tRes < msg'.tRes → msg.ack.ctRec = true →
    msg.tReq ≤ msg'.tReq ∧ (msg.tReq = msg'.tReq → msg'.ack.ctRec = true)
  msgs_stale : ∀ n msg tsnd, ownMsgs n = some (msg, tsnd) → msg.tRes < peer.req.reqEpoch →
    msg.ack.ctRec = true → msg.tReq ∈ peer.ack.ctRec

/-- Record a newly emitted key, if there is one. -/
def recordKey (keys : ℕ → Option K) : Option (ℕ × K) → ℕ → Option K
  | none => keys
  | some (e, key) => Function.update keys e (some key)

/-- Recording no new key leaves the key table unchanged. -/
@[simp] theorem recordKey_none (keys : ℕ → Option K) : recordKey keys none = keys := rfl

/-- Recording a key updates exactly its reported epoch. -/
@[simp] theorem recordKey_some (keys : ℕ → Option K) (e : ℕ) (key : K) :
    recordKey keys (some (e, key)) = Function.update keys e (some key) := rfl

namespace PartyInv

variable {role : Role}
  {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
  {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
  {ownMsgs : ℕ → Option (Message Sym × ℕ)} {ownKey peerKey : ℕ → Option K} {tcur : ℕ}

/-- The two parities of a role are the two residues mod 2. -/
lemma parity_cases (role : Role) (t : ℤ) :
    t % 2 = role.reqParity ∨ t % 2 = role.resParity := by
  cases role <;> simp only [Role.reqParity, Role.resParity] <;> omega

/-- If `t` and `t - 1` are in `ctRec`, so is every positive epoch up to `t`. -/
lemma ctRec_prefix (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur)
    (t : ℤ) (ht : t ∈ st.ack.ctRec) (ht' : t - 1 ∈ st.ack.ctRec) :
    ∀ s : ℤ, 0 < s → s ≤ t → s ∈ st.ack.ctRec := by
  intro s hs hst
  rcases parity_cases role t with hpt | hpt
  · have hle := h.ctRec_req_le t ht hpt
    have hle' := h.ctRec_res_le (t - 1) ht' (by
      cases role <;> simp only [Role.reqParity, Role.resParity] at hpt ⊢ <;> omega)
    rcases parity_cases role s with hps | hps
    · rcases lt_or_eq_of_le hst with hlt | rfl
      · exact h.ctRec_req_closed s hs hps (by omega)
      · exact ht
    · by_cases hst' : s = t - 1
      · subst hst'; exact ht'
      · exact h.ctRec_res_closed s hs hps (by
          cases role <;> simp only [Role.reqParity, Role.resParity] at hpt hps ⊢ <;> omega)
  · have hle := h.ctRec_res_le t ht hpt
    have hle' := h.ctRec_req_le (t - 1) ht' (by
      cases role <;> simp only [Role.reqParity, Role.resParity] at hpt ⊢ <;> omega)
    rcases parity_cases role s with hps | hps
    · by_cases hst' : s = t - 1
      · subst hst'; exact ht'
      · exact h.ctRec_req_closed s hs hps (by
          cases role <;> simp only [Role.reqParity, Role.resParity] at hpt hps ⊢ <;> omega)
    · rcases lt_or_eq_of_le hst with hlt | rfl
      · exact h.ctRec_res_closed s hs hps (by omega)
      · exact ht

/-- A positive sending horizon `t` has `t` and `t - 1` in `ctRec`. -/
lemma sendingHorizon_attained (ack : Acknowledgements) (hpos : 0 < ack.sendingHorizon) :
    (ack.sendingHorizon : ℤ) ∈ ack.ctRec ∧ (ack.sendingHorizon : ℤ) - 1 ∈ ack.ctRec := by
  unfold Acknowledgements.sendingHorizon at *
  set F := ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec with hF
  rcases F.eq_empty_or_nonempty with hemp | hne
  · rw [hemp] at hpos
    simp at hpos
  · obtain ⟨t, htF, hsup⟩ := Finset.exists_mem_eq_sup F hne Int.toNat
    rw [hsup] at hpos ⊢
    rw [Finset.mem_filter] at htF
    have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    rw [hcast]
    exact htF

/-- Every positive epoch up to the sending horizon is in `ctRec`. -/
lemma sendingHorizon_prefix
    (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur) :
    ∀ s : ℤ, 0 < s → s ≤ st.ack.sendingHorizon → s ∈ st.ack.ctRec := by
  intro s hs hle
  have hpos : 0 < st.ack.sendingHorizon := by omega
  obtain ⟨ht, ht'⟩ := sendingHorizon_attained st.ack hpos
  exact h.ctRec_prefix _ ht ht' s hs hle

end PartyInv

/-- For every positive epoch in a party's `ctRec`, both game key tables hold a key. -/
lemma keys_of_ctRec
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {role : Role} {st peer : State Par EK DK CT Sym}
    {ownMsgs peerMsgs : ℕ → Option (Message Sym × ℕ)} {ownKey peerKey : ℕ → Option K}
    {tcur tcur' : ℕ}
    (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur)
    (h' : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKey tcur')
    (t : ℤ) (ht : t ∈ st.ack.ctRec) (hpos : 0 < t) :
    ownKey t.toNat ≠ none ∧ peerKey t.toNat ≠ none := by
  rcases PartyInv.parity_cases role t with hp | hp
  · have henc := h.ctRec_req_enc t ht hpos hp
    obtain ⟨round, hck⟩ := Option.isSome_iff_exists.mp henc
    have hp' : t % 2 = role.peer.resParity := by simpa using hp
    refine ⟨?_, ?_⟩
    · rw [h.key_req t hpos hp, ite_eq_left ht, EpochTranscript.receivedKey, hck]
      simp
    · rw [h'.key_res t hpos hp', EpochTranscript.key, hck]
      simp
  · have hpeer := h.ctRec_res_peer t ht hp
    have hp' : t % 2 = role.peer.reqParity := by simpa using hp
    have henc := h'.ctRec_req_enc t hpeer hpos hp'
    obtain ⟨round, hck⟩ := Option.isSome_iff_exists.mp henc
    refine ⟨?_, ?_⟩
    · rw [h.key_res t hpos hp, EpochTranscript.key, hck]
      simp
    · rw [h'.key_req t hpos hp', ite_eq_left hpeer, EpochTranscript.receivedKey, hck]
      simp

/-- The game's known-prefix assertion: for every bound at most the sending horizon, the party's
key table holds a key for every positive epoch up to the bound. -/
lemma knownPrefix_of_partyInv
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {role : Role} {st peer : State Par EK DK CT Sym}
    {ownMsgs peerMsgs : ℕ → Option (Message Sym × ℕ)} {ownKey peerKey : ℕ → Option K}
    {tcur tcur' : ℕ}
    (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur)
    (h' : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKey tcur')
    (bound : ℕ) (hbound : bound ≤ st.ack.sendingHorizon) :
    (List.range (bound + 1)).all (fun t => t = 0 || (ownKey t).isSome) = true := by
  rw [List.all_eq_true]
  intro t ht
  have htle : t ≤ bound := by simpa using List.mem_range.mp ht
  by_cases ht0 : t = 0
  · simp [ht0]
  have hpos : (0 : ℤ) < t := by omega
  have hmem := h.sendingHorizon_prefix t hpos (by omega)
  have hk := (keys_of_ctRec h h' t hmem hpos).1
  simp only [Int.toNat_natCast] at hk
  simp [ht0, Option.isSome_iff_ne_none, hk]

/-- If all transcript rounds agree, a known key is compatible with the peer's key table. -/
theorem keys_compatible
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {role : Role} {st peer : State Par EK DK CT Sym}
    {ownMsgs peerMsgs : ℕ → Option (Message Sym × ℕ)} {ownKey peerKey : ℕ → Option K}
    {tcur tcur' : ℕ}
    (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur)
    (h' : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKey tcur')
    (hagree : T.Agrees) (e : ℕ) (key : K) (hkey : ownKey e = some key) :
    peerKey e = none ∨ peerKey e = some key := by
  by_cases he0 : e = 0
  · subst e
    rw [h.key_zero] at hkey
    cases hkey
  have hepos : 0 < (e : ℤ) := by omega
  rcases PartyInv.parity_cases role e with hp | hp
  · have hp' : (e : ℤ) % 2 = role.peer.resParity := by simpa using hp
    have hr := h.key_req e hepos hp
    have hs := h'.key_res e hepos hp'
    simp only [Int.toNat_natCast] at hr hs
    rw [T.receivedKey_eq_key hagree] at hr
    by_cases hack : (e : ℤ) ∈ st.ack.ctRec
    · rw [ite_eq_left hack] at hr
      exact Or.inr (hs.trans (hr.symm.trans hkey))
    · rw [ite_eq_right hack] at hr
      rw [hr] at hkey
      cases hkey
  · have hp' : (e : ℤ) % 2 = role.peer.reqParity := by simpa using hp
    have hr := h.key_res e hepos hp
    have hs := h'.key_req e hepos hp'
    simp only [Int.toNat_natCast] at hr hs
    rw [T.receivedKey_eq_key hagree] at hs
    by_cases hack : (e : ℤ) ∈ peer.ack.ctRec
    · rw [ite_eq_left hack] at hs
      exact Or.inr (hs.trans (hr.symm.trans hkey))
    · rw [ite_eq_right hack] at hs
      exact Or.inl hs

end oppRkemCKA
