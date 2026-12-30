/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript
public import SecureMessaging.SCKA.OppRKEM.Correctness.RecvSpec
public import SecureMessaging.SCKA.Correctness

/-!
# Opp-RKEM transcript invariant

`PartyInv` relates the state of a party, the state of its peer, and the party's message table,
key table and epoch in the correctness game to one transcript. Fresh and updated encapsulation
keys are distinguished by receipt of the preceding ciphertext. A party may retain both its
current decapsulation key and one future decapsulation key.

The invariant uses three epochs:

* The *sending horizon* `st.ack.sendingHorizon` of a party: the greatest `t ≥ 0` with `t` and
  `t - 1` in `st.ack.ctRec`. Every positive epoch up to it is in `ctRec`
  (`sendingHorizon_prefix`), so both key tables hold its keys (`keys_of_ctRec`).
* The *sending epoch* `msg.sendingEpoch` of a message: the sender's sending horizon when it
  created `msg`. A send reports it to the game as `tsnd`, and a receive of `msg` as `trcv`.
* The *game epoch* `tcur` of a party: a send sets it to `tsnd`, and a receive raises it to
  `max tcur trcv`.

`PartyInv.tcur_le` bounds the game epoch by the sending horizon, which gives the game's
monotonicity and known-prefix assertions (`knownPrefix_of_partyInv`). If all recorded rounds
agree, a key of one party is compatible with the key table of the other (`keys_compatible`).
Both initial states satisfy the invariant for the bootstrap transcript (`partyInv_initial`).
-/

@[expose] public section

open ErasureCodePayload

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-- The chunk buffer holds fewer chunks than decoding needs, all of the payload that the party
currently expects: no chunk once `reqEpoch ∈ ctRec`; chunks of the peer's encapsulation key for
epoch `reqEpoch + 1` while that key is not decoded; chunks of the ciphertext of `reqEpoch`
afterwards. The buffer is empty if the transcript does not contain that payload yet. -/
def BufferConsistent (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (T : Transcript EK DK CT K) (st : State Par EK DK CT Sym) : Prop :=
  if st.req.reqEpoch ∈ st.ack.ctRec then st.req.receivedChunks = ∅
  else if (st.res.ekPeer (st.req.reqEpoch + 1)).isNone then
    match (T (st.req.reqEpoch + 1)).keypair with
    | none => st.req.receivedChunks = ∅
    | some (ek, _) => ∃ I, st.req.receivedChunks = payloadChunks ecEk ek I ∧
        I.card < ecEk.ec.nchunk
  else
    match (T st.req.reqEpoch).enc with
    | none => st.req.receivedChunks = ∅
    | some round => ∃ I, st.req.receivedChunks = payloadChunks ecCt round.ciphertext I ∧
        I.card < ecCt.ec.nchunk

/-- Honesty of a recorded message `(msg, tsnd)` of the party `role`, with respect to the
transcript `T` and the sender's current state `st`. A recorded message can be delivered at any
later time, so honesty is maintained as the sender advances (`MessageInv.transfer` after a send,
`MessageInv.mono` after a receive). -/
structure MessageInv (role : Role) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (T : Transcript EK DK CT K)
    (st : State Par EK DK CT Sym) (msg : Message Sym) (tsnd : ℕ) : Prop where
  /-- The recorded sending epoch is the one carried by the message. -/
  epoch : tsnd = msg.sendingEpoch
  /-- The carried responder epoch has the sender's responder parity. -/
  res_parity : msg.tRes % 2 = resParity role
  /-- The carried requester epoch has the sender's requester parity. -/
  req_parity : msg.tReq % 2 = reqParity role
  /-- The carried responder epoch is at most the sender's current responder epoch. -/
  res_le : msg.tRes ≤ st.res.resEpoch
  /-- The carried requester epoch is at most the sender's current requester epoch. -/
  req_le : msg.tReq ≤ st.req.reqEpoch
  /-- The carried requester epoch is at least its initial value `-1`. -/
  req_lower : -1 ≤ msg.tReq
  /-- An encapsulation-key message carries a chunk of the sender's fresh encapsulation key
  recorded at `msg.tRes + 1`. -/
  ek_chunk : msg.bit = some 0 → ∃ ek dk i,
    (T (msg.tRes + 1)).keypair = some (ek, dk) ∧ msg.ch = some (ecEk.encode ek i)
  /-- A chunk of a ciphertext message encodes the ciphertext recorded at `msg.tRes`. -/
  ct_chunk : msg.bit = some 1 → ∀ ch, msg.ch = some ch → ∃ round i,
    (T msg.tRes).enc = some round ∧ ch = ecCt.encode round.ciphertext i
  /-- A set ciphertext flag is backed by `msg.tReq ∈ ctRec` in the sender's state. -/
  ct_flag : msg.ack.ctRec = true → msg.tReq ∈ st.ack.ctRec
  /-- A set encapsulation-key flag is backed by `msg.tReq + 1 ∈ ekRec` in the sender's state. -/
  ek_flag : msg.ack.ekRec = true → msg.tReq + 1 ∈ st.ack.ekRec
  /-- A ciphertext message is sent only after the peer acknowledged the sender's encapsulation
  key for `msg.tRes + 1`. -/
  bit1_acked : msg.bit = some 1 → msg.tRes + 1 ∈ st.ack.ekRec
  /-- A ciphertext message has a positive responder epoch. -/
  bit1_pos : msg.bit = some 1 → 0 < msg.tRes
  /-- Every positive epoch up to the sending epoch is in the sender's `ctRec`. -/
  sendingEpoch_mem : ∀ e : ℤ, 0 < e → e ≤ msg.sendingEpoch → e ∈ st.ack.ctRec
  /-- A positive requester-parity epoch up to the sending epoch is at most the carried requester
  epoch, and the ciphertext flag is set if the two are equal. -/
  sendingEpoch_req : ∀ e : ℤ, 0 < e → e ≤ msg.sendingEpoch → e % 2 = reqParity role →
    e ≤ msg.tReq ∧ (e = msg.tReq → msg.ack.ctRec = true)

/-- The invariant of the party `role` for the transcript `T`. Here `st` is the party's state,
`peer` the state of the other party, `ownMsgs` the party's message table in the game, `ownKey`
its key table and `tcur` its game epoch. -/
structure PartyInv (role : Role) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (T : Transcript EK DK CT K)
    (st peer : State Par EK DK CT Sym) (ownMsgs : ℕ → Option (Message Sym × ℕ))
    (ownKey : ℕ → Option K) (tcur : ℕ) : Prop where
  -- Epoch counters.
  /-- The responder epoch has the party's responder parity. -/
  res_parity : st.res.resEpoch % 2 = resParity role
  /-- The requester epoch has the party's requester parity. -/
  req_parity : st.req.reqEpoch % 2 = reqParity role
  /-- The responder epoch is at least its initial value `-1`. -/
  res_lower : -1 ≤ st.res.resEpoch
  /-- The requester epoch is at least its initial value `-1`. -/
  req_lower : -1 ≤ st.req.reqEpoch
  /-- The initial ciphertext acknowledgements of epochs `-1` and `0` remain. -/
  init_acks : (-1 : ℤ) ∈ st.ack.ctRec ∧ (0 : ℤ) ∈ st.ack.ctRec
  /-- The initial encapsulation-key acknowledgements of epochs `0` and `1` remain. -/
  init_ek_acks : (0 : ℤ) ∈ st.ack.ekRec ∧ (1 : ℤ) ∈ st.ack.ekRec
  /-- The responder epoch is at most one exchange ahead of the peer's requester epoch. -/
  res_le_peer_req : st.res.resEpoch ≤ peer.req.reqEpoch + 2
  /-- The peer's requester epoch is at most the party's responder epoch. -/
  peer_req_le_res : peer.req.reqEpoch ≤ st.res.resEpoch
  -- The party's key pairs, recorded at requester-parity epochs.
  /-- Key pairs are recorded only at positive epochs. -/
  keypair_pos : ∀ e, (T e).keypair.isSome = true → 0 < e
  /-- No key pair of the party is recorded beyond epoch `resEpoch + 1`. -/
  keypair_future : ∀ e, e % 2 = reqParity role → st.res.resEpoch + 1 < e →
    (T e).keypair = none
  /-- The retained encapsulation key is the one recorded at `resEpoch + 1`. -/
  ek_T : ∀ ek, st.req.ek = some ek →
    ∃ dk, (T (st.res.resEpoch + 1)).keypair = some (ek, dk)
  /-- The party holds the decapsulation key `T.dk e` at each requester-parity epoch `e` whose
  ciphertext it has not received, and no other decapsulation key. -/
  dk_exact : ∀ e, st.req.dk.lookup e =
    if e % 2 = reqParity role ∧ e ∉ st.ack.ctRec then T.dk e else none
  /-- If no encapsulation key is retained, then none was generated for `resEpoch + 1` or the
  peer acknowledged it. -/
  ek_acked : st.req.ek = none →
    (T (st.res.resEpoch + 1)).keypair = none ∨ st.res.resEpoch + 1 ∈ st.ack.ekRec
  /-- A key pair is recorded at `resEpoch + 1` if this epoch is positive. -/
  keypair_current : 0 < st.res.resEpoch + 1 →
    (T (st.res.resEpoch + 1)).keypair.isSome = true
  -- The party's rounds, recorded at responder-parity epochs.
  /-- No round of the party is recorded beyond its responder epoch. -/
  enc_future : ∀ e, e % 2 = resParity role → st.res.resEpoch < e → (T e).enc = none
  /-- The ciphertext of the current round, if recorded, is retained or acknowledged. -/
  enc_current : ∀ round, (T st.res.resEpoch).enc = some round →
    st.res.ct = some round.ciphertext ∨ st.res.resEpoch ∈ st.ack.ctRec
  /-- The retained ciphertext is the one recorded at the responder epoch. -/
  ct_T : ∀ ct, st.res.ct = some ct → ∃ round,
    (T st.res.resEpoch).enc = some round ∧ round.ciphertext = ct
  /-- An acknowledged ciphertext is no longer retained. -/
  ct_acked : st.res.resEpoch ∈ st.ack.ctRec → st.res.ct = none
  /-- A round of the party at `e` is recorded only after the peer acknowledged the party's
  encapsulation key for `e + 1`. -/
  enc_ekRec : ∀ e, e % 2 = resParity role → (T e).enc.isSome = true →
    e + 1 ∈ st.ack.ekRec
  -- Encapsulation keys of the peer.
  /-- A stored key of the peer is the transcript's `T.ekPeer` for that epoch: the fresh key, or
  the updated key once the party received the preceding ciphertext. -/
  ekPeer_T : ∀ e ek, st.res.ekPeer e = some ek → T.ekPeer st.ack.ctRec e = some ek
  /-- Keys of the peer are stored at responder-parity epochs. -/
  ekPeer_parity : ∀ e, (st.res.ekPeer e).isSome = true → e % 2 = resParity role
  -- The party's key table in the game.
  /-- Epoch `0` has no key. -/
  key_zero : ownKey 0 = none
  /-- At a positive responder-parity epoch, the key table holds the encapsulated key of the
  recorded round. -/
  key_res : ∀ e : ℤ, 0 < e → e % 2 = resParity role → ownKey e.toNat = (T e).key
  /-- At a positive requester-parity epoch, the key table holds the decapsulated key of the
  recorded round once the epoch is in `ctRec`, and no key before. -/
  key_req : ∀ e : ℤ, 0 < e → e % 2 = reqParity role →
    ownKey e.toNat = if e ∈ st.ack.ctRec then (T e).receivedKey else none
  -- Ciphertext acknowledgements.
  /-- A positive requester-parity epoch in `ctRec`, a decapsulation by the party, has a
  recorded round. -/
  ctRec_req_enc : ∀ e ∈ st.ack.ctRec, 0 < e → e % 2 = reqParity role →
    (T e).enc.isSome = true
  /-- Requester-parity epochs in `ctRec` are at most the requester epoch. -/
  ctRec_req_le : ∀ e ∈ st.ack.ctRec, e % 2 = reqParity role → e ≤ st.req.reqEpoch
  /-- A responder-parity epoch in `ctRec` is in the peer's `ctRec`: the peer decapsulated it. -/
  ctRec_res_peer : ∀ e ∈ st.ack.ctRec, e % 2 = resParity role → e ∈ peer.ack.ctRec
  /-- Responder-parity epochs in `ctRec` are at most the responder epoch. -/
  ctRec_res_le : ∀ e ∈ st.ack.ctRec, e % 2 = resParity role → e ≤ st.res.resEpoch
  /-- Every positive requester-parity epoch below the requester epoch is in `ctRec`. -/
  ctRec_req_closed : ∀ e : ℤ, 0 < e → e % 2 = reqParity role → e < st.req.reqEpoch →
    e ∈ st.ack.ctRec
  /-- Every positive responder-parity epoch below the responder epoch is in `ctRec`. -/
  ctRec_res_closed : ∀ e : ℤ, 0 < e → e % 2 = resParity role → e < st.res.resEpoch →
    e ∈ st.ack.ctRec
  -- Encapsulation-key acknowledgements.
  /-- At a positive responder-parity epoch in `ekRec`, the party stores a key of the peer. -/
  ekRec_res : ∀ e ∈ st.ack.ekRec, 0 < e → e % 2 = resParity role →
    (st.res.ekPeer e).isSome = true
  /-- At a positive requester-parity epoch in `ekRec`, the peer stores a key of the party. -/
  ekRec_req : ∀ e ∈ st.ack.ekRec, 0 < e → e % 2 = reqParity role →
    (peer.res.ekPeer e).isSome = true
  -- Chunk buffer, game epoch and recorded messages.
  /-- The chunk buffer is honest for the payload currently expected. -/
  buffer : BufferConsistent ecEk ecCt T st
  /-- The game epoch is at most the sending horizon. -/
  tcur_le : tcur ≤ st.ack.sendingHorizon
  /-- Every recorded message is honest. -/
  msgs : ∀ n msg tsnd, ownMsgs n = some (msg, tsnd) → MessageInv role ecEk ecCt T st msg tsnd
  /-- If a message with a set ciphertext flag has a lower responder epoch than another message,
  its requester epoch is at most the other's, and the other's flag is set if they are equal. -/
  msgs_flag_mono : ∀ n n' msg msg' tsnd tsnd', ownMsgs n = some (msg, tsnd) →
    ownMsgs n' = some (msg', tsnd') → msg.tRes < msg'.tRes → msg.ack.ctRec = true →
    msg.tReq ≤ msg'.tReq ∧ (msg.tReq = msg'.tReq → msg'.ack.ctRec = true)
  /-- A message that the peer treats as stale acknowledges only a ciphertext that the peer has
  already recorded. -/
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
    t % 2 = reqParity role ∨ t % 2 = resParity role := by
  parity_omega role

/-- If `t` and `t - 1` are in `ctRec`, so is every positive epoch up to `t`. -/
lemma ctRec_prefix (h : PartyInv role ecEk ecCt T st peer ownMsgs ownKey tcur)
    (t : ℤ) (ht : t ∈ st.ack.ctRec) (ht' : t - 1 ∈ st.ack.ctRec) :
    ∀ s : ℤ, 0 < s → s ≤ t → s ∈ st.ack.ctRec := by
  intro s hs hst
  rcases parity_cases role t with hpt | hpt
  · have hle := h.ctRec_req_le t ht hpt
    have hle' := h.ctRec_res_le (t - 1) ht' (by parity_omega role)
    rcases parity_cases role s with hps | hps
    · rcases lt_or_eq_of_le hst with hlt | rfl
      · exact h.ctRec_req_closed s hs hps (by omega)
      · exact ht
    · by_cases hst' : s = t - 1
      · subst hst'; exact ht'
      · exact h.ctRec_res_closed s hs hps (by parity_omega role)
  · have hle := h.ctRec_res_le t ht hpt
    have hle' := h.ctRec_req_le (t - 1) ht' (by parity_omega role)
    rcases parity_cases role s with hps | hps
    · by_cases hst' : s = t - 1
      · subst hst'; exact ht'
      · exact h.ctRec_req_closed s hs hps (by parity_omega role)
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
    have hp' : t % 2 = resParity role.peer := by simpa using hp
    refine ⟨?_, ?_⟩
    · rw [h.key_req t hpos hp, ite_eq_left ht, EpochTranscript.receivedKey, hck]
      simp
    · rw [h'.key_res t hpos hp', EpochTranscript.key, hck]
      simp
  · have hpeer := h.ctRec_res_peer t ht hp
    have hp' : t % 2 = reqParity role.peer := by simpa using hp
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
  · have hp' : (e : ℤ) % 2 = resParity role.peer := by simpa using hp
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
  · have hp' : (e : ℤ) % 2 = reqParity role.peer := by simpa using hp
    have hr := h.key_res e hepos hp
    have hs := h'.key_req e hepos hp'
    simp only [Int.toNat_natCast] at hr hs
    rw [T.receivedKey_eq_key hagree] at hs
    by_cases hack : (e : ℤ) ∈ peer.ack.ctRec
    · rw [ite_eq_left hack] at hs
      exact Or.inr (hs.trans (hr.symm.trans hkey))
    · rw [ite_eq_right hack] at hs
      exact Or.inl hs

/-! ## Initialization -/

/-- Both initialized parties satisfy the local invariant for the bootstrap transcript. -/
theorem partyInv_initial (role : Role) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    PartyInv (K := K) role ecEk ecCt (Transcript.initial ik.2)
      (initialState role ik) (initialState role.peer ik)
      (fun _ => none) (fun _ => none) 0 := by
  cases role <;> constructor <;> intros
  all_goals
    simp_all only [initialState, initA, initB, ↓reduceIte, Int.reduceNeg, Int.neg_emod_two,
      Int.one_emod_two, resParity, EuclideanDomain.zero_mod, reqParity,
      Std.le_refl, Left.neg_nonpos_iff, zero_le_one, Finset.mem_insert, Finset.mem_singleton,
      neg_eq_zero, one_ne_zero, or_false, zero_eq_neg, or_true, and_self, zero_ne_one,
      Role.peer, reduceCtorEq, Int.reduceAdd, neg_le_self_iff, Transcript.initial,
      Option.isSome_ite, zero_lt_one, EuclideanDomain.mod_eq_zero,
      neg_add_cancel, ite_eq_right_iff, imp_false,
      List.lookup_nil, not_or, Transcript.dk, Option.isSome_none, Bool.false_eq_true,
      Transcript.updatedPair, Option.map_none, right_eq_ite_iff, and_imp,
      or_self, lt_self_iff_false,
      sub_eq_neg_self, Function.update_apply, Option.ite_none_right_eq_some,
      Option.some.injEq, Transcript.ekPeer, sub_self, Option.map_some,
      zero_add, EpochTranscript.key, EpochTranscript.receivedKey, ite_self,
      BufferConsistent, Acknowledgements.sendingHorizon,
      zero_le, Nat.ofNat_nonneg, Option.isSome_some]
  all_goals first | omega | (split_ifs <;> simp_all; omega)

end oppRkemCKA
