/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Send

/-!
# Opp-RKEM invariant under key generation and encapsulation

## Definitions

Two deterministic functions update the sender's local state after randomized RKEM operations.

* After key generation, `installFresh` advances the sender to responder epoch `t` and stores
  the fresh key pair for epoch `t + 1`.
* After encapsulation, `installEncaps` stores the ciphertext for `t` and updates the
  decapsulation key for `t + 1`.

## Results

Assume both parties satisfy `PartyInv` for a valid transcript with the sender's public parameter.

* If the sender can advance, recording its newly generated pair preserves transcript
  validity and both party invariants (`fresh_supported`).
* If the sender can encapsulate at epoch `t`, recording the round and its key for `t`
  preserves both party invariants (`PartyInv.encaps`, `PartyInv.peer_encaps`).
-/

@[expose] public section

open OracleComp ErasureCodePayload

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-! ## Fresh-key generation -/

/-- Inserting an expected fresh pair preserves a below-threshold receive buffer. -/
theorem BufferConsistent.setKeypair
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st : State Par EK DK CT Sym}
    (h : BufferConsistent ecEk ecCt T st) (e : ℤ) (keys : EK × DK)
    (hempty : (T e).keypair = none) :
    BufferConsistent ecEk ecCt (T.setKeypair e keys) st := by
  unfold BufferConsistent at h ⊢
  split
  · rename_i hc
    simpa only [ite_eq_left hc] using h
  · rename_i hc
    rw [ite_eq_right hc] at h
    split
    · rename_i hc'
      rw [ite_eq_left hc'] at h
      by_cases he : st.req.reqEpoch + 1 = e
      · rw [he, hempty] at h
        simp only [he, Transcript.setKeypair, Function.update_self]
        exact ⟨∅, by simpa using h, by simpa using ecEk.ec.nchunk_pos⟩
      · simpa [Transcript.setKeypair, he] using h
    · rename_i hc'
      rw [ite_eq_right hc'] at h
      simpa only [Transcript.setKeypair_enc] using h

/-- The peer invariant is preserved when the other party samples its next fresh pair. -/
theorem PartyInv.peer_installFresh
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (fresh : EK × DK) (e : ℤ) (he : e = peer.res.resEpoch + 2 + 1)
    (hepos : 1 < e) (hepar : e % 2 = resParity role) (hempty : (T e).keypair = none) :
    PartyInv role ecEk ecCt (T.setKeypair e fresh) st (installFresh peer fresh)
      msgs keys tcur := by
  have he1 : e ≠ 1 := by omega
  have hdifferent : ∀ j, j % 2 = reqParity role → j ≠ e := by
    intro j hj hje
    subst j
    exact reqParity_ne_resParity role (hj.symm.trans hepar)
  have hcurrent : st.res.resEpoch + 1 ≠ e :=
    hdifferent _ ((succ_parity role _).mpr h.res_parity)
  refine { h with
    keypair_pos := ?_
    keypair_future := ?_
    ek_T := ?_
    dk_exact := ?_
    ek_acked := ?_
    keypair_current := ?_
    enc_future := ?_
    enc_current := ?_
    ct_T := ?_
    enc_ekRec := ?_
    ekPeer_T := ?_
    key_res := ?_
    key_req := ?_
    ctRec_req_enc := ?_
    buffer := h.buffer.setKeypair e fresh hempty
    msgs := ?_ }
  · intro j hj
    by_cases hje : j = e
    · omega
    · apply h.keypair_pos j
      simpa [Transcript.setKeypair, hje] using hj
  · intro j hj hbound
    simpa [Transcript.setKeypair, hdifferent j hj] using h.keypair_future j hj hbound
  · intro ek hek
    obtain ⟨dk, hk⟩ := h.ek_T ek hek
    exact ⟨dk, T.setKeypair_preserves e fresh hempty _ _ hk⟩
  · intro j
    rw [h.dk_exact]
    split
    · rename_i hc
      rw [T.setKeypair_dk_of_ne e j fresh he1 (hdifferent j hc.1)]
    · rfl
  · intro hnone
    simpa [Transcript.setKeypair, hcurrent] using h.ek_acked hnone
  · intro hj
    simpa [Transcript.setKeypair, hcurrent] using h.keypair_current hj
  · intro j hp hj
    simpa only [Transcript.setKeypair_enc] using h.enc_future j hp hj
  · intro round hr
    simp only [Transcript.setKeypair_enc] at hr
    exact h.enc_current round hr
  · intro ct hct
    obtain ⟨round, hr, hct⟩ := h.ct_T ct hct
    exact ⟨round, by simpa only [Transcript.setKeypair_enc] using hr, hct⟩
  · intro j hp hj
    apply h.enc_ekRec j hp
    simpa only [Transcript.setKeypair_enc] using hj
  · intro j ek hek
    exact T.setKeypair_ekPeer_preserves e fresh he1 hempty _ j ek (h.ekPeer_T j ek hek)
  · intro j hj hp
    simpa only [EpochTranscript.key, Transcript.setKeypair_enc] using h.key_res j hj hp
  · intro j hj hp
    simpa only [installFresh, EpochTranscript.receivedKey, Transcript.setKeypair_enc]
      using h.key_req j hj hp
  · intro j hj hpos hp
    simpa only [Transcript.setKeypair_enc] using h.ctRec_req_enc j hj hpos hp
  · intro n msg tsnd hm
    exact (h.msgs n msg tsnd hm).transfer le_rfl le_rfl rfl
      (T.setKeypair_preserves e fresh hempty) (fun j round hr => by simpa using hr)

/-- Installing a fresh pair preserves the sender's invariant if the sender can advance and
the new receiving epoch is unacknowledged. -/
theorem PartyInv.fresh
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (fresh : EK × DK) (hcan : canAdvance st = true)
    (hnotack : st.res.resEpoch + 2 + 1 ∉ st.ack.ctRec) :
    PartyInv role ecEk ecCt (T.setKeypair (st.res.resEpoch + 2 + 1) fresh)
      (installFresh st fresh) peer msgs keys tcur := by
  have hguard := (canAdvance_iff st).mp hcan
  have hres := h.res_parity
  have hlower := h.res_lower
  have hepos : 1 < st.res.resEpoch + 2 + 1 := by omega
  have he1 : st.res.resEpoch + 2 + 1 ≠ 1 := by omega
  have hepar : (st.res.resEpoch + 2 + 1) % 2 = reqParity role := by
    parity_omega role
  have hnewpar : (st.res.resEpoch + 2) % 2 = resParity role := by omega
  have hempty := h.keypair_future _ hepar (by omega)
  have hencempty := h.enc_future _ hnewpar (by omega)
  have hctnone := h.ct_acked hguard.2.1
  have hpeerack := h.ctRec_res_peer _ hguard.2.1 hres
  have hpeerle := hpeer.ctRec_req_le _ hpeerack (by simpa using hres)
  have hkeynew : (T.setKeypair (st.res.resEpoch + 2 + 1) fresh).dk
      (st.res.resEpoch + 2 + 1) = some fresh.2 := by
    simp [Transcript.dk, he1, show st.res.resEpoch + 2 + 1 - 1 =
      st.res.resEpoch + 2 by omega, hencempty, Transcript.setKeypair]
  refine { h with
    res_parity := hnewpar
    res_lower := by change -1 ≤ st.res.resEpoch + 2; omega
    res_le_peer_req := by change st.res.resEpoch + 2 ≤ peer.req.reqEpoch + 2; omega
    peer_req_le_res := by
      change peer.req.reqEpoch ≤ st.res.resEpoch + 2
      have := h.peer_req_le_res
      omega
    keypair_pos := ?_
    keypair_future := ?_
    ek_T := ?_
    dk_exact := ?_
    ek_acked := ?_
    keypair_current := ?_
    enc_future := ?_
    enc_current := ?_
    ct_T := ?_
    ct_acked := ?_
    enc_ekRec := ?_
    ekPeer_T := ?_
    key_res := ?_
    key_req := ?_
    ctRec_req_enc := ?_
    ctRec_res_le := ?_
    ctRec_res_closed := ?_
    buffer := ?_
    msgs := ?_ }
  · intro j hj
    by_cases hje : j = st.res.resEpoch + 2 + 1
    · omega
    · apply h.keypair_pos j
      simpa [Transcript.setKeypair, hje] using hj
  · intro j hp hbound
    have hbound' : st.res.resEpoch + 2 + 1 < j := hbound
    have hne : j ≠ st.res.resEpoch + 2 + 1 := by omega
    simpa [Transcript.setKeypair, hne] using h.keypair_future j hp (by omega)
  · intro ek hek
    have hek' : fresh.1 = ek := Option.some.inj hek
    refine ⟨fresh.2, ?_⟩
    simp only [installFresh, Transcript.setKeypair, Function.update_self, Option.some.injEq]
    exact Prod.ext hek' rfl
  · intro j
    change (EpochTable.set st.req.dk (st.res.resEpoch + 2 + 1) (some fresh.2)).lookup j = _
    rw [EpochTable.lookup_set_list]
    change (if j = st.res.resEpoch + 2 + 1 then some fresh.2 else st.req.dk.lookup j) =
      if j % 2 = reqParity role ∧ j ∉ st.ack.ctRec then _ else none
    by_cases hje : j = st.res.resEpoch + 2 + 1
    · subst j
      simp only [ite_true, hepar, hnotack, not_false_eq_true, and_self, hkeynew]
    · rw [ite_eq_right hje, h.dk_exact,
        T.setKeypair_dk_of_ne _ j fresh he1 hje]
  · intro hn
    change some fresh.1 = none at hn
    cases hn
  · intro _
    simp [installFresh, Transcript.setKeypair]
  · intro j hp hj
    apply Eq.trans (T.setKeypair_enc _ j fresh)
    apply h.enc_future j hp
    change st.res.resEpoch + 2 < j at hj
    omega
  · intro round hr
    have hr' : (T (st.res.resEpoch + 2)).enc = some round := by
      simpa [installFresh] using hr
    simp [hencempty] at hr'
  · intro ct hc
    change st.res.ct = some ct at hc
    simp [hctnone] at hc
  · intro _
    exact hctnone
  · intro j hp hj
    apply h.enc_ekRec j hp
    simpa only [Transcript.setKeypair_enc] using hj
  · intro j ek hek
    exact T.setKeypair_ekPeer_preserves _ fresh he1 hempty _ j ek (h.ekPeer_T j ek hek)
  · intro j hj hp
    simpa only [EpochTranscript.key, Transcript.setKeypair_enc] using h.key_res j hj hp
  · intro j hj hp
    simpa only [installFresh, EpochTranscript.receivedKey, Transcript.setKeypair_enc]
      using h.key_req j hj hp
  · intro j hj hpos hp
    simpa only [Transcript.setKeypair_enc] using h.ctRec_req_enc j hj hpos hp
  · intro j hj hp
    change j ≤ st.res.resEpoch + 2
    have := h.ctRec_res_le j hj hp
    omega
  · intro j hj hp hbound
    change j < st.res.resEpoch + 2 at hbound
    by_cases hjr : j = st.res.resEpoch
    · simpa only [installFresh, hjr] using hguard.2.1
    · apply h.ctRec_res_closed j hj hp
      parity_omega role
  · exact h.buffer.setKeypair _ fresh hempty
  · intro n msg tsnd hm
    exact (h.msgs n msg tsnd hm).transfer (st' := installFresh st fresh)
      (by change st.res.resEpoch ≤ st.res.resEpoch + 2; omega) le_rfl rfl
      (T.setKeypair_preserves _ fresh hempty) (fun j round hr => by simpa using hr)

/-- Installing a supported fresh pair preserves validity and both protocol states at the
explicitly extended transcript. -/
theorem fresh_supported
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hc : canAdvance st = true)
    (fresh : EK × DK) (hsample : fresh ∈ support (role.keygen rkem st.par)) :
    let T' := T.setKeypair (st.res.resEpoch + 2 + 1) fresh
    T'.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt T' (installFresh st fresh) peer msgs keys tcur ∧
      PartyInv role.peer ecEk ecCt T' peer (installFresh st fresh) peerMsgs peerKeys peerTcur := by
  have hr := h.res_parity
  have hl := h.res_lower
  have hepos : 1 < st.res.resEpoch + 2 + 1 := by omega
  have hepar : (st.res.resEpoch + 2 + 1) % 2 = reqParity role := by
    parity_omega role
  have hempty := h.keypair_future _ hepar (by omega)
  have hnotack : st.res.resEpoch + 2 + 1 ∉ st.ack.ctRec := by
    intro hm
    obtain ⟨round, hround⟩ := Option.isSome_iff_exists.mp
      (h.ctRec_req_enc _ hm (by omega) hepar)
    have hk := hvalid.enc_keypair_current hround
    simp [hempty] at hk
  have hresp : responder (st.res.resEpoch + 2 + 1) = role.peer :=
    (responder_eq_iff _ _).mpr (by simpa using hepar)
  have hsupport : fresh ∈ support
      ((responder (st.res.resEpoch + 2 + 1)).peer.keygen rkem ik.1) := by
    rw [hresp, Role.peer_peer, ← hpar]
    exact hsample
  exact ⟨hvalid.setKeypair _ fresh hepos hempty hsupport, h.fresh hpeer fresh hc hnotack,
    hpeer.peer_installFresh fresh _ rfl hepos (by simpa using hepar) hempty⟩

/-! ## Encapsulation: the peer -/

/-- Inserting an expected ciphertext preserves a below-threshold receive buffer. -/
theorem BufferConsistent.setEnc
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st : State Par EK DK CT Sym}
    (h : BufferConsistent ecEk ecCt T st) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hempty : (T e).enc = none) :
    BufferConsistent ecEk ecCt (T.setEnc e round) st := by
  unfold BufferConsistent at h ⊢
  split
  · rename_i hc
    simpa only [ite_eq_left hc] using h
  · rename_i hc
    rw [ite_eq_right hc] at h
    split
    · rename_i hc'
      simpa only [ite_eq_left hc', Transcript.setEnc_keypair] using h
    · rename_i hc'
      rw [ite_eq_right hc'] at h
      by_cases he : st.req.reqEpoch = e
      · rw [he, hempty] at h
        simp only [he, Transcript.setEnc, Function.update_self]
        exact ⟨∅, by simpa using h, by simpa using ecCt.ec.nchunk_pos⟩
      · simpa only [T.setEnc_enc_of_ne e st.req.reqEpoch round he] using h

/-- The peer invariant is preserved when the other party records a new encapsulation. -/
theorem PartyInv.peer_encaps
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (round : RKEMScheme.ChainRound EK DK CT K) (e : ℤ) (he : e = peer.res.resEpoch)
    (hepos : 0 < e) (hepar : e % 2 = reqParity role) (hempty : (T e).enc = none) :
    PartyInv role ecEk ecCt (T.setEnc e round) st
      (installEncaps peer round.ciphertext round.updated.2) msgs keys tcur := by
  have hnot : e ∉ st.ack.ctRec := by
    intro hm
    have := h.ctRec_req_enc e hm hepos hepar
    simp [hempty] at this
  have hdifferent : ∀ j, j % 2 = resParity role → j ≠ e := by
    intro j hj hje
    subst j
    exact reqParity_ne_resParity role (hepar.symm.trans hj)
  have hnext : ∀ j, j % 2 = reqParity role → j ≠ e + 1 := by
    intro j hj hje
    subst j
    parity_omega role
  refine { h with
    keypair_pos := ?_
    keypair_future := ?_
    ek_T := ?_
    dk_exact := ?_
    ek_acked := ?_
    keypair_current := ?_
    enc_future := ?_
    enc_current := ?_
    ct_T := ?_
    enc_ekRec := ?_
    ekPeer_T := ?_
    key_res := ?_
    key_req := ?_
    ctRec_req_enc := ?_
    buffer := h.buffer.setEnc e round hempty
    msgs := ?_ }
  · simpa only [Transcript.setEnc_keypair] using h.keypair_pos
  · simpa only [Transcript.setEnc_keypair] using h.keypair_future
  · simpa only [Transcript.setEnc_keypair] using h.ek_T
  · intro j
    by_cases hj : j % 2 = reqParity role
    · rw [h.dk_exact, T.setEnc_dk_of_ne e j round (hnext j hj)]
    · simp [h.dk_exact, hj]
  · simpa only [Transcript.setEnc_keypair] using h.ek_acked
  · simpa only [Transcript.setEnc_keypair] using h.keypair_current
  · intro j hp hj
    rw [T.setEnc_enc_of_ne e j round (hdifferent j hp)]
    exact h.enc_future j hp hj
  · intro r hr
    rw [T.setEnc_enc_of_ne e st.res.resEpoch round (hdifferent _ h.res_parity)] at hr
    exact h.enc_current r hr
  · intro ct hc
    obtain ⟨r, hr, heq⟩ := h.ct_T ct hc
    exact ⟨r, T.setEnc_preserves e round hempty _ r hr, heq⟩
  · intro j hp hj
    rw [T.setEnc_enc_of_ne e j round (hdifferent j hp)] at hj
    exact h.enc_ekRec j hp hj
  · intro j ek hp
    rw [T.setEnc_ekPeer_of_not_mem e round st.ack.ctRec hepos hnot j]
    exact h.ekPeer_T j ek hp
  · intro j hj hp
    rw [EpochTranscript.key, T.setEnc_enc_of_ne e j round (hdifferent j hp)]
    exact h.key_res j hj hp
  · intro j hj hp
    by_cases hje : j = e
    · subst j
      simp only [hnot, ite_false, h.key_req e hj hp]
    · rw [EpochTranscript.receivedKey, T.setEnc_enc_of_ne e j round hje]
      exact h.key_req j hj hp
  · intro j hj hpos hp
    have hje : j ≠ e := by intro heq; subst j; exact hnot hj
    rw [T.setEnc_enc_of_ne e j round hje]
    exact h.ctRec_req_enc j hj hpos hp
  · intro n msg tsnd hm
    exact (h.msgs n msg tsnd hm).transfer le_rfl le_rfl rfl
      (fun _ _ hk => by simpa only [Transcript.setEnc_keypair] using hk)
      (T.setEnc_preserves e round hempty)

/-! ## Encapsulation: the sender -/

/-- Recording a round and installing its ciphertext and updated decapsulation key preserves the
sender invariant. The new key is recorded at its encapsulation epoch. -/
theorem PartyInv.encaps
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (round : RKEMScheme.ChainRound EK DK CT K) (hcan : canEncaps st = true)
    (hepos : 0 < st.res.resEpoch) (hempty : (T st.res.resEpoch).enc = none)
    (hnotack : st.res.resEpoch + 1 ∉ st.ack.ctRec) :
    PartyInv role ecEk ecCt (T.setEnc st.res.resEpoch round)
      (installEncaps st round.ciphertext round.updated.2) peer msgs
      (recordKey keys (some (st.res.resEpoch.toNat, round.senderKey))) tcur := by
  have hguard := (canEncaps_iff st).mp hcan
  have hepar := h.res_parity
  have he1 : st.res.resEpoch + 1 ≠ 1 := by omega
  have hnextpar := (succ_parity role _).mpr hepar
  have hdkT : (T.setEnc st.res.resEpoch round).dk (st.res.resEpoch + 1) =
      some round.updated.2 := by
    simp [Transcript.dk, Transcript.updatedPair, he1, Transcript.setEnc]
  have hnat0 : (0 : ℕ) ≠ st.res.resEpoch.toNat := by omega
  have hnatne : ∀ j : ℤ, 0 < j → j ≠ st.res.resEpoch → j.toNat ≠ st.res.resEpoch.toNat := by
    intro j hj hne
    omega
  refine { h with
    keypair_pos := ?_
    keypair_future := ?_
    ek_T := ?_
    dk_exact := ?_
    ek_acked := ?_
    keypair_current := ?_
    enc_future := ?_
    enc_current := ?_
    ct_T := ?_
    ct_acked := ?_
    enc_ekRec := ?_
    ekPeer_T := ?_
    key_zero := by simpa only [recordKey, Function.update_of_ne hnat0] using h.key_zero
    key_res := ?_
    key_req := ?_
    ctRec_req_enc := ?_
    buffer := h.buffer.setEnc _ round hempty
    msgs := ?_ }
  · intro j hj
    apply h.keypair_pos j
    simpa only [Transcript.setEnc_keypair] using hj
  · intro j hp hj
    simpa only [Transcript.setEnc_keypair] using h.keypair_future j hp hj
  · intro ek hp
    obtain ⟨dk, hk⟩ := h.ek_T ek hp
    exact ⟨dk, by simpa only [installEncaps, Transcript.setEnc_keypair] using hk⟩
  · intro j
    change (EpochTable.set st.req.dk (st.res.resEpoch + 1) (some round.updated.2)).lookup j =
      if j % 2 = reqParity role ∧ j ∉ st.ack.ctRec then _ else none
    rw [EpochTable.lookup_set_list]
    by_cases hje : j = st.res.resEpoch + 1
    · subst j
      simp only [ite_true, hnextpar, hnotack, not_false_eq_true, and_self, hdkT]
    · rw [ite_eq_right hje, h.dk_exact, T.setEnc_dk_of_ne _ j round hje]
  · intro hn
    simpa only [installEncaps, Transcript.setEnc_keypair] using h.ek_acked hn
  · intro hj
    simpa only [installEncaps, Transcript.setEnc_keypair] using h.keypair_current hj
  · intro j hp hj
    have hne : j ≠ st.res.resEpoch := by exact ne_of_gt hj
    rw [T.setEnc_enc_of_ne _ j round hne]
    exact h.enc_future j hp hj
  · intro r hr
    have hr' : round = r := by simpa [installEncaps, Transcript.setEnc] using hr
    subst r
    exact Or.inl rfl
  · intro ct hct
    have hct' : round.ciphertext = ct := Option.some.inj hct
    exact ⟨round, by simp [Transcript.setEnc, installEncaps], hct'⟩
  · intro hm
    exact False.elim (hguard.1.2 hm)
  · intro j hp hj
    by_cases hje : j = st.res.resEpoch
    · simpa only [installEncaps, hje] using hguard.1.1
    · apply h.enc_ekRec j hp
      simpa only [T.setEnc_enc_of_ne _ j round hje] using hj
  · intro j ek hek
    change (T.setEnc st.res.resEpoch round).ekPeer st.ack.ctRec j = some ek
    rw [T.setEnc_ekPeer_of_not_mem _ round _ hepos hguard.1.2 j]
    exact h.ekPeer_T j ek hek
  · intro j hj hp
    by_cases hje : j = st.res.resEpoch
    · subst j
      simp [recordKey, EpochTranscript.key, Transcript.setEnc]
    · rw [recordKey, Function.update_of_ne (hnatne j hj hje), h.key_res j hj hp]
      simp only [EpochTranscript.key, T.setEnc_enc_of_ne _ j round hje]
  · intro j hj hp
    have hje : j ≠ st.res.resEpoch := by
      intro heq
      subst j
      exact reqParity_ne_resParity role (hp.symm.trans hepar)
    rw [recordKey, Function.update_of_ne (hnatne j hj hje)]
    simpa only [installEncaps, EpochTranscript.receivedKey,
      T.setEnc_enc_of_ne _ j round hje] using h.key_req j hj hp
  · intro j hm hj hp
    have hje : j ≠ st.res.resEpoch := by
      intro heq
      subst j
      exact reqParity_ne_resParity role (hp.symm.trans hepar)
    rw [T.setEnc_enc_of_ne _ j round hje]
    exact h.ctRec_req_enc j hm hj hp
  · intro n msg tsnd hm
    exact (h.msgs n msg tsnd hm).transfer (st' := installEncaps st round.ciphertext
      round.updated.2) le_rfl le_rfl rfl
      (fun j kp hk => by simpa only [installEncaps, Transcript.setEnc_keypair] using hk)
      (T.setEnc_preserves _ round hempty)

/-- The encapsulation guard selects a positive epoch whose round has not been recorded. -/
theorem canEncaps_current
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur) (hc : canEncaps st = true) :
    0 < st.res.resEpoch ∧ (T st.res.resEpoch).enc = none := by
  have hg := (canEncaps_iff st).mp hc
  have hp : 0 < st.res.resEpoch := by
    have hl := h.res_lower
    have hi := h.init_acks
    by_contra hn
    have heq : st.res.resEpoch = -1 ∨ st.res.resEpoch = 0 := by omega
    rcases heq with heq | heq
    · exact hg.1.2 (by rw [heq]; exact hi.1)
    · exact hg.1.2 (by rw [heq]; exact hi.2)
  refine ⟨hp, ?_⟩
  cases hr : (T st.res.resEpoch).enc with
  | none => rfl
  | some round =>
    rcases h.enc_current round hr with hct | hack
    · simp [hg.2.1] at hct
    · exact False.elim (hg.1.2 hack)

/-- The encapsulation guard supplies exactly the transcript's updated receiver pair and the
sender's fresh decapsulation key. -/
theorem canEncaps_facts
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur) (hc : canEncaps st = true) :
    0 < st.res.resEpoch ∧ (T st.res.resEpoch).enc = none ∧
      st.res.resEpoch + 1 ∉ st.ack.ctRec ∧ ∃ fresh peerPair,
        (T (st.res.resEpoch + 1)).keypair = some fresh ∧
        T.updatedPair st.res.resEpoch = some peerPair ∧
        st.res.ekPeer st.res.resEpoch = some peerPair.1 ∧
        st.req.dk.lookup (st.res.resEpoch + 1) = some fresh.2 := by
  obtain ⟨hpos, hempty⟩ := canEncaps_current h hc
  have hg := (canEncaps_iff st).mp hc
  have hn1 : st.res.resEpoch + 1 ≠ 1 := by omega
  have hpnext := (succ_parity role _).mpr h.res_parity
  have hnot : st.res.resEpoch + 1 ∉ st.ack.ctRec := by
    intro hm
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (h.ctRec_req_enc _ hm (by omega) hpnext)
    obtain ⟨p, hp, _⟩ := hvalid.enc_inputs _ r hr
    simp [Transcript.updatedPair, hn1, hempty] at hp
  obtain ⟨fresh, hfresh⟩ := Option.isSome_iff_exists.mp (h.keypair_current (by omega))
  obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.mp
    (h.ekRec_res _ hg.2.2.1 hpos h.res_parity)
  have hekT := h.ekPeer_T _ ek hek
  simp only [Transcript.ekPeer, hg.2.2.2, or_true, ite_true] at hekT
  obtain ⟨peerPair, hpeer, hfst⟩ := Option.map_eq_some_iff.mp hekT
  refine ⟨hpos, hempty, hnot, fresh, peerPair, hfresh, hpeer, ?_, ?_⟩
  · simpa only [hfst] using hek
  · rw [h.dk_exact]
    simp [hpnext, hnot, Transcript.dk, hn1, hempty, hfresh]

end oppRkemCKA
