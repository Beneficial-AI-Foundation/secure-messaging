/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Send

/-!
# Peer invariant under encapsulation

Recording an encapsulation preserves the peer's invariant before ciphertext reception.
The peer continues to use the fresh public key until it acknowledges the ciphertext.
-/

@[expose] public section

open ErasureCodePayload

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Adding an encapsulation preserves all fresh-key records. -/
@[simp] theorem Transcript.setEnc_keypair (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) :
    (T.setEnc e round j).keypair = (T j).keypair := by
  by_cases hj : j = e <;> simp [Transcript.setEnc, hj]

/-- An encapsulation insertion changes no other encapsulation record. -/
theorem Transcript.setEnc_enc_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e) :
    (T.setEnc e round j).enc = (T j).enc := by
  simp [Transcript.setEnc, hj]

/-- Insertion at an empty epoch preserves every existing encapsulation record. -/
theorem Transcript.setEnc_preserves (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hempty : (T e).enc = none)
    (j : ℤ) (old : RKEMScheme.ChainRound EK DK CT K) (hj : (T j).enc = some old) :
    (T.setEnc e round j).enc = some old := by
  have hne : j ≠ e := by intro he; subst j; rw [hempty] at hj; cases hj
  rw [T.setEnc_enc_of_ne e j round hne]
  exact hj

/-- Recording a round changes the updated pair only at the following epoch. -/
theorem Transcript.setEnc_updatedPair_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e + 1) :
    (T.setEnc e round).updatedPair j = T.updatedPair j := by
  have hpred : j - 1 ≠ e := by omega
  by_cases hj1 : j = 1
  · simp [Transcript.updatedPair, hj1]
  · simp [Transcript.updatedPair, hj1, T.setEnc_enc_of_ne e (j - 1) round hpred]

/-- Recording a round changes the secret-key projection only at the following epoch. -/
theorem Transcript.setEnc_secret_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hj : j ≠ e + 1) :
    (T.setEnc e round).secret j = T.secret j := by
  have hpred : j - 1 ≠ e := by omega
  simp only [Transcript.secret, T.setEnc_enc_of_ne e (j - 1) round hpred,
    T.setEnc_updatedPair_of_ne e j round hj, T.setEnc_keypair]

/-- An unacknowledged positive encapsulation does not change public-key projections. -/
theorem Transcript.setEnc_public_of_not_mem (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (ack : Finset ℤ)
    (hepos : 0 < e) (hnot : e ∉ ack) (j : ℤ) :
    (T.setEnc e round).public ack j = T.public ack j := by
  by_cases hj : j = e + 1
  · have hj1 : e + 1 ≠ 1 := by omega
    simp [Transcript.public, hj, hj1, hnot]
  · simp only [Transcript.public, T.setEnc_updatedPair_of_ne e j round hj, T.setEnc_keypair]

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
    (hepos : 0 < e) (hepar : e % 2 = role.reqParity) (hempty : (T e).enc = none) :
    PartyInv role ecEk ecCt (T.setEnc e round) st
      (installEncaps peer round.ciphertext round.updated.2) msgs keys tcur := by
  have hnot : e ∉ st.ack.ctRec := by
    intro hm
    have := h.ctRec_req_enc e hm hepos hepar
    simp [hempty] at this
  have hdifferent : ∀ j, j % 2 = role.resParity → j ≠ e := by
    intro j hj hje
    subst j
    exact role.reqParity_ne_resParity (hepar.symm.trans hj)
  have hnext : ∀ j, j % 2 = role.reqParity → j ≠ e + 1 := by
    intro j hj hje
    subst j
    cases role <;> simp only [Role.reqParity] at hepar hj <;> omega
  refine { h with
    keypair_pos := ?_
    keypair_future := ?_
    ek_T := ?_
    dk_exact := ?_
    updated_exact := ?_
    ek_acked := ?_
    keypair_current := ?_
    enc_future := ?_
    enc_current := ?_
    ct_T := ?_
    enc_ekRec := ?_
    enc_prevCt := ?_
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
    by_cases hj : j % 2 = role.reqParity
    · rw [h.dk_exact, T.setEnc_secret_of_ne e j round (hnext j hj)]
    · simp [h.dk_exact, hj]
  · intro j hj hp
    have hne : j - 1 ≠ e := by have := hnext j hp; omega
    rw [T.setEnc_enc_of_ne e (j - 1) round hne]
    exact h.updated_exact j hj hp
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
  · intro j hp hj
    rw [T.setEnc_enc_of_ne e j round (hdifferent j hp)] at hj
    exact h.enc_prevCt j hp hj
  · intro j pk hp
    rw [T.setEnc_public_of_not_mem e round st.ack.ctRec hepos hnot j]
    exact h.ekPeer_T j pk hp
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

end oppRkemCKA
