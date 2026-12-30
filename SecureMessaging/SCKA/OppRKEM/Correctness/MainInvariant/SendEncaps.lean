/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendFresh
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendEncapsPeer

/-!
# Opp-RKEM invariant under encapsulation

A supported encapsulation records the virtual receiver output, updates the sender's retained
secret key, and inserts its emitted key into the correctness game's key table.
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp ErasureCodePayload

variable {Par EK DK CT K Sym : Type}

/-- Recording a round and installing its ciphertext and updated secret preserves the sender
invariant. The new key is recorded at its encapsulation epoch. -/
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
  have hguard : (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) ∧
      st.res.ct = none ∧ st.res.resEpoch ∈ st.ack.ekRec ∧
        st.res.resEpoch - 1 ∈ st.ack.ctRec := by
    simpa [canEncaps, and_assoc] using hcan
  have hepar := h.res_parity
  have he1 : st.res.resEpoch + 1 ≠ 1 := by omega
  have hnextpar := (role.succ_parity _).mpr hepar
  have hsecret : (T.setEnc st.res.resEpoch round).secret (st.res.resEpoch + 1) =
      some round.updated.2 := by
    simp [Transcript.secret, Transcript.updatedPair, he1, Transcript.setEnc]
  have hnat0 : (0 : ℕ) ≠ st.res.resEpoch.toNat := by omega
  have hnatne : ∀ j : ℤ, 0 < j → j ≠ st.res.resEpoch → j.toNat ≠ st.res.resEpoch.toNat := by
    intro j hj hne
    omega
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
    ct_acked := ?_
    enc_ekRec := ?_
    enc_prevCt := ?_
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
  · intro pk hp
    obtain ⟨sk, hk⟩ := h.ek_T pk hp
    exact ⟨sk, by simpa only [installEncaps, Transcript.setEnc_keypair] using hk⟩
  · intro j
    change (setSecret st.req.dk (st.res.resEpoch + 1) round.updated.2).lookup j =
      if j % 2 = role.reqParity ∧ j ∉ st.ack.ctRec then _ else none
    rw [setSecret_lookup]
    by_cases hje : j = st.res.resEpoch + 1
    · subst j
      simp only [ite_true, hnextpar, hnotack, not_false_eq_true, and_self, hsecret]
    · rw [ite_eq_right hje, h.dk_exact, T.setEnc_secret_of_ne _ j round hje]
  · intro j hj hp
    change (j ∈ insert (st.res.resEpoch + 1) st.req.updated ↔ _)
    by_cases hje : j = st.res.resEpoch + 1
    · subst j
      simp [Transcript.setEnc]
    · have hprev : j - 1 ≠ st.res.resEpoch := by omega
      simpa only [Finset.mem_insert, hje, false_or,
        T.setEnc_enc_of_ne _ (j - 1) round hprev] using h.updated_exact j hj hp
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
  · intro j hp hj
    by_cases hje : j = st.res.resEpoch
    · simpa only [installEncaps, hje] using hguard.2.2.2
    · apply h.enc_prevCt j hp
      simpa only [T.setEnc_enc_of_ne _ j round hje] using hj
  · intro j pk hpk
    change (T.setEnc st.res.resEpoch round).public st.ack.ctRec j = some pk
    rw [T.setEnc_public_of_not_mem _ round _ hepos hguard.1.2 j]
    exact h.ekPeer_T j pk hpk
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
      exact role.reqParity_ne_resParity (hp.symm.trans hepar)
    rw [recordKey, Function.update_of_ne (hnatne j hj hje)]
    simpa only [installEncaps, EpochTranscript.receivedKey,
      T.setEnc_enc_of_ne _ j round hje] using h.key_req j hj hp
  · intro j hm hj hp
    have hje : j ≠ st.res.resEpoch := by
      intro heq
      subst j
      exact role.reqParity_ne_resParity (hp.symm.trans hepar)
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
  have hg : (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) ∧
      st.res.ct = none ∧ st.res.resEpoch ∈ st.ack.ekRec ∧
        st.res.resEpoch - 1 ∈ st.ack.ctRec := by
    simpa [canEncaps, and_assoc] using hc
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
sender's fresh secret key. -/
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
  have hg : (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) ∧
      st.res.ct = none ∧ st.res.resEpoch ∈ st.ack.ekRec ∧
        st.res.resEpoch - 1 ∈ st.ack.ctRec := by
    simpa [canEncaps, and_assoc] using hc
  have hn1 : st.res.resEpoch + 1 ≠ 1 := by omega
  have hpnext := (role.succ_parity _).mpr h.res_parity
  have hnot : st.res.resEpoch + 1 ∉ st.ack.ctRec := by
    intro hm
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (h.ctRec_req_enc _ hm (by omega) hpnext)
    obtain ⟨p, hp, _⟩ := hvalid.enc_inputs _ r hr
    simp [Transcript.updatedPair, hn1, hempty] at hp
  obtain ⟨fresh, hfresh⟩ := Option.isSome_iff_exists.mp (h.keypair_current (by omega))
  obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.mp
    (h.ekRec_res _ hg.2.2.1 hpos h.res_parity)
  have hpublic := h.ekPeer_T _ ek hek
  simp only [Transcript.public, hg.2.2.2, or_true, ite_true] at hpublic
  obtain ⟨peerPair, hpeer, hpk⟩ := Option.map_eq_some_iff.mp hpublic
  refine ⟨hpos, hempty, hnot, fresh, peerPair, hfresh, hpeer, ?_, ?_⟩
  · simpa only [hpk] using hek
  · rw [h.dk_exact]
    simp [hpnext, hnot, Transcript.secret, hn1, hempty, hfresh]

/-- Every supported encapsulation extends the transcript and preserves both party invariants,
with the emitted key recorded in the sender's game table. -/
theorem encapsStep_preserves
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st st' peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ} {key? : Option (ℕ × K)}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hstep : EncapsStep (role.encaps rkem) st key? st') :
    ∃ T', T'.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt T' st' peer msgs (recordKey keys key?) tcur ∧
      PartyInv role.peer ecEk ecCt T' peer st' peerMsgs peerKeys peerTcur ∧
      (T'.Agrees → T.Agrees) ∧ st'.par = ik.1 ∧
      (∀ e key, key? = some (e, key) → 0 < e ∧ keys e = none) := by
  cases hstep with
  | waiting hc => exact ⟨T, hvalid, h, hpeer, id, hpar, by simp⟩
  | encapsulated hc ek dk ct key dk' hek hdk hsample =>
    obtain ⟨hpos, hempty, hnot, fresh, peerPair, hfresh, hpair, hek', hdk'⟩ :=
      canEncaps_facts hvalid h hc
    have hekeq : ek = peerPair.1 := Option.some.inj (hek.symm.trans hek')
    have hdkeq : dk = fresh.2 := Option.some.inj (hdk.symm.trans hdk')
    let output := role.peer.decaps rkem hDet ik.1 peerPair.2 ct fresh.1
    let round : RKEMScheme.ChainRound EK DK CT K :=
      ⟨fresh, ct, key, output.1, (output.2, dk')⟩
    have hs : (ct, key, dk') ∈ support
        ((if st.res.resEpoch % 2 = 1 then Role.A else Role.B).encaps rkem
          ik.1 peerPair.1 fresh.2) := by
      rw [hpar, hekeq, hdkeq] at hsample
      have hp := h.res_parity
      cases role <;> simp only [Role.resParity] at hp <;> simpa [hp] using hsample
    have hd : (if st.res.resEpoch % 2 = 1 then Role.B else Role.A).decaps rkem hDet
        ik.1 peerPair.2 ct fresh.1 = (round.receiverKey, round.updated.1) := by
      have hp := h.res_parity
      cases role <;> simp only [Role.resParity] at hp <;> simp [hp, round, output, Role.peer]
    refine ⟨T.setEnc st.res.resEpoch round,
      hvalid.setEnc _ round hpos hempty hfresh peerPair hpair hs hd,
      h.encaps round hc hpos hempty hnot,
      hpeer.peer_encaps round _ rfl hpos (by simpa using h.res_parity) hempty,
      ?_, hpar, ?_⟩
    · intro hagree e r hr
      exact hagree e r (T.setEnc_preserves _ round hempty e r hr)
    · intro e k he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      refine ⟨by omega, ?_⟩
      rw [h.key_res _ hpos h.res_parity, EpochTranscript.key, hempty]
      rfl

end oppRkemCKA
