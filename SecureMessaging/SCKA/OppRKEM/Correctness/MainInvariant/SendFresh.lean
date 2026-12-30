/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Send
public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript.Updates

/-!
# Opp-RKEM invariant under fresh-key generation

Fresh-key generation extends one previously empty receiving epoch and retains every recorded
encapsulation. The peer's buffer can remain empty while its expected public key is first sampled.
-/

@[expose] public section

namespace oppRkemCKA

open ErasureCodePayload OracleComp

variable {Par EK DK CT K Sym : Type}

/-- Adding a key pair preserves all encapsulation records. -/
@[simp] theorem Transcript.setKeypair_enc (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) : (T.setKeypair e keys j).enc = (T j).enc := by
  by_cases h : j = e <;> simp [Transcript.setKeypair, h]

/-- Adding a non-bootstrap pair leaves every updated pair unchanged. -/
@[simp] theorem Transcript.setKeypair_updatedPair (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) (he : e ≠ 1) :
    (T.setKeypair e keys).updatedPair j = T.updatedPair j := by
  by_cases hj : j = 1
  · subst j
    simp [Transcript.updatedPair, Transcript.setKeypair, Ne.symm he]
  · simp [Transcript.updatedPair, hj]

/-- Existing key-pair records survive insertion at an empty epoch. -/
theorem Transcript.setKeypair_preserves (T : Transcript EK DK CT K) (e : ℤ)
    (keys : EK × DK) (he : (T e).keypair = none) (j : ℤ) (old : EK × DK)
    (hj : (T j).keypair = some old) : (T.setKeypair e keys j).keypair = some old := by
  have hne : j ≠ e := by intro h; subst j; simp [he] at hj
  simp [Transcript.setKeypair, hne, hj]

/-- A non-bootstrap insertion changes no secret projection at other epochs. -/
theorem Transcript.setKeypair_secret_of_ne (T : Transcript EK DK CT K) (e j : ℤ)
    (keys : EK × DK) (he : e ≠ 1) (hj : j ≠ e) :
    (T.setKeypair e keys).secret j = T.secret j := by
  simp only [Transcript.secret, Transcript.setKeypair_enc,
    Transcript.setKeypair_updatedPair T e j keys he]
  simp [Transcript.setKeypair, hj]

/-- Existing public-key projections survive insertion at an empty non-bootstrap epoch. -/
theorem Transcript.setKeypair_public_preserves (T : Transcript EK DK CT K)
    (e : ℤ) (keys : EK × DK) (he : e ≠ 1) (hempty : (T e).keypair = none)
    (ack : Finset ℤ) (j : ℤ) (pk : EK) (hpk : T.public ack j = some pk) :
    (T.setKeypair e keys).public ack j = some pk := by
  unfold Transcript.public at hpk ⊢
  rw [Transcript.setKeypair_updatedPair T e j keys he]
  split
  · rename_i hc
    simpa only [ite_eq_left hc] using hpk
  · rename_i hc
    rw [ite_eq_right hc] at hpk
    obtain ⟨old, hold, hval⟩ := Option.map_eq_some_iff.mp hpk
    rw [T.setKeypair_preserves e keys hempty j old hold]
    simpa using hval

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

/-- Replacing a secret key changes exactly its lookup entry. -/
@[simp] theorem setSecret_lookup (keys : List (ℤ × DK)) (e j : ℤ) (dk : DK) :
    (setSecret keys e dk).lookup j = if j = e then some dk else keys.lookup j := by
  unfold setSecret
  induction keys with
  | nil =>
    by_cases hj : j = e
    · subst j; simp
    · simp [List.lookup_cons, hj, beq_eq_false_iff_ne.mpr hj]
  | cons pair keys ih =>
    obtain ⟨i, sk⟩ := pair
    by_cases hj : j = e
    · subst j; simp
    · have hjb := beq_eq_false_iff_ne.mpr hj
      by_cases hi : i = e
      · subst i
        simpa [List.lookup_cons, hj, hjb] using ih
      · by_cases hji : j = i
        · subst j; simp [List.lookup_cons, hi, hjb]
        · simpa [List.lookup_cons, hi, hj, hjb, beq_eq_false_iff_ne.mpr hji] using ih

/-- The peer invariant is preserved when the other party samples its next fresh pair. -/
theorem PartyInv.peer_installFresh
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (fresh : EK × DK) (e : ℤ) (he : e = peer.res.resEpoch + 2 + 1)
    (hepos : 1 < e) (hepar : e % 2 = role.resParity) (hempty : (T e).keypair = none) :
    PartyInv role ecEk ecCt (T.setKeypair e fresh) st (installFresh peer fresh)
      msgs keys tcur := by
  have he1 : e ≠ 1 := by omega
  have hdifferent : ∀ j, j % 2 = role.reqParity → j ≠ e := by
    intro j hj hje
    subst j
    exact role.reqParity_ne_resParity (hj.symm.trans hepar)
  have hcurrent : st.res.resEpoch + 1 ≠ e :=
    hdifferent _ ((role.succ_parity _).mpr h.res_parity)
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
    buffer := h.buffer.setKeypair e fresh hempty
    msgs := ?_ }
  · intro j hj
    by_cases hje : j = e
    · omega
    · apply h.keypair_pos j
      simpa [Transcript.setKeypair, hje] using hj
  · intro j hj hbound
    simpa [Transcript.setKeypair, hdifferent j hj] using h.keypair_future j hj hbound
  · intro pk hpk
    obtain ⟨sk, hk⟩ := h.ek_T pk hpk
    exact ⟨sk, T.setKeypair_preserves e fresh hempty _ _ hk⟩
  · intro j
    rw [h.dk_exact]
    split
    · rename_i hc
      rw [T.setKeypair_secret_of_ne e j fresh he1 (hdifferent j hc.1)]
    · rfl
  · intro j hj hp
    simpa only [Transcript.setKeypair_enc] using h.updated_exact j hj hp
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
  · intro j hp hj
    apply h.enc_prevCt j hp
    simpa only [Transcript.setKeypair_enc] using hj
  · intro j pk hpk
    exact T.setKeypair_public_preserves e fresh he1 hempty _ j pk (h.ekPeer_T j pk hpk)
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

/-- Sampling the next fresh pair preserves the sender invariant. The new receiving epoch has
not been acknowledged; this follows from transcript validity in the complete send step. -/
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
  have hguard : st.req.ek = none ∧ st.res.resEpoch ∈ st.ack.ctRec ∧
      st.res.resEpoch + 1 ∈ st.ack.ekRec := by
    simpa [canAdvance] using hcan
  have hres := h.res_parity
  have hlower := h.res_lower
  have hepos : 1 < st.res.resEpoch + 2 + 1 := by omega
  have he1 : st.res.resEpoch + 2 + 1 ≠ 1 := by omega
  have hepar : (st.res.resEpoch + 2 + 1) % 2 = role.reqParity := by
    cases role <;> simp only [Role.reqParity, Role.resParity] at hres ⊢ <;> omega
  have hnewpar : (st.res.resEpoch + 2) % 2 = role.resParity := by omega
  have hempty := h.keypair_future _ hepar (by omega)
  have hencempty := h.enc_future _ hnewpar (by omega)
  have hctnone := h.ct_acked hguard.2.1
  have hpeerack := h.ctRec_res_peer _ hguard.2.1 hres
  have hpeerle := hpeer.ctRec_req_le _ hpeerack (by simpa using hres)
  have hkeynew : (T.setKeypair (st.res.resEpoch + 2 + 1) fresh).secret
      (st.res.resEpoch + 2 + 1) = some fresh.2 := by
    simp [Transcript.secret, he1, show st.res.resEpoch + 2 + 1 - 1 =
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
  · intro pk hpk
    have hpk' : fresh.1 = pk := Option.some.inj hpk
    refine ⟨fresh.2, ?_⟩
    simp only [installFresh, Transcript.setKeypair, Function.update_self, Option.some.injEq]
    exact Prod.ext hpk' rfl
  · intro j
    change (setSecret st.req.dk (st.res.resEpoch + 2 + 1) fresh.2).lookup j = _
    rw [setSecret_lookup]
    change (if j = st.res.resEpoch + 2 + 1 then some fresh.2 else st.req.dk.lookup j) =
      if j % 2 = role.reqParity ∧ j ∉ st.ack.ctRec then _ else none
    by_cases hje : j = st.res.resEpoch + 2 + 1
    · subst j
      simp only [ite_true, hepar, hnotack, not_false_eq_true, and_self, hkeynew]
    · rw [ite_eq_right hje, h.dk_exact,
        T.setKeypair_secret_of_ne _ j fresh he1 hje]
  · intro j hj hp
    change (j ∈ st.req.updated.erase (st.res.resEpoch + 2 + 1) ↔ _)
    simp only [Finset.mem_erase, Transcript.setKeypair_enc]
    by_cases hje : j = st.res.resEpoch + 2 + 1
    · subst j
      simp [he1, show st.res.resEpoch + 2 + 1 - 1 = st.res.resEpoch + 2 by omega,
        hencempty]
    · simpa only [ne_eq, hje, not_false_eq_true, true_and] using h.updated_exact j hj hp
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
  · intro j hp hj
    apply h.enc_prevCt j hp
    simpa only [Transcript.setKeypair_enc] using hj
  · intro j pk hpk
    exact T.setKeypair_public_preserves _ fresh he1 hempty _ j pk (h.ekPeer_T j pk hpk)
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
      cases role <;> simp only [Role.resParity] at hp hres <;> omega
  · exact h.buffer.setKeypair _ fresh hempty
  · intro n msg tsnd hm
    exact (h.msgs n msg tsnd hm).transfer (st' := installFresh st fresh)
      (by change st.res.resEpoch ≤ st.res.resEpoch + 2; omega) le_rfl rfl
      (T.setKeypair_preserves _ fresh hempty) (fun j round hr => by simpa using hr)

/-- Every supported fresh-key preparation extends the transcript while preserving both party
invariants. Encapsulation records are unchanged. -/
theorem freshStep_preserves
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st st' peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hstep : FreshStep (role.keygen rkem) st st') :
    ∃ T', T'.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt T' st' peer msgs keys tcur ∧
      PartyInv role.peer ecEk ecCt T' peer st' peerMsgs peerKeys peerTcur ∧
      (∀ e, (T' e).enc = (T e).enc) ∧ st'.par = ik.1 := by
  cases hstep with
  | waiting hc => exact ⟨T, hvalid, h, hpeer, fun _ => rfl, hpar⟩
  | generated hc fresh hsample =>
    have hr := h.res_parity
    have hl := h.res_lower
    have hepos : 1 < st.res.resEpoch + 2 + 1 := by omega
    have hepar : (st.res.resEpoch + 2 + 1) % 2 = role.reqParity := by
      cases role <;> simp only [Role.reqParity, Role.resParity] at hr ⊢ <;> omega
    have hempty := h.keypair_future _ hepar (by omega)
    have hnotack : st.res.resEpoch + 2 + 1 ∉ st.ack.ctRec := by
      intro hm
      obtain ⟨round, hround⟩ := Option.isSome_iff_exists.mp
        (h.ctRec_req_enc _ hm (by omega) hepar)
      have hk := hvalid.enc_keypair_current hround
      simp [hempty] at hk
    have hsupport : fresh ∈ support
        ((if (st.res.resEpoch + 2 + 1) % 2 = 0 then Role.A else Role.B).keygen rkem ik.1) := by
      rw [hpar] at hsample
      cases role <;> simp only [Role.reqParity] at hepar <;> simpa [hepar] using hsample
    refine ⟨T.setKeypair (st.res.resEpoch + 2 + 1) fresh,
      hvalid.setKeypair _ fresh hepos hempty hsupport,
      h.fresh hpeer fresh hc hnotack,
      hpeer.peer_installFresh fresh _ rfl hepos (by simpa using hepar) hempty,
      fun e => T.setKeypair_enc _ e fresh, ?_⟩
    exact hpar

end oppRkemCKA
