/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Transcript
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendEncaps

/-!
# Routing protocol operations to the bounded sampler

An enabled encapsulation is the first unrecorded canonical round. Fresh generation prepares
either that round or the following round, and its corresponding sampler slot is empty.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- An enabled encapsulation is exactly the next unrecorded canonical round. -/
theorem PartyInv.canEncaps_epoch
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hcan : canEncaps st = true) : st.res.resEpoch = (s.history.length : ℤ) + 1 := by
  obtain ⟨hpos, hempty⟩ := canEncaps_current h hcan
  have hnot : ¬st.res.resEpoch ≤ s.history.length := by
    intro he
    have hh := (s.transcript_enc_some_iff st.res.resEpoch).mpr ⟨hpos, he⟩
    simp [hempty] at hh
  have hpred : st.res.resEpoch - 1 ∈ st.ack.ctRec := by
    have hc := hcan
    simp only [canEncaps, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2.2
  have hprev : st.res.resEpoch - 1 ≤ s.history.length := by
    by_cases hp : 0 < st.res.resEpoch - 1
    · have hpar : (st.res.resEpoch - 1) % 2 = role.reqParity := by
        have hr := h.res_parity
        cases role <;> simp only [Role.resParity, Role.reqParity] at hr ⊢ <;> omega
      exact ((s.transcript_enc_some_iff _).mp (h.ctRec_req_enc _ hpred hp hpar)).2
    · omega
  omega

/-- Fresh generation prepares the next or following canonical round and fills an empty slot. -/
theorem PartyInv.canAdvance_epoch
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true) :
    (st.res.resEpoch + 2 = (s.history.length : ℤ) + 1 ∨
      st.res.resEpoch + 2 = (s.history.length : ℤ) + 2) ∧
      (s.transcript (st.res.resEpoch + 2 + 1)).keypair = none := by
  have hg : st.req.ek = none ∧ st.res.resEpoch ∈ st.ack.ctRec ∧
      st.res.resEpoch + 1 ∈ st.ack.ekRec := by
    simpa [canAdvance] using hcan
  have hr := h.res_parity
  have hl := h.res_lower
  have hlow : st.res.resEpoch ≤ s.history.length := by
    by_cases hp : 0 < st.res.resEpoch
    · have hm := h.ctRec_res_peer _ hg.2.1 hr
      have he := hpeer.ctRec_req_enc _ hm hp (by simpa using hr)
      exact ((s.transcript_enc_some_iff _).mp he).2
    · omega
  have hpar : (st.res.resEpoch + 2) % 2 = role.resParity := by omega
  have hemp := h.enc_future (st.res.resEpoch + 2) hpar (by omega)
  have hhigh : s.history.length < st.res.resEpoch + 2 := by
    by_contra hn
    have he := (s.transcript_enc_some_iff (st.res.resEpoch + 2)).mpr
      ⟨by omega, by omega⟩
    simp [hemp] at he
  refine ⟨by omega, ?_⟩
  apply h.keypair_future _ _ (by omega)
  cases role <;> simp only [Role.resParity, Role.reqParity] at hr ⊢ <;> omega

/-- The next-round branch of fresh generation has an empty current sampler slot. -/
theorem PartyInv.canAdvance_current_empty
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true)
    (he : st.res.resEpoch + 2 = (s.history.length : ℤ) + 1) : s.current = none := by
  have hemp := (h.canAdvance_epoch hpeer hcan).2
  have he' : st.res.resEpoch + 2 + 1 = (s.history.length : ℤ) + 2 := by omega
  simpa [SamplerState.transcript, he',
    show (s.history.length : ℤ) + 2 ≠ 1 by omega] using hemp

/-- The following-round branch of fresh generation has an empty lookahead sampler slot. -/
theorem PartyInv.canAdvance_next_empty
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true)
    (he : st.res.resEpoch + 2 = (s.history.length : ℤ) + 2) : s.next = none := by
  have hemp := (h.canAdvance_epoch hpeer hcan).2
  have he' : st.res.resEpoch + 2 + 1 = (s.history.length : ℤ) + 3 := by omega
  simpa [SamplerState.transcript, he',
    show (s.history.length : ℤ) + 3 ≠ 1 by omega,
    show (s.history.length : ℤ) + 3 ≠ (s.history.length : ℤ) + 2 by omega] using hemp

end oppRkemCKA
