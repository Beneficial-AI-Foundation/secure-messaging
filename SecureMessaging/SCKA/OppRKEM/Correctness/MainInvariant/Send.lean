/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant

/-!
# Opp-RKEM invariant under message emission

## Definitions

* The deterministic final step of a send, `emitSend`, builds a message from the sender's
  local state. It carries acknowledgements and optionally a chunk of an encapsulation key
  or ciphertext.
* The *sending epoch* of a message is the value `ack.sendingHorizon` computed from the
  sender's acknowledgement table `ack` at emission.

## Results

* If the sender satisfies `PartyInv`, `emitSend` succeeds (`PartyInv.emitSend_ne_none`).
* If both parties satisfy `PartyInv` for the same transcript, recording the emitted message
  preserves both invariants and sets the sender's game epoch to the message's sending epoch
  (`partyInv_emit`, `PartyInv.peer_emit`).
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-- An existing message remains honest when the sender advances and existing transcript
samples are retained. -/
theorem MessageInv.transfer {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T T' : Transcript EK DK CT K} {st st' : State Par EK DK CT Sym}
    {msg : Message Sym} {epoch : ℕ}
    (h : MessageInv role ecEk ecCt T st msg epoch)
    (hres : st.res.resEpoch ≤ st'.res.resEpoch)
    (hreq : st.req.reqEpoch ≤ st'.req.reqEpoch) (hack : st'.ack = st.ack)
    (hkp : ∀ e keys, (T e).keypair = some keys → (T' e).keypair = some keys)
    (henc : ∀ e round, (T e).enc = some round → (T' e).enc = some round) :
    MessageInv role ecEk ecCt T' st' msg epoch where
  epoch := h.epoch
  res_parity := h.res_parity
  req_parity := h.req_parity
  res_le := h.res_le.trans hres
  req_le := h.req_le.trans hreq
  req_lower := h.req_lower
  ek_chunk := by
    intro hbit
    obtain ⟨ek, dk, i, hkeys, hch⟩ := h.ek_chunk hbit
    exact ⟨ek, dk, i, hkp _ _ hkeys, hch⟩
  ct_chunk := by
    intro hbit ch hch
    obtain ⟨round, i, hr, hc⟩ := h.ct_chunk hbit ch hch
    exact ⟨round, i, henc _ _ hr, hc⟩
  ct_flag := by rw [hack]; exact h.ct_flag
  ek_flag := by rw [hack]; exact h.ek_flag
  bit1_acked := by rw [hack]; exact h.bit1_acked
  bit1_pos := h.bit1_pos
  sendingEpoch_mem := by rw [hack]; exact h.sendingEpoch_mem
  sendingEpoch_req := h.sendingEpoch_req

/-- Message metadata and receipt flags satisfy the message invariant when the chosen payload
is an honest transcript chunk. -/
theorem finishMessage_inv {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (ch : Option (ℕ × Sym)) (bit : Option Bit)
    (hek : bit = some 0 → ∃ ek dk i,
      (T (st.res.resEpoch + 1)).keypair = some (ek, dk) ∧ ch = some (ecEk.encode ek i))
    (hct : bit = some 1 → ∀ c, ch = some c → ∃ round i,
      (T st.res.resEpoch).enc = some round ∧ c = ecCt.encode round.ciphertext i)
    (hacked : bit = some 1 → st.res.resEpoch + 1 ∈ st.ack.ekRec)
    (hpos : bit = some 1 → 0 < st.res.resEpoch) :
    MessageInv role ecEk ecCt T st (finishMessage st ch bit) st.ack.sendingHorizon where
  epoch := rfl
  res_parity := h.res_parity
  req_parity := h.req_parity
  res_le := le_rfl
  req_le := le_rfl
  req_lower := h.req_lower
  ek_chunk := hek
  ct_chunk := hct
  ct_flag := by simp [finishMessage]
  ek_flag := by simp [finishMessage]
  bit1_acked := hacked
  bit1_pos := hpos
  sendingEpoch_mem := h.sendingHorizon_prefix
  sendingEpoch_req := by
    intro e he hle hp
    have hmem := h.sendingHorizon_prefix e he hle
    refine ⟨h.ctRec_req_le e hmem hp, ?_⟩
    intro heq
    subst e
    simpa [finishMessage] using hmem

/-- A newly emitted message satisfies the message invariant at the resulting local state. -/
theorem messageInv_of_emitSend {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer st' : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (key? key?' : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (hout : emitSend ecEk ecCt key? st = some (key?', msg, epoch, st')) :
    MessageInv role ecEk ecCt T st' msg epoch := by
  have hmetadata := emitSend_fields ecEk ecCt st st' key? key?' msg epoch hout
  obtain ⟨_, hs, _⟩ := hmetadata
  have transfer : ∀ ch bit, MessageInv role ecEk ecCt T st (finishMessage st ch bit)
      st.ack.sendingHorizon → MessageInv role ecEk ecCt T st' (finishMessage st ch bit)
        st.ack.sendingHorizon := by
    intro ch bit hmsg
    exact hmsg.transfer (by rw [hs]) (by rw [hs]) (by rw [hs])
      (fun _ _ hk => hk) (fun _ _ he => he)
  by_cases hek : st.res.resEpoch + 1 ∈ st.ack.ekRec
  · by_cases hct : st.res.resEpoch ∈ st.ack.ctRec
    · have ho := hout
      simp only [emitSend, hek, not_true_eq_false, ite_false, hct, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl, rfl, rfl⟩
      exact finishMessage_inv h none none (by simp) (by simp) (by simp) (by simp)
    · have ho := hout
      simp only [emitSend, hek, not_true_eq_false, ite_false, hct, not_false_eq_true,
        ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl, rfl, rfl⟩
      apply transfer
      refine finishMessage_inv h _ (some 1) (by simp) ?_ (by simp [hek]) ?_
      · intro _ c hc
        obtain ⟨ct, hct', rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨round, hr, hround⟩ := h.ct_T ct hct'
        exact ⟨round, st.res.ich + 1, hr, by rw [hround]⟩
      · intro _
        have hlow := h.res_lower
        have hi := h.init_acks
        by_contra hn
        have heq : st.res.resEpoch = -1 ∨ st.res.resEpoch = 0 := by omega
        rcases heq with heq | heq
        · exact hct (by rw [heq]; exact hi.1)
        · exact hct (by rw [heq]; exact hi.2)
  · cases he : st.req.ek with
    | none => simp only [emitSend, hek, not_false_eq_true, ite_true, he, Option.pure_def,
        Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hout
    | some ek =>
      have ho := hout
      simp only [emitSend, hek, not_false_eq_true, ite_true, he, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl, rfl, rfl⟩
      apply transfer
      apply finishMessage_inv h _ (some 0) ?_ (by simp) (by simp) (by simp)
      intro _
      obtain ⟨dk, hk⟩ := h.ek_T ek he
      exact ⟨ek, dk, st.res.ich + 1, hk, rfl⟩

/-- Changing the outgoing chunk counter preserves the party invariant. -/
theorem PartyInv.withIch {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur) (i : ℕ) :
    PartyInv role ecEk ecCt T { st with res := { st.res with ich := i } }
      peer msgs keys tcur :=
  { h with
    msgs := fun n msg tsnd hm =>
      (h.msgs n msg tsnd hm).transfer le_rfl le_rfl rfl
        (fun _ _ hk => hk) (fun _ _ he => he) }

/-- Recording an emitted message preserves `PartyInv` at the reported sending epoch. -/
theorem partyInv_emit {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer st' : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (key? key?' : Option (ℕ × K)) (msg : Message Sym) (epoch n : ℕ)
    (hout : emitSend ecEk ecCt key? st = some (key?', msg, epoch, st')) :
    PartyInv role ecEk ecCt T st' peer (Function.update msgs n (some (msg, epoch)))
      keys epoch := by
  obtain ⟨_, hs, hmres, hmreq, hreport, ht⟩ :=
    emitSend_fields ecEk ecCt st st' key? key?' msg epoch hout
  have hbase : PartyInv role ecEk ecCt T st' peer msgs keys tcur := by
    rw [hs]
    exact h.withIch _
  have hm := messageInv_of_emitSend h key? key?' msg epoch hout
  refine { hbase with
    tcur_le := by rw [ht, hs]
    msgs := ?_
    msgs_flag_mono := ?_
    msgs_stale := ?_ }
  · intro j rho tsnd hj
    by_cases hjn : j = n
    · subst j
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact hm
    · rw [Function.update_of_ne hjn] at hj
      exact hbase.msgs j rho tsnd hj
  · intro j j' rho rho' tsnd tsnd' hj hj' hlt hflag
    by_cases hjn : j = n
    · subst j
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      by_cases hjn' : j' = n
      · subst j'
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj'
        obtain ⟨rfl, rfl⟩ := hj'
        exact False.elim (lt_irrefl _ hlt)
      · rw [Function.update_of_ne hjn'] at hj'
        have hb := (h.msgs j' rho' tsnd' hj').res_le
        rw [hmres] at hlt
        omega
    · rw [Function.update_of_ne hjn] at hj
      by_cases hjn' : j' = n
      · subst j'
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj'
        obtain ⟨rfl, rfl⟩ := hj'
        have hold := h.msgs j rho tsnd hj
        refine ⟨by rw [hmreq]; exact hold.req_le, ?_⟩
        intro heq
        have hmem := hold.ct_flag hflag
        rw [heq, hmreq] at hmem
        rw [hreport]
        exact decide_eq_true hmem
      · rw [Function.update_of_ne hjn'] at hj'
        exact h.msgs_flag_mono j j' rho rho' tsnd tsnd' hj hj' hlt hflag
  · intro j rho tsnd hj hstale hflag
    by_cases hjn : j = n
    · subst j
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      rw [hmres] at hstale
      exact False.elim ((not_lt_of_ge h.peer_req_le_res) hstale)
    · rw [Function.update_of_ne hjn] at hj
      exact h.msgs_stale j rho tsnd hj hstale hflag

/-! ## The peer invariant -/

/-- Emission changes only a chunk counter in the state referenced by the peer invariant. -/
theorem PartyInv.peer_emit
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer peer' : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (key? key?' : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (hout : emitSend ecEk ecCt key? peer = some (key?', msg, epoch, peer')) :
    PartyInv role ecEk ecCt T st peer' msgs keys tcur := by
  obtain ⟨_, hs, _⟩ := emitSend_fields ecEk ecCt peer peer' key? key?' msg epoch hout
  rw [hs]
  exact { h with }

/-! ## Totality -/

/-- A party keeps its fresh encapsulation key until its peer acknowledges it. -/
theorem PartyInv.ek_isSome_of_not_acked
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hnot : st.res.resEpoch + 1 ∉ st.ack.ekRec) : st.req.ek.isSome = true := by
  cases hek : st.req.ek with
  | some ek => rfl
  | none =>
    obtain hnone | hack := h.ek_acked hek
    · have hlower := h.res_lower
      by_cases hpos : 0 < st.res.resEpoch + 1
      · have hc := h.keypair_current hpos
        simp [hnone] at hc
      · have he : st.res.resEpoch + 1 = 0 := by omega
        exact False.elim (hnot (he ▸ h.init_ek_acks.1))
    · exact False.elim (hnot hack)

private theorem emitSend_ne_none_of_ek
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (key? : Option (ℕ × K)) (st : State Par EK DK CT Sym)
    (hek : st.res.resEpoch + 1 ∉ st.ack.ekRec → st.req.ek.isSome = true) :
    emitSend ecEk ecCt key? st ≠ none := by
  by_cases ha : st.res.resEpoch + 1 ∈ st.ack.ekRec
  · by_cases hc : st.res.resEpoch ∈ st.ack.ctRec <;> simp [emitSend, ha, hc]
  · obtain ⟨ek, hkey⟩ := Option.isSome_iff_exists.mp (hek ha)
    simp [emitSend, ha, hkey]

/-- Emitting a message cannot fail from an invariant state. -/
theorem PartyInv.emitSend_ne_none
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur) (key? : Option (ℕ × K)) :
    emitSend ecEk ecCt key? st ≠ none :=
  emitSend_ne_none_of_ek ecEk ecCt key? st h.ek_isSome_of_not_acked

end oppRkemCKA
