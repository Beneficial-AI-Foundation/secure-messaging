/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendEncaps
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameState

/-!
# Totality of honest Opp-RKEM sends

A send needs the fresh encapsulation key while transmitting its chunks. At encapsulation,
it needs the peer's updated encapsulation key and its own fresh decapsulation key.
The party invariant supplies these keys in each case.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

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

/-- Every possible send from the protocol invariant succeeds. -/
theorem send_ne_none
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) : none ∉ support (send role rkem ecEk ecCt st) := by
  intro hout
  obtain ⟨fresh, hgen, hfinish⟩ := send_support_fresh role rkem ecEk ecCt st none hout
  obtain ⟨_, hv', hf, _⟩ := freshStep_preserves hvalid h hpeer hpar hgen
  cases hc : canEncaps fresh with
  | false =>
    simp only [ordinaryFinish, hc, Bool.false_eq_true, ite_false, mem_support_pure_iff] at hfinish
    exact hf.emitSend_ne_none none hfinish.symm
  | true =>
    obtain ⟨_, _, _, _, _, _, _, hek, hdk⟩ := canEncaps_facts hv' hf hc
    simp only [ordinaryFinish, hc, ite_true, hek, hdk] at hfinish
    obtain ⟨⟨ct, key, dk'⟩, _, hout⟩ := (mem_support_bind_iff _ _ _).mp hfinish
    rw [mem_support_pure_iff] at hout
    exact emitSend_ne_none_of_ek ecEk ecCt (some (fresh.res.resEpoch.toNat, key))
      (installEncaps fresh ct dk') hf.ek_isSome_of_not_acked hout.symm

/-- A's send succeeds from every game state satisfying the control invariant. -/
theorem sendA_ne_none
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym)} (h : GameInv rkem hDet ik ecEk ecCt s) :
    none ∉ support (sendA rkem ecEk ecCt s.stA) := by
  obtain ⟨T, h⟩ := h
  exact send_ne_none h.valid h.partyA h.partyB h.parA

/-- B's send succeeds from every game state satisfying the control invariant. -/
theorem sendB_ne_none
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym)} (h : GameInv rkem hDet ik ecEk ecCt s) :
    none ∉ support (sendB rkem ecEk ecCt s.stB) := by
  obtain ⟨T, h⟩ := h
  exact send_ne_none h.valid h.partyB h.partyA h.parB

end oppRkemCKA
