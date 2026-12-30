/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Recv
public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript.Facts

/-!
# Preservation under recorded decapsulation

Receiving a complete recorded ciphertext consumes its secret key, installs the updated
sender public key, and records the receiver's session key.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

private lemma lookup_filter_ne (xs : List (ℤ × DK)) (q e : ℤ) :
    (xs.filter fun p => p.1 != q).lookup e = if e = q then none else xs.lookup e := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨i, dk⟩
    by_cases hi : i = q <;> by_cases he : e = q <;> by_cases hei : e = i <;>
      simp_all only [↓reduceIte, List.lookup_eq_none_iff, List.mem_filter, bne_iff_ne,
        ne_eq, and_imp, Prod.forall, bne_self_eq_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, not_true_eq_false, List.lookup_cons,
        Bool.beq_eq_decide_eq, decide_false, List.filter_cons_of_pos] <;> exact ih

/-- A recorded decapsulation preserves both party invariants. -/
lemma partyInv_decaps_local
    {roleR : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st₁ stS : State Par EK DK CT Sym}
    {msgsR msgsS : ℕ → Option (Message Sym × ℕ)} {ownKey keyS : ℕ → Option K}
    {tcur tcurS : ℕ}
    (h₁ : PartyInv roleR ecEk ecCt T st₁ stS msgsR ownKey tcur)
    (hS₁ : PartyInv roleR.peer ecEk ecCt T stS st₁ msgsS keyS tcurS)
    (q : ℤ) (hq : st₁.req.reqEpoch = q) (hqpos : 0 < q) (hqpar : q % 2 = roleR.reqParity)
    (_hqnot : q ∉ st₁.ack.ctRec) (round : RKEMScheme.ChainRound EK DK CT K)
    (henc : (T q).enc = some round) (hbuf : st₁.req.receivedChunks = ∅) :
    PartyInv roleR ecEk ecCt T
        { st₁ with
          req := { st₁.req with dk := st₁.req.dk.filter (fun p => p.1 != q) }
          res := { st₁.res with
            ekPeer := Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) }
          ack := { st₁.ack with ctRec := insert q st₁.ack.ctRec } }
        stS msgsR (Function.update ownKey q.toNat (some round.receiverKey)) tcur ∧
      PartyInv roleR.peer ecEk ecCt T stS
        { st₁ with
          req := { st₁.req with dk := st₁.req.dk.filter (fun p => p.1 != q) }
          res := { st₁.res with
            ekPeer := Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) }
          ack := { st₁.ack with ctRec := insert q st₁.ack.ctRec } }
        msgsS keyS tcurS := by
  have hqnat : ∀ e : ℤ, 0 < e → e.toNat = q.toNat → e = q := by
    intro e he h
    have h1 := Int.toNat_of_nonneg (le_of_lt he)
    have h2 := Int.toNat_of_nonneg (le_of_lt hqpos)
    omega
  have hrespar := h₁.res_parity
  have hresne : st₁.res.resEpoch ≠ q := by
    intro h
    rw [h] at hrespar
    cases roleR <;> simp only [Role.reqParity, Role.resParity] at hrespar hqpar <;> omega
  have hsub : st₁.ack.ctRec ⊆ insert q st₁.ack.ctRec := Finset.subset_insert _ _
  have hekSome : ∀ e, (st₁.res.ekPeer e).isSome = true →
      (Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e).isSome = true := by
    intro e he
    by_cases heq : e = q + 1
    · subst e; simp
    · rw [Function.update_of_ne heq]; exact he
  refine ⟨?_, ?_⟩
  · refine
      { res_parity := h₁.res_parity
        req_parity := h₁.req_parity
        res_lower := h₁.res_lower
        req_lower := h₁.req_lower
        init_acks := ⟨hsub h₁.init_acks.1, hsub h₁.init_acks.2⟩
        init_ek_acks := h₁.init_ek_acks
        res_le_peer_req := h₁.res_le_peer_req
        peer_req_le_res := h₁.peer_req_le_res
        keypair_pos := h₁.keypair_pos
        keypair_future := h₁.keypair_future
        ek_T := h₁.ek_T
        dk_exact := ?_
        updated_exact := h₁.updated_exact
        ek_acked := h₁.ek_acked
        keypair_current := h₁.keypair_current
        enc_future := h₁.enc_future
        enc_current := fun c' h => (h₁.enc_current c' h).imp_right (fun h' => hsub h')
        ct_T := h₁.ct_T
        ct_acked := ?_
        enc_ekRec := h₁.enc_ekRec
        enc_prevCt := fun e hp he => hsub (h₁.enc_prevCt e hp he)
        ekPeer_T := ?_
        ekPeer_parity := ?_
        ekPeer_le := ?_
        key_zero := ?_
        key_res := ?_
        key_req := ?_
        ctRec_req_enc := ?_
        ctRec_req_le := ?_
        ctRec_res_peer := ?_
        ctRec_res_le := ?_
        ctRec_req_closed := fun t ht hp hlt => hsub (h₁.ctRec_req_closed t ht hp hlt)
        ctRec_res_closed := fun t ht hp hlt => hsub (h₁.ctRec_res_closed t ht hp hlt)
        ekRec_res := fun e he hp hpar => hekSome e (h₁.ekRec_res e he hp hpar)
        ekRec_req := h₁.ekRec_req
        buffer := bufferConsistent_of_empty _ _ _ _ hbuf
        tcur_le := h₁.tcur_le.trans (Acknowledgements.sendingHorizon_mono _ _ hsub)
        msgs := fun j ρ' t' hj => (h₁.msgs j ρ' t' hj).mono rfl le_rfl hsub (fun _ h => h)
        msgs_flag_mono := h₁.msgs_flag_mono
        msgs_stale := h₁.msgs_stale }
    · intro e
      change (st₁.req.dk.filter fun p => p.1 != q).lookup e = _
      rw [lookup_filter_ne, h₁.dk_exact]
      by_cases heq : e = q <;> simp [heq, Finset.mem_insert]
    · intro hin
      simp only [Finset.mem_insert] at hin
      rcases hin with h | h
      · exact absurd h hresne
      · exact h₁.ct_acked h
    · intro e pk he
      change Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e = some pk at he
      change T.public (insert q st₁.ack.ctRec) e = some pk
      by_cases heq : e = q + 1
      · subst e
        rw [Function.update_self] at he
        rw [T.public_insert_current st₁.ack.ctRec hqpos henc, he]
      · rw [Function.update_of_ne heq] at he
        rw [T.public_insert_of_ne st₁.ack.ctRec q e heq]
        exact h₁.ekPeer_T e pk he
    · intro e he
      change (Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e).isSome = true at he
      by_cases heq : e = q + 1
      · subst e
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hqpar ⊢ <;> omega
      · rw [Function.update_of_ne heq] at he
        exact h₁.ekPeer_parity e he
    · intro e he
      change (Function.update st₁.res.ekPeer (q + 1) (some round.updated.1) e).isSome = true at he
      by_cases heq : e = q + 1
      · change e ≤ st₁.req.reqEpoch + 1
        omega
      · rw [Function.update_of_ne heq] at he
        exact h₁.ekPeer_le e he
    · rw [Function.update_of_ne (by omega)]
      exact h₁.key_zero
    · intro e he hp
      have hne : e.toNat ≠ q.toNat := by
        intro h
        have := hqnat e he h
        subst this
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hqpar <;> omega
      rw [Function.update_of_ne hne]
      exact h₁.key_res e he hp
    · intro e he hp
      by_cases heq : e = q
      · subst heq
        rw [Function.update_self, ite_eq_left (Finset.mem_insert_self _ _),
          EpochTranscript.receivedKey, henc]
        rfl
      · have hne : e.toNat ≠ q.toNat := fun h => heq (hqnat e he h)
        rw [Function.update_of_ne hne, h₁.key_req e he hp]
        simp only [Finset.mem_insert, heq, false_or]
    · intro t ht hpos hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · rw [henc]; rfl
      · exact h₁.ctRec_req_enc t ht hpos hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact le_of_eq hq.symm
      · exact h₁.ctRec_req_le t ht hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exfalso
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hqpar <;> omega
      · exact h₁.ctRec_res_peer t ht hp
    · intro t ht hp
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exfalso
        cases roleR <;> simp only [Role.reqParity, Role.resParity] at hp hqpar <;> omega
      · exact h₁.ctRec_res_le t ht hp
  · exact
      { res_parity := hS₁.res_parity
        req_parity := hS₁.req_parity
        res_lower := hS₁.res_lower
        req_lower := hS₁.req_lower
        init_acks := hS₁.init_acks
        init_ek_acks := hS₁.init_ek_acks
        res_le_peer_req := hS₁.res_le_peer_req
        peer_req_le_res := hS₁.peer_req_le_res
        keypair_pos := hS₁.keypair_pos
        keypair_future := hS₁.keypair_future
        ek_T := hS₁.ek_T
        dk_exact := hS₁.dk_exact
        updated_exact := hS₁.updated_exact
        ek_acked := hS₁.ek_acked
        keypair_current := hS₁.keypair_current
        enc_future := hS₁.enc_future
        enc_current := hS₁.enc_current
        ct_T := hS₁.ct_T
        ct_acked := hS₁.ct_acked
        enc_ekRec := hS₁.enc_ekRec
        enc_prevCt := hS₁.enc_prevCt
        ekPeer_T := hS₁.ekPeer_T
        ekPeer_parity := hS₁.ekPeer_parity
        ekPeer_le := hS₁.ekPeer_le
        key_zero := hS₁.key_zero
        key_res := hS₁.key_res
        key_req := hS₁.key_req
        ctRec_req_enc := hS₁.ctRec_req_enc
        ctRec_req_le := hS₁.ctRec_req_le
        ctRec_res_peer := fun t ht hp => hsub (hS₁.ctRec_res_peer t ht hp)
        ctRec_res_le := hS₁.ctRec_res_le
        ctRec_req_closed := hS₁.ctRec_req_closed
        ctRec_res_closed := hS₁.ctRec_res_closed
        ekRec_res := hS₁.ekRec_res
        ekRec_req := fun e he hp hpar => hekSome e (hS₁.ekRec_req e he hp hpar)
        buffer := hS₁.buffer
        tcur_le := hS₁.tcur_le
        msgs := hS₁.msgs
        msgs_flag_mono := hS₁.msgs_flag_mono
        msgs_stale := fun j ρ' t' hj hlt hfl => hsub (hS₁.msgs_stale j ρ' t' hj hlt hfl) }

end oppRkemCKA
