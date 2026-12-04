/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.TapeHistory
public import SecureMessaging.SCKA.OppRKEM.Security.MaskedCoins
public import SecureMessaging.RKEM.Security.Agreement

/-!
# Session keys in completed tapes

The key at positive epoch `e` is the sender key in tape entry `e - 1`. Indexed sends return
this key, and recorded receives return the receiver key in the same entry. Consequently,
when all tape entries agree, both operations record the tape's sender key. These statements
apply to arbitrary completed tapes, including agreement-normalized simulation tapes.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- The sender key at a positive epoch, or `none` outside the tape's epoch interval. -/
def tapeKey (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (e : ℕ) : Option K :=
  if e = 0 then none else (tape.rounds[e - 1]?).map (·.senderKey)

/-- A present tape key has an epoch between one and the number of complete rounds. -/
theorem tapeKey_some_bounds (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    {e : ℕ} {k : K} (h : tapeKey tape e = some k) : 0 < e ∧ e ≤ tape.rounds.length := by
  by_cases he : e = 0
  · simp [tapeKey, he] at h
  · simp only [tapeKey, he, ite_false] at h
    have hi : e - 1 < tape.rounds.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    omega

/-- Every entry of an agreement-normalized tape has equal sender and receiver keys. -/
theorem agree_round_keys (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (r : ChainRoundRleak EK DK CT K RKey REnc) (hr : r ∈ tape.agree.rounds) :
    r.senderKey = r.receiverKey := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  rfl

/-- A successful indexed encapsulation returns the key at its requested tape epoch. -/
theorem requestEncaps_tapeKey (e : ℕ)
    (c c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (enc : (CT × K × DK) × REnc)
    (hw : (some enc, c') ∈ support
      ((simulateQ completedSamplerFullImpl (requestEncaps e)).run c)) :
    tapeKey (completedTape c) e = some enc.1.2.1 := by
  rw [requestEncaps_completed] at hw
  split_ifs at hw with he
  · subst e
    rcases c with ⟨s, rounds, lookahead⟩
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, StateT.run, hz] at hw
    · cases hs : s.current <;> cases rounds <;>
        simp only [completedSamplerImpl, StateT.run, hz, ite_false, hs,
          mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq,
          Option.some_ne_none, false_and] at hw
      obtain ⟨rfl, rfl⟩ := hw
      simp [tapeKey, completedTape]
  · simp at hw

/-- Every completed transcript entry is the corresponding entry of the complete tape. -/
theorem transcript_enc_tape (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    {e : ℤ} {r : ChainRound EK DK CT K} (hr : (c.1.forget.transcript e).enc = some r) :
    0 < e.toNat ∧ ∃ full, (completedTape c).rounds[e.toNat - 1]? = some full ∧
      full.toChainRound = r := by
  change (if 0 < e then (c.1.history.map ChainRoundRleak.toChainRound)[e.toNat - 1]?
    else none) = some r at hr
  split_ifs at hr with he
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hr
    obtain ⟨full, hf, hproj⟩ := hr
    have hi : e.toNat - 1 < c.1.history.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hf
      cases hf
    refine ⟨by omega, full, ?_, hproj⟩
    simpa only [completedTape, List.getElem?_append, hi, ite_true] using hf

/-- On an agreeing tape, a recorded decapsulation result has the tape's sender key. -/
theorem transcript_enc_tapeKey (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (ha : ∀ r ∈ (completedTape c).rounds, r.senderKey = r.receiverKey)
    {e : ℤ} {r : ChainRound EK DK CT K} (hr : (c.1.forget.transcript e).enc = some r) :
    tapeKey (completedTape c) e.toNat = some r.receiverKey := by
  obtain ⟨he, full, hf, hproj⟩ := transcript_enc_tape c hr
  have hm := List.mem_of_getElem? hf
  simp only [tapeKey, Nat.ne_of_gt he, ite_false, hf, Option.map_some]
  rw [ha full hm]
  exact congrArg (fun x : ChainRound EK DK CT K => some x.receiverKey) hproj

/-- A successful emission returns the supplied optional session key. -/
theorem emitWithCoins_some_key (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (keyCoins : Option RKey) (encCoins : Option REnc)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (h : emitWithCoins ecEk ecCt key st keyCoins encCoins = some out) : out.1 = key := by
  unfold emitWithCoins at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨key', msg, epoch, st'⟩, hem, rfl⟩ := h
  exact (emitSend_fields ecEk ecCt st st' key key' msg epoch hem).1

/-- The final send stages emit only the key at the indexed encapsulation epoch. -/
theorem sampledFinish_tapeKey (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (keyCoins : Option RKey)
    (c c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (hw : (some out, c') ∈ support
      ((simulateQ completedSamplerFullImpl (sampledFinish ecEk ecCt st keyCoins)).run c))
    {e : ℕ} {k : K} (hk : out.1 = some (e, k)) :
    tapeKey (completedTape c) e = some k := by
  unfold sampledFinish at hw
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true] at hw
    cases hek : st.res.ekPeer st.res.resEpoch <;>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) <;>
      simp only [hek, hdk, simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
        Prod.mk.injEq, Option.some_ne_none, false_and] at hw
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨⟨enc, next⟩, henc, hout⟩ := hw
    cases enc with
    | none => simp [simulateQ_pure] at hout
    | some enc =>
      simp only [Option.bind_some, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at hout
      have he := emitWithCoins_some_key ecEk ecCt _ _ keyCoins (some enc.2) out hout.1.symm
      rw [hk, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact requestEncaps_tapeKey _ c next enc henc
  · simp only [hc] at hw
    have he := emitWithCoins_some_key ecEk ecCt none st keyCoins none out
      (congrArg Prod.fst hw).symm
    rw [hk] at he
    cases he

/-- An arbitrary indexed send records only the sender key at its tape epoch. -/
theorem sampledSend_tapeKey (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (c c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (hw : (some out, c') ∈ support
      ((simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run c))
    {e : ℕ} {k : K} (hk : out.1 = some (e, k)) :
    tapeKey (completedTape c) e = some k := by
  unfold sampledSend at hw
  by_cases ha : canAdvance st = true
  · simp only [ha, ite_true, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨⟨fresh, next⟩, hgen, hout⟩ := hw
    have ht := simulateQ_run_preservesInv completedSamplerFullImpl _
      (completedSamplerFull_preserves_tape (completedTape c))
      (requestFresh (st.res.resEpoch + 2).toNat) c rfl (fresh, next) hgen
    cases fresh with
    | none => simp [simulateQ_pure] at hout
    | some fresh =>
      rw [← ht]
      exact sampledFinish_tapeKey ecEk ecCt _ _ next c' out hout hk
  · simp only [ha] at hw
    exact sampledFinish_tapeKey ecEk ecCt st none c c' out hw hk

variable [DecidableEq Sym]

/-- A successful recorded receive returns the receiver key at its transcript epoch. -/
theorem recvRecorded_key (T : Transcript EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (msg : Message Sym)
    {e epoch : ℕ} {k : K} {st' : State Par EK DK CT Sym}
    (h : recvRecorded T ecEk ecCt st msg = some (some (e, k), epoch, st')) :
    ∃ r, (T (recvReq st msg)).enc = some r ∧ e = (recvReq st msg).toNat ∧
      k = r.receiverKey := by
  unfold recvRecorded recvFrom at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · split at h <;> simp at h
    · split at h
      · split at h
        · simp at h
        · cases hd : st.req.dk.lookup (recvReq st msg) <;>
            cases hp : st.res.ekPeer (recvReq st msg + 1) <;>
            cases hr : (T (recvReq st msg)).enc <;>
            simp only [hd, hp, hr, Option.bind_eq_bind, Option.bind_none,
              Option.bind_some, Option.map_none, Option.map_some, Option.some.injEq,
              Prod.mk.injEq, reduceCtorEq] at h
          exact ⟨_, rfl, h.1.1.symm, h.1.2.symm⟩
      · simp at h

/-- A recorded receive on an agreeing completed tape returns its sender key at that epoch. -/
theorem recvRecorded_tapeKey (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (msg : Message Sym)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (ha : ∀ r ∈ (completedTape c).rounds, r.senderKey = r.receiverKey)
    {e epoch : ℕ} {k : K} {st' : State Par EK DK CT Sym}
    (h : recvRecorded c.1.forget.transcript ecEk ecCt st msg =
      some (some (e, k), epoch, st')) : tapeKey (completedTape c) e = some k := by
  obtain ⟨r, hr, rfl, rfl⟩ := recvRecorded_key _ ecEk ecCt st msg h
  exact transcript_enc_tapeKey c ha hr

end oppRkemCKA.rleakSampler
