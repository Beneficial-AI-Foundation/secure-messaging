/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.ChallengeSampling
public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Send
public import SecureMessaging.RKEM.Security.Chain

/-!
# Session keys on a completed tape

A completed tape contains both the rounds already consumed and those still to be processed.
Each query preserves their concatenation (`recordedGame_preserves_tape`).

At epoch `e > 0`, `tapeKey` reads the sender key of round `e`. A send that emits a key for `e`
returns this key (`sampledSend_tapeKey`). A receive does so when sender and receiver keys
agree in every round (`recvRecorded_tapeKey`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

/-- Turning a full tape into an initialized sampler retains exactly that tape. -/
@[simp] theorem completedTape_fromTape
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (q : ℕ) :
    CompletedSamplerState.tape (completedFromTape tape q) = tape := by
  simp [CompletedSamplerState.tape, completedFromTape, initialSamplerState]

section

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]
variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Every completed-game query retains the entire sampled primitive tape. -/
theorem completedGame_preserves_tape (b : Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (completedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.tape = tape) := by
  intro query z hz w hw
  rw [completedGameImpl_run, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact (completedSamplerFull_run_tape_preserved
    ((sampledSecurityImpl leak hDet ecEk ecCt b query).run z.1) z.2 v hv).trans hz

/-- Recorded receives and all other security queries preserve the complete tape, without an
honest-tape or correctness assumption. -/
theorem recordedGame_preserves_tape (b : Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.tape = tape) := by
  intro query z hz w hw
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw

/-- Every challenge mode preserves the complete sampled tape. -/
theorem recordedMode_preserves_tape (mode : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => z.2.tape = tape) := by
  intro query z hz w hw
  exact recordedGame_preserves_tape leak hDet ecEk ecCt (challengeBit mode query)
    tape query z hz w hw

/-- Supplying a selected challenge key in advance also preserves the complete tape. -/
theorem fixedTarget_preserves_tape
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (fixedTargetImpl leak hDet ecEk ecCt mode t key)
      (fun z => z.2.tape = tape) := by
  intro query z hz w hw
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    simp only [fixedTargetImpl, QueryImpl.mk_apply, ite_true, StateT.run,
        mem_support_pure_iff] at hw
    subst w
    exact hz
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq] at hw
    exact recordedMode_preserves_tape leak hDet ecEk ecCt _ tape query z hz w hw

/-- An arbitrary adaptive execution on an initialized tape retains that exact tape. -/
theorem recordedMode_run_tape (mode : ℕ → Bool)
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (recordedModeImpl leak hDet ecEk ecCt mode) adv).run
      (recordedTapeState tape))) : w.2.2.tape = tape := by
  exact simulateQ_run_preservesInv _ _
    (recordedMode_preserves_tape leak hDet ecEk ecCt mode tape) adv (recordedTapeState tape)
    (by simp [recordedTapeState]) w hw

/-- The same complete-tape invariant holds when a selected challenge key is supplied in
advance. In particular, adaptive choices based on that key cannot replace candidate rounds. -/
theorem fixedTarget_run_tape
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run
      (recordedTapeState tape))) : w.2.2.tape = tape := by
  exact simulateQ_run_preservesInv _ _
    (fixedTarget_preserves_tape leak hDet ecEk ecCt mode t key tape) adv (recordedTapeState tape)
    (by simp [recordedTapeState]) w hw

end

/-- The consumed prefix cannot be longer than the complete tape it belongs to. -/
theorem history_length_le_of_completedTape
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (h : c.tape = tape) :
    c.1.history.length ≤ tape.rounds.length := by
  have hl := congrArg (fun x => x.rounds.length) h
  simp only [CompletedSamplerState.tape, List.length_append] at hl
  omega

/-! ## Keys returned by sends and receives -/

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
    tapeKey c.tape e = some enc.1.2.1 := by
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
      simp [tapeKey, CompletedSamplerState.tape]
  · simp at hw

/-- Every completed transcript entry is the corresponding entry of the complete tape. -/
theorem transcript_enc_tape (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    {e : ℤ} {r : ChainRound EK DK CT K} (hr : (c.1.forget.transcript e).enc = some r) :
    0 < e.toNat ∧ ∃ full, (c.tape).rounds[e.toNat - 1]? = some full ∧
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
    simpa only [CompletedSamplerState.tape, List.getElem?_append, hi, ite_true] using hf

/-- On an agreeing tape, a recorded decapsulation result has the tape's sender key. -/
theorem transcript_enc_tapeKey (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (ha : ∀ r ∈ (c.tape).rounds, r.senderKey = r.receiverKey)
    {e : ℤ} {r : ChainRound EK DK CT K} (hr : (c.1.forget.transcript e).enc = some r) :
    tapeKey c.tape e.toNat = some r.receiverKey := by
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
    tapeKey c.tape e = some k := by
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
  · simp only [ite_eq_right hc, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw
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
    tapeKey c.tape e = some k := by
  unfold sampledSend at hw
  by_cases ha : canAdvance st = true
  · simp only [ha, ite_true, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨⟨fresh, next⟩, hgen, hout⟩ := hw
    have ht : next.tape = c.tape := completedSamplerFull_run_tape_preserved
      (requestFresh (st.res.resEpoch + 2).toNat) c (fresh, next) hgen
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
    (ha : ∀ r ∈ (c.tape).rounds, r.senderKey = r.receiverKey)
    {e epoch : ℕ} {k : K} {st' : State Par EK DK CT Sym}
    (h : recvRecorded c.1.forget.transcript ecEk ecCt st msg =
      some (some (e, k), epoch, st')) : tapeKey c.tape e = some k := by
  obtain ⟨r, hr, rfl, rfl⟩ := recvRecorded_key _ ecEk ecCt st msg h
  exact transcript_enc_tapeKey c ha hr

end rleakSampler

end oppRkemCKA
