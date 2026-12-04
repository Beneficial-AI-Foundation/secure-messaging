/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedRequests
public import SecureMessaging.SCKA.OppRKEM.Security.SamplerSend

/-!
# Sends on masked primitive tapes

Masking preserves message emission and local control. Primitive replies replace exactly the
secrets installed by fresh generation and encapsulation, while masked coins retain their
presence flags. The exposure check can therefore be performed before revealing those coins.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Mask the primitive coins returned by a send at encapsulation epoch `e`. -/
def maskCoins (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (coins : SendRand RKey REnc) : SendRand RKey REnc :=
  { keygenRand := coins.keygenRand.map fun r => if masksFresh t e then fill.keygen else r
    encapsRand := coins.encapsRand.map fun r => if masksFresh t e then fill.encaps else r }

/-- Mask a send result's successor secrets and returned primitive coins. -/
def maskSendOutput (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ) :
    SendOutput Par EK DK CT K Sym RKey REnc → SendOutput Par EK DK CT K Sym RKey REnc :=
  Option.map fun (key, msg, epoch, st, coins) =>
    (key, msg, epoch, st.maskSecrets t fill.secret, maskCoins t fill e coins)

/-- The indexed fresh-pair mask matches the receiving epoch installed in the local state. -/
theorem installFresh_maskIndexed (st : State Par EK DK CT Sym) (t : ℕ)
    (fill : MaskFillers DK RKey REnc) (fresh : (EK × DK) × RKey)
    (hpos : 0 < (st.res.resEpoch + 2).toNat) :
    installFresh (st.maskSecrets t fill.secret)
      (maskFresh t fill (st.res.resEpoch + 2).toNat fresh).1 =
        (installFresh st fresh.1).maskSecrets t fill.secret := by
  rw [installFresh_maskSecrets]
  have he : masksFresh t (st.res.resEpoch + 2).toNat ↔
      st.res.resEpoch + 3 = (t : ℤ) ∨ st.res.resEpoch + 3 = (t : ℤ) + 1 := by
    unfold masksFresh
    omega
  by_cases hm : masksFresh t (st.res.resEpoch + 2).toNat
  · simp only [maskFresh, hm, ite_true, he.mp hm]
  · simp only [maskFresh, hm, ite_false, he.not.mp hm]

/-- The indexed encapsulation mask matches the updated key installed at the next epoch. -/
theorem installEncaps_maskIndexed (st : State Par EK DK CT Sym) (t : ℕ)
    (fill : MaskFillers DK RKey REnc) (enc : (CT × K × DK) × REnc)
    (hpos : 0 < st.res.resEpoch.toNat) :
    installEncaps (st.maskSecrets t fill.secret)
      (maskEncaps t fill st.res.resEpoch.toNat enc).1.1
      (maskEncaps t fill st.res.resEpoch.toNat enc).1.2.2 =
        (installEncaps st enc.1.1 enc.1.2.2).maskSecrets t fill.secret := by
  rw [installEncaps_maskSecrets]
  have he : t = st.res.resEpoch.toNat + 1 ↔ st.res.resEpoch + 1 = (t : ℤ) := by omega
  simp only [maskEncaps, he]

/-- Message emission preserves the flags used to decide which successor secrets are hidden. -/
theorem emitSend_updated (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (out : Option (ℕ × K) × Message Sym × ℕ ×
      State Par EK DK CT Sym) (h : emitSend ecEk ecCt key st = some out) :
    out.2.2.2.req.updated = st.req.updated := by
  unfold emitSend at h
  split at h
  · cases he : st.req.ek <;> simp only [he, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some] at h
    · cases h
    · cases h; rfl
  · split at h <;> cases h <;> rfl

/-- Emitting a message commutes with the local epoch-dependent secret mask. -/
theorem emitSend_maskSecrets (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (t : ℕ) (filler : DK) :
    emitSend ecEk ecCt key (st.maskSecrets t filler) =
      (emitSend ecEk ecCt key st).map fun (key', msg, epoch, st') =>
        (key', msg, epoch, st'.maskSecrets t filler) := by
  rw [State.maskSecrets, emitSend_mapSecrets]
  cases hr : emitSend ecEk ecCt key st with
  | none => rfl
  | some out =>
    have hu := emitSend_updated ecEk ecCt key st out hr
    simp only [Option.map_some, State.maskSecrets, hu]

/-- Emission on a masked state returns the same message and epoch, with masked coins and
successor secrets. -/
theorem emitWithCoins_mask (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (keyCoins : Option RKey) (encCoins : Option REnc) :
    emitWithCoins ecEk ecCt key (st.maskSecrets t fill.secret)
      (keyCoins.map fun r => if masksFresh t e then fill.keygen else r)
      (encCoins.map fun r => if masksFresh t e then fill.encaps else r) =
      maskSendOutput t fill e (emitWithCoins ecEk ecCt key st keyCoins encCoins) := by
  simp only [emitWithCoins, emitSend_maskSecrets, maskSendOutput, Option.map_map, maskCoins]
  rfl

/-- Installing an indexed encapsulation and emitting its message commutes with the target
mask, including the returned encapsulation coins. -/
theorem emitEncapsulation_mask (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (fill : MaskFillers DK RKey REnc) (keyCoins : Option RKey)
    (enc : (CT × K × DK) × REnc) (hpos : 0 < st.res.resEpoch.toNat) :
    emitEncapsulation ecEk ecCt (st.maskSecrets t fill.secret)
      (keyCoins.map fun r => if masksFresh t st.res.resEpoch.toNat then fill.keygen else r)
      (maskEncaps t fill st.res.resEpoch.toNat enc) =
      maskSendOutput t fill st.res.resEpoch.toNat
        (emitEncapsulation ecEk ecCt st keyCoins enc) := by
  unfold emitEncapsulation
  rw [installEncaps_maskIndexed st t fill enc hpos]
  exact emitWithCoins_mask ecEk ecCt _ _ t _ fill keyCoins (some enc.2)

/-- The final send stages commute in distribution with target masking. Refused indexed
encapsulations produce the same refusal; successful requests identify a positive epoch. -/
theorem sampledFinish_mask (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (fill : MaskFillers DK RKey REnc) (keyCoins : Option RKey)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining) :
    (simulateQ completedSamplerFullImpl
      (sampledFinish ecEk ecCt (st.maskSecrets t fill.secret)
        (keyCoins.map fun r => if masksFresh t st.res.resEpoch.toNat then fill.keygen else r))).run
          (maskCompleted t fill c) =ᵈ
      (fun w => (maskSendOutput t fill st.res.resEpoch.toNat w.1,
        maskCompleted t fill w.2)) <$>
        (simulateQ completedSamplerFullImpl (sampledFinish ecEk ecCt st keyCoins)).run c := by
  have hg : canEncaps (st.maskSecrets t fill.secret) = canEncaps st := rfl
  have he : (st.maskSecrets t fill.secret).res = st.res := rfl
  have hd : (st.maskSecrets t fill.secret).req.dk.lookup (st.res.resEpoch + 1) =
      (st.req.dk.lookup (st.res.resEpoch + 1)).map
        (fun dk => if hiddenSecret t st.req.updated (st.res.resEpoch + 1)
          then fill.secret else dk) := by
    exact lookup_mapSecrets
      (fun e dk => if hiddenSecret t st.req.updated e then fill.secret else dk)
      st.req.dk (st.res.resEpoch + 1)
  unfold sampledFinish
  rw [hg, he]
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true, hd]
    cases hek : st.res.ekPeer st.res.resEpoch with
    | none => simp [simulateQ_pure, maskSendOutput]
    | some ek =>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
      | none => simp [simulateQ_pure, maskSendOutput]
      | some dk =>
        simp only [Option.map_some, simulateQ_bind, StateT.run_bind]
        rw [requestEncaps_mask t _ fill c hlen]
        simp only [bind_map_left, map_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => ?_
        have hpos := (requestEncaps_completed_support _ c hlen w hw).2
        cases hwenc : w.1 with
        | none => simp [simulateQ_pure, maskSendOutput]
        | some enc =>
          have hp : 0 < st.res.resEpoch.toNat := hpos (by simp [hwenc])
          simp only [Option.map_some, Option.bind_some, simulateQ_pure,
            StateT.run_pure, map_pure]
          rw [emitEncapsulation_mask ecEk ecCt st t fill keyCoins enc hp]
  · have h := emitWithCoins_mask ecEk ecCt (none : Option (ℕ × K)) st t st.res.resEpoch.toNat
      fill keyCoins none
    rw [Option.map_none] at h
    simp only [hc, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure, h,
      EvalDistEq.refl]

/-- The epoch at which a send may sample generation or encapsulation coins. -/
def sendPrimitiveEpoch (st : State Par EK DK CT Sym) : ℕ :=
  if canAdvance st then (st.res.resEpoch + 2).toNat else st.res.resEpoch.toNat

/-- Masking a fresh pair replaces its coins exactly when the round exposes the target. -/
theorem maskFresh_coins (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (fresh : (EK × DK) × RKey) :
    (maskFresh t fill e fresh).2 = if masksFresh t e then fill.keygen else fresh.2 := by
  unfold maskFresh
  split <;> rfl

/-- A full send on the masked tape has the same response and successor distribution after
masking its secrets and returned coins. This includes speculative generation and refusal. -/
theorem sampledSend_mask (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining) :
    (simulateQ completedSamplerFullImpl
      (sampledSend ecEk ecCt (st.maskSecrets t fill.secret))).run (maskCompleted t fill c) =ᵈ
      (fun w => (maskSendOutput t fill (sendPrimitiveEpoch st) w.1,
        maskCompleted t fill w.2)) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run c := by
  have hg : canAdvance (st.maskSecrets t fill.secret) = canAdvance st := rfl
  have he : (st.maskSecrets t fill.secret).res = st.res := rfl
  unfold sampledSend
  rw [hg]
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, he, simulateQ_bind, StateT.run_bind]
    rw [requestFresh_mask t _ fill c hlen]
    simp only [bind_map_left, map_bind]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => ?_
    obtain ⟨hlen', hpos⟩ := requestFresh_completed_support _ c hlen w hw
    cases hf : w.1 with
    | none => simp [simulateQ_pure, maskSendOutput]
    | some fresh =>
      have hp : 0 < (st.res.resEpoch + 2).toNat := hpos (by simp [hf])
      simp only [Option.map_some]
      rw [installFresh_maskIndexed st t fill fresh hp, maskFresh_coins]
      have hm := sampledFinish_mask ecEk ecCt (installFresh st fresh.1) t fill
        (some fresh.2) w.2 hlen'
      simp only [Option.map_some, sendPrimitiveEpoch, hc, ite_true] at hm ⊢
      exact hm
  · simp only [hc, sendPrimitiveEpoch]
    exact sampledFinish_mask ecEk ecCt st t fill none c hlen

end oppRkemCKA.rleakSampler
