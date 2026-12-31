/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Secrets
public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Tape
public import SecureMessaging.SCKA.OppRKEM.Security.Sampler.Send

/-!
# Sending with masked keys and coins

For target epoch `t`, `maskSendOutput` masks the sender's decapsulation keys and the
coins of key generation and encapsulation. Assume the tape suffix has one round for each
remaining round of the sampler.

* Sending on a masked state and tape has the same distribution as masking the result
  and tape after sending (`sampledSend_mask`).
* If a successful send does not expose `t > 0`, masking preserves the returned coins
  (`sampledSend_nonexposing_coins`).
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

/-- Mask the sender's new state and returned coins while retaining the key, message and epoch. -/
def maskSendOutput (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ) :
    SendOutput Par EK DK CT K Sym RKey REnc → SendOutput Par EK DK CT K Sym RKey REnc :=
  Option.map fun (key, msg, epoch, st, coins) =>
    (key, msg, epoch, st.maskSecrets t fill.secret, maskCoins t fill e coins)

/-- The indexed fresh-pair mask matches the receiving epoch installed in the local state. -/
private theorem installFresh_maskIndexed (st : State Par EK DK CT Sym) (t : ℕ)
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
private theorem installEncaps_maskIndexed (st : State Par EK DK CT Sym) (t : ℕ)
    (fill : MaskFillers DK RKey REnc) (enc : (CT × K × DK) × REnc)
    (hpos : 0 < st.res.resEpoch.toNat) :
    installEncaps (st.maskSecrets t fill.secret)
      (maskEncaps t fill st.res.resEpoch.toNat enc).1.1
      (maskEncaps t fill st.res.resEpoch.toNat enc).1.2.2 =
        (installEncaps st enc.1.1 enc.1.2.2).maskSecrets t fill.secret := by
  rw [installEncaps_maskSecrets]
  have he : t = st.res.resEpoch.toNat + 1 ↔ st.res.resEpoch + 1 = (t : ℤ) := by omega
  simp only [maskEncaps, he]

/-- Emission on a masked state returns the same message and epoch, with masked coins and
successor secrets. -/
private theorem emitWithCoins_mask (ecEk : ErasureCodePayload EK Sym)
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
private theorem emitEncapsulation_mask (ecEk : ErasureCodePayload EK Sym)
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

/-- Masking commutes in distribution with encapsulation and message emission. -/
private theorem sampledFinish_mask (ecEk : ErasureCodePayload EK Sym)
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
private theorem maskFresh_coins (t e : ℕ) (fill : MaskFillers DK RKey REnc)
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

/-! ## Coins returned by a leaking send -/

/-- At a positive primitive epoch, a target outside its exposure set has unchanged coins. -/
private theorem maskCoins_eq_of_not_exposed {t : ℕ} (ht : 0 < t) (e : ℤ)
    (he : 0 < e.toNat) (fill : MaskFillers DK RKey REnc)
    (hv : t ∉ roundExposure e) (coins : SendRand RKey REnc) :
    maskCoins t fill e.toNat coins = coins := by
  have hn : ¬masksFresh t e.toNat := by
    intro hm
    apply hv
    rw [mem_roundExposure_iff]
    exact ⟨ht, by unfold masksFresh at hm; omega⟩
  rcases coins with ⟨keyCoins, encCoins⟩
  cases keyCoins <;> cases encCoins <;> simp [maskCoins, hn]

/-- Every successful emission returns precisely the supplied coin values. -/
private theorem emitWithCoins_some_coins (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (keyCoins : Option RKey) (encCoins : Option REnc)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (h : emitWithCoins ecEk ecCt key st keyCoins encCoins = some out) :
    out.2.2.2.2 = ⟨keyCoins, encCoins⟩ := by
  unfold emitWithCoins at h
  cases he : emitSend ecEk ecCt key st <;> simp only [he, Option.map_none, Option.map_some] at h
  · cases h
  · cases h; rfl

/-- Successful final send stages retain generation coins, expose no encapsulation coins when
no encapsulation occurs, and use a positive epoch whenever encapsulation occurs. -/
private theorem sampledFinish_coin_shape (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (keyCoins : Option RKey)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : (some out, c') ∈ support
      ((simulateQ completedSamplerFullImpl (sampledFinish ecEk ecCt st keyCoins)).run c)) :
    out.2.2.2.2.keygenRand = keyCoins ∧
      (canEncaps st = false → out.2.2.2.2.encapsRand = none) ∧
      (canEncaps st = true → 0 < st.res.resEpoch.toNat) := by
  unfold sampledFinish at hw
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true] at hw
    cases hek : st.res.ekPeer st.res.resEpoch <;>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) <;>
      simp only [hek, hdk, simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
        Prod.mk.injEq, Option.some_ne_none, false_and] at hw
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨⟨enc, next⟩, henc, hout⟩ := hw
    have hp := (requestEncaps_completed_support _ c hlen (enc, next) henc).2
    cases enc with
    | none => simp [simulateQ_pure] at hout
    | some enc =>
      simp only [Option.bind_some, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at hout
      have hcoins := emitWithCoins_some_coins ecEk ecCt _ _ keyCoins (some enc.2)
        out hout.1.symm
      exact ⟨congrArg SendRand.keygenRand hcoins,
        fun hfalse => by simp [hc] at hfalse, fun _ => hp rfl⟩
  · simp only [hc, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hw
    have hcoins := emitWithCoins_some_coins ecEk ecCt none st keyCoins none out
      (congrArg Prod.fst hw).symm
    exact ⟨congrArg SendRand.keygenRand hcoins,
      fun _ => congrArg SendRand.encapsRand hcoins, fun htrue => (hc htrue).elim⟩

/-- If a successful send does not expose `t > 0`, its returned coins are unchanged. -/
theorem sampledSend_nonexposing_coins (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    {t : ℕ} (ht : 0 < t) (fill : MaskFillers DK RKey REnc)
    (hv : t ∉ plannedExposure st)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining)
    (out : Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)
    (c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : (some out, c') ∈ support
      ((simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run c)) :
    maskCoins t fill (sendPrimitiveEpoch st) out.2.2.2.2 = out.2.2.2.2 := by
  unfold sampledSend at hw
  by_cases ha : canAdvance st = true
  · simp only [ha, ite_true, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨⟨fresh, next⟩, hgen, hout⟩ := hw
    have hp := (requestFresh_completed_support _ c hlen (fresh, next) hgen).2
    cases fresh with
    | none => simp [simulateQ_pure] at hout
    | some fresh =>
      have hv' : t ∉ roundExposure (st.res.resEpoch + 2) := by
        simpa only [plannedExposure, ha, ite_true] using hv
      simp only [sendPrimitiveEpoch, ha, ite_true]
      exact maskCoins_eq_of_not_exposed ht _ (hp rfl) fill hv' _
  · simp only [ha] at hw
    obtain ⟨hkey, hnoenc, hpos⟩ := sampledFinish_coin_shape ecEk ecCt st none c hlen out c' hw
    cases hc : canEncaps st with
    | false =>
      have henc := hnoenc hc
      have hcoins : out.2.2.2.2 = ⟨none, none⟩ := by
        cases hcoin : out.2.2.2.2
        simp_all only
      rw [hcoins]
      rfl
    | true =>
      have hv' : t ∉ roundExposure st.res.resEpoch := by
        simpa only [plannedExposure, ha, hc, Bool.false_eq_true, ite_false, ite_true] using hv
      simp only [sendPrimitiveEpoch, ha]
      exact maskCoins_eq_of_not_exposed ht _ (hpos hc) fill hv' _

end oppRkemCKA.rleakSampler
