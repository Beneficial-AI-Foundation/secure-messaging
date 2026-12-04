/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedSend

/-!
# Permitted randomness replies under target masking

A successful indexed request has a positive epoch. For such an epoch, the coin mask selects
exactly the positive epochs exposed by the corresponding primitive operation. Consequently a
successful leaking send that does not expose the target returns its original coin values.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- At a positive primitive epoch, a target outside its exposure set has unchanged coins. -/
theorem maskCoins_eq_of_not_exposed {t : ℕ} (ht : 0 < t) (e : ℤ)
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
theorem emitWithCoins_some_coins (ecEk : ErasureCodePayload EK Sym)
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
theorem sampledFinish_coin_shape (ecEk : ErasureCodePayload EK Sym)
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
  · simp only [hc] at hw
    have hcoins := emitWithCoins_some_coins ecEk ecCt none st keyCoins none out
      (congrArg Prod.fst hw).symm
    exact ⟨congrArg SendRand.keygenRand hcoins,
      fun _ => congrArg SendRand.encapsRand hcoins, fun htrue => (hc htrue).elim⟩

/-- A successful leaking send that leaves the positive target unexposed returns identical
coin values under the target mask. The proof also covers sends returning no coins. -/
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
