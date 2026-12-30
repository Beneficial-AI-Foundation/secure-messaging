/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript.Facts

/-!
# Preservation of transcript support consistency

Adding a supported fresh key pair or a complete supported encapsulation round preserves
primitive support consistency. Each update fills a previously empty transcript slot.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- A recorded encapsulation has a key pair at its own receiving index. -/
theorem Transcript.Valid.enc_keypair_current
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) {e : ℤ} {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T e).enc = some round) : (T e).keypair.isSome = true := by
  obtain ⟨peer, hpeer, _, _⟩ := hvalid.enc_inputs e round henc
  by_cases he : e = 1
  · simp [he, hvalid.bootstrap]
  · simp only [Transcript.updatedPair, he, ite_false] at hpeer
    obtain ⟨prev, hp, _⟩ := Option.map_eq_some_iff.mp hpeer
    have hf := hvalid.enc_fresh (e - 1) prev hp
    simpa using congrArg Option.isSome hf

private theorem setKeypair_updated (T : Transcript EK DK CT K) (t : ℤ) (keys : EK × DK)
    (ht : t ≠ 1) (e : ℤ) : (T.setKeypair t keys).updatedPair e = T.updatedPair e := by
  by_cases he : e = 1
  · subst e
    simp [Transcript.updatedPair, Transcript.setKeypair, Ne.symm ht]
  · by_cases he' : e - 1 = t <;>
      simp [Transcript.updatedPair, he, Transcript.setKeypair, he']

/-- Filling a fresh-key slot with a supported pair preserves transcript validity. -/
theorem Transcript.Valid.setKeypair
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (t : ℤ) (keys : EK × DK)
    (ht : 1 < t) (hempty : (T t).keypair = none)
    (hkeys : keys ∈ support ((if t % 2 = 0 then Role.A else Role.B).keygen rkem ik.1)) :
    (T.setKeypair t keys).Valid rkem hDet ik := by
  have hne : t ≠ 1 := by omega
  have henc : ∀ e, (T.setKeypair t keys e).enc = (T e).enc := by
    intro e
    by_cases he : e = t <;> simp [Transcript.setKeypair, he]
  have hretain : ∀ e old, (T e).keypair = some old →
      (T.setKeypair t keys e).keypair = some old := by
    intro e old hold
    have he : e ≠ t := by intro he; subst e; rw [hempty] at hold; cases hold
    simp [Transcript.setKeypair, he, hold]
  refine
    { bootstrap := by simpa [Transcript.setKeypair, Ne.symm hne] using hvalid.bootstrap
      keypair_pos := ?_
      fresh_mem := ?_
      enc_pos := fun e round h => hvalid.enc_pos e round (by simpa only [henc] using h)
      enc_fresh := fun e round h =>
        hretain _ _ (hvalid.enc_fresh e round (by simpa only [henc] using h))
      enc_inputs := ?_ }
  · intro e old hold
    by_cases he : e = t
    · omega
    · simp only [Transcript.setKeypair, Function.update_of_ne he] at hold
      exact hvalid.keypair_pos e old hold
  · intro e old hepos hold
    by_cases he : e = t
    · subst e
      simp only [Transcript.setKeypair, Function.update_self, Option.some.injEq] at hold
      subst old
      exact hkeys
    · simp only [Transcript.setKeypair, Function.update_of_ne he] at hold
      exact hvalid.fresh_mem e old hepos hold
  · intro e round hold
    rw [henc] at hold
    obtain ⟨peer, hp, he, hd⟩ := hvalid.enc_inputs e round hold
    exact ⟨peer, by rw [setKeypair_updated T t keys hne e]; exact hp, he, hd⟩

private theorem setEnc_updated_of_ne (T : Transcript EK DK CT K) (t e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) (hne : e ≠ t + 1) :
    (T.setEnc t round).updatedPair e = T.updatedPair e := by
  have he : e - 1 ≠ t := by omega
  by_cases he1 : e = 1
  · subst e
    by_cases het : (1 : ℤ) = t <;>
      simp [Transcript.updatedPair, Transcript.setEnc, het]
  · simp [Transcript.updatedPair, he1, Transcript.setEnc, he]

/-- Filling an encapsulation slot with a supported round preserves transcript validity. -/
theorem Transcript.Valid.setEnc
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (t : ℤ) (round : RKEMScheme.ChainRound EK DK CT K)
    (ht : 0 < t) (hempty : (T t).enc = none)
    (hfresh : (T (t + 1)).keypair = some round.fresh)
    (peer : EK × DK) (hpeer : T.updatedPair t = some peer)
    (henc : (round.ciphertext, round.senderKey, round.updated.2) ∈
      support ((if t % 2 = 1 then Role.A else Role.B).encaps rkem ik.1 peer.1 round.fresh.2))
    (hdec : (if t % 2 = 1 then Role.B else Role.A).decaps rkem hDet
      ik.1 peer.2 round.ciphertext round.fresh.1 = (round.receiverKey, round.updated.1)) :
    (T.setEnc t round).Valid rkem hDet ik := by
  have hkp : ∀ e, (T.setEnc t round e).keypair = (T e).keypair := by
    intro e
    by_cases he : e = t <;> simp [Transcript.setEnc, he]
  refine
    { bootstrap := by rw [hkp]; exact hvalid.bootstrap
      keypair_pos := fun e keys h => hvalid.keypair_pos e keys (by simpa only [hkp] using h)
      fresh_mem := fun e keys he h => hvalid.fresh_mem e keys he (by simpa only [hkp] using h)
      enc_pos := ?_
      enc_fresh := ?_
      enc_inputs := ?_ }
  · intro e r hr
    by_cases he : e = t
    · omega
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      exact hvalid.enc_pos e r hr
  · intro e r hr
    rw [hkp]
    by_cases he : e = t
    · subst e
      simp only [Transcript.setEnc, Function.update_self, Option.some.injEq] at hr
      subst r
      exact hfresh
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      exact hvalid.enc_fresh e r hr
  · intro e r hr
    by_cases he : e = t
    · subst e
      simp only [Transcript.setEnc, Function.update_self, Option.some.injEq] at hr
      subst r
      exact ⟨peer, by rw [setEnc_updated_of_ne T t t round (by omega)]; exact hpeer, henc, hdec⟩
    · simp only [Transcript.setEnc, Function.update_of_ne he] at hr
      obtain ⟨p, hp, hc, hd⟩ := hvalid.enc_inputs e r hr
      have hnext : e ≠ t + 1 := by
        intro heq
        have hne : t + 1 ≠ 1 := by omega
        simp [heq, Transcript.updatedPair, hne, hempty] at hp
      exact ⟨p, by rw [setEnc_updated_of_ne T t e round hnext]; exact hp, hc, hd⟩

end oppRkemCKA
