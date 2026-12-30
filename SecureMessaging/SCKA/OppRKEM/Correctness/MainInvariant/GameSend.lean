/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameState

/-!
# Correctness-game send updates

The game update uses the send's monotone epoch, known key prefix and fresh emitted key.
Transcript extension preserves prior correctness assertions whenever the extended transcript
agrees.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}
  [DecidableEq K]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
  {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
  {ecCt : ErasureCodePayload CT Sym} {T T' : Transcript EK DK CT K}
  {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)}

/-- A successful send by A preserves correctness under transcript agreement. -/
theorem ControlInv.sendAUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    {msg : Message Sym} {tsnd : ℕ} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hvalid : T'.Valid rkem hDet ik)
    (hback : T'.Agrees → T.Agrees) (hpar : st'.par = ik.1)
    (hmono : s.tcurA ≤ tsnd)
    (hprefix : SCKAScheme.knownPrefix (recordKey s.keyA key?) tsnd = true)
    (hkeys : ∀ e key, key? = some (e, key) → s.keyA e = none ∧
      (T'.Agrees → s.keyB e = none ∨ s.keyB e = some key))
    (hown : PartyInv .A ecEk ecCt T' st' s.stB
      (Function.update s.msgA (s.nA + 1) (some (msg, tsnd)))
      (recordKey s.keyA key?) tsnd)
    (hpeer : PartyInv .B ecEk ecCt T' s.stB st' s.msgB s.keyB s.tcurB) :
    ControlInv rkem hDet ik ecEk ecCt T'
      (SCKAScheme.sendAUpdate s key? msg tsnd st') := by
  cases key? with
  | none =>
      refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_⟩
      · exact hpar
      · exact h.parB
      · simpa [SCKAScheme.sendAUpdate] using hown
      · simpa [SCKAScheme.sendAUpdate] using hpeer
      · intro hagree
        simpa [SCKAScheme.sendAUpdate, h.correct (hback hagree), hmono] using hprefix
  | some v =>
      rcases v with ⟨e, key⟩
      obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
      refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_⟩
      · exact hpar
      · exact h.parB
      · simpa [SCKAScheme.sendAUpdate] using hown
      · simpa [SCKAScheme.sendAUpdate] using hpeer
      · intro hagree
        simp only [SCKAScheme.sendAUpdate, h.correct (hback hagree), hmono, decide_true,
          Bool.true_and, hfresh, Option.isNone_none]
        rcases hagreeKey hagree with hkey | hkey <;>
          simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
            beq_self_eq_true, Bool.or_true] <;>
          simpa using hprefix

/-- A successful send by B preserves correctness under transcript agreement. -/
theorem ControlInv.sendBUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    {msg : Message Sym} {tsnd : ℕ} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hvalid : T'.Valid rkem hDet ik)
    (hback : T'.Agrees → T.Agrees) (hpar : st'.par = ik.1)
    (hmono : s.tcurB ≤ tsnd)
    (hprefix : SCKAScheme.knownPrefix (recordKey s.keyB key?) tsnd = true)
    (hkeys : ∀ e key, key? = some (e, key) → s.keyB e = none ∧
      (T'.Agrees → s.keyA e = none ∨ s.keyA e = some key))
    (hown : PartyInv .B ecEk ecCt T' st' s.stA
      (Function.update s.msgB (s.nB + 1) (some (msg, tsnd)))
      (recordKey s.keyB key?) tsnd)
    (hpeer : PartyInv .A ecEk ecCt T' s.stA st' s.msgA s.keyA s.tcurA) :
    ControlInv rkem hDet ik ecEk ecCt T'
      (SCKAScheme.sendBUpdate s key? msg tsnd st') := by
  cases key? with
  | none =>
      refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_⟩
      · exact h.parA
      · exact hpar
      · simpa [SCKAScheme.sendBUpdate] using hpeer
      · simpa [SCKAScheme.sendBUpdate] using hown
      · intro hagree
        simpa [SCKAScheme.sendBUpdate, h.correct (hback hagree), hmono] using hprefix
  | some v =>
      rcases v with ⟨e, key⟩
      obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
      refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_⟩
      · exact h.parA
      · exact hpar
      · simpa [SCKAScheme.sendBUpdate] using hpeer
      · simpa [SCKAScheme.sendBUpdate] using hown
      · intro hagree
        simp only [SCKAScheme.sendBUpdate, h.correct (hback hagree), hmono, decide_true,
          Bool.true_and, hfresh, Option.isNone_none]
        rcases hagreeKey hagree with hkey | hkey <;>
          simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
            beq_self_eq_true, Bool.or_true] <;>
          simpa using hprefix

end oppRkemCKA
