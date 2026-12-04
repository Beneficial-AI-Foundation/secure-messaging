/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SecretMask
public import SecureMessaging.SCKA.OppRKEM.Security.Refusal

/-!
# Secret masking during sends

Fresh installation masks the new key when its own epoch or its predecessor is the target.
Encapsulation marks the installed key updated, so only its own epoch remains hidden.
Message emission and the planned randomness-exposure set depend only on the unmasked fields.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Secret replacement commutes with transformations that agree outside the replaced epoch. -/
theorem setSecret_map_change (f g : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) (dk : DK)
    (h : ∀ i k, (i, k) ∈ xs → i ≠ e → f i k = g i k) :
    setSecret (xs.map fun p => (p.1, f p.1 p.2)) e (g e dk) =
      (setSecret xs e dk).map fun p => (p.1, g p.1 p.2) := by
  simp only [setSecret, List.map_cons, mapSecrets_filter]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, k⟩ hk
  obtain ⟨hmem, hne⟩ := List.mem_filter.mp hk
  have hne' : i ≠ e := by simpa using hne
  simp only [h i k hmem hne']

/-- Masking commutes with installing a fresh pair, hiding both positive exposure candidates. -/
theorem installFresh_maskSecrets (st : State Par EK DK CT Sym) (keys : EK × DK)
    (t : ℕ) (filler : DK) :
    (installFresh st keys).maskSecrets t filler =
      installFresh (st.maskSecrets t filler)
        (keys.1, if st.res.resEpoch + 3 = (t : ℤ) ∨ st.res.resEpoch + 3 = (t : ℤ) + 1
          then filler else keys.2) := by
  let e := st.res.resEpoch + 3
  let f := fun i dk => if hiddenSecret t st.req.updated i then filler else dk
  let g := fun i dk => if hiddenSecret t (st.req.updated.erase e) i then filler else dk
  have hg : g e keys.2 =
      (if e = (t : ℤ) ∨ e = (t : ℤ) + 1 then filler else keys.2) := by
    simp [g, hiddenSecret]
  have hm := setSecret_map_change f g st.req.dk e keys.2 (by
    intro i dk _ hi
    simp [f, g, hiddenSecret, hi]
    rfl)
  rw [hg] at hm
  simp only [State.maskSecrets, State.mapSecrets, installFresh]
  have he : st.res.resEpoch + 2 + 1 = e := by dsimp [e]; omega
  simp only [he]
  congr 2
  exact hm.symm

/-- Encapsulation preserves a hidden receiving key while exposing the next updated key to
the forward-security continuation. -/
theorem installEncaps_maskSecrets (st : State Par EK DK CT Sym) (ct : CT) (dk : DK)
    (t : ℕ) (filler : DK) :
    (installEncaps st ct dk).maskSecrets t filler =
      installEncaps (st.maskSecrets t filler) ct
        (if st.res.resEpoch + 1 = (t : ℤ) then filler else dk) := by
  let e := st.res.resEpoch + 1
  let f := fun i k => if hiddenSecret t st.req.updated i then filler else k
  let g := fun i k => if hiddenSecret t (insert e st.req.updated) i then filler else k
  have hg : g e dk = (if e = (t : ℤ) then filler else dk) := by
    simp [g, hiddenSecret]
  have hm := setSecret_map_change f g st.req.dk e dk (by
    intro i k _ hi
    simp [f, g, hiddenSecret, hi]
    rfl)
  rw [hg] at hm
  simp only [State.maskSecrets, State.mapSecrets, installEncaps]
  congr 2
  exact hm.symm

/-- Message headers and payload chunks are unaffected by secret-value transformations. -/
theorem emitSend_mapSecrets (f : ℤ → DK → DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) :
    emitSend ecEk ecCt key (st.mapSecrets f) =
      (emitSend ecEk ecCt key st).map fun (key', msg, epoch, st') =>
        (key', msg, epoch, st'.mapSecrets f) := by
  rcases st with ⟨par, ⟨epoch, keys, ek, chunks, updated⟩, res, ack⟩
  unfold emitSend
  dsimp +instances only [State.mapSecrets]
  by_cases hp : res.resEpoch + 1 ∉ ack.ekRec
  · simp only [hp, not_false_eq_true, ↓reduceIte]
    cases ek <;> rfl
  · simp only [hp, ↓reduceIte]
    by_cases hc : res.resEpoch ∉ ack.ctRec <;>
      simp only [hc, not_false_eq_true, ↓reduceIte] <;> rfl

/-- The pre-sampling exposure refusal test is independent of secret-key values. -/
@[simp] theorem plannedExposure_mapSecrets (f : ℤ → DK → DK)
    (st : State Par EK DK CT Sym) :
    plannedExposure (st.mapSecrets f) = plannedExposure st := rfl

/-- Masking leaves the planned randomness-exposure set unchanged. -/
@[simp] theorem plannedExposure_maskSecrets (t : ℕ) (filler : DK)
    (st : State Par EK DK CT Sym) :
    plannedExposure (st.maskSecrets t filler) = plannedExposure st :=
  plannedExposure_mapSecrets _ _

end oppRkemCKA
