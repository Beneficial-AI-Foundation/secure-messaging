/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RecordedReceive
public import SecureMessaging.SCKA.OppRKEM.Security.Refusal

/-!
# Masking the decapsulation keys of a party

For a target epoch `t`, `State.maskDk` replaces the decapsulation key at `t` and any
fresh decapsulation key at `t + 1` by a fixed value. The predicate `hiddenDk` selects
these keys by epoch and update status.

Masking preserves the epochs exposed by corruption (`vuln_maskDk`). The epochs exposed by
a leaking send do not depend on the key values. If corruption does not expose `t > 0`,
masking leaves the entire state unchanged (`State.maskDk_eq_of_not_vulnerable`).
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Transform the stored decapsulation keys without changing their epochs or any other field. -/
def State.mapDk (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    State Par EK DK CT Sym :=
  { st with req := { st.req with dk := st.req.dk.map fun p => (p.1, f p.1 p.2) } }

/-- A lookup after the transformation returns the transformed key of the same epoch. -/
theorem lookup_mapDk (f : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) :
    (xs.map fun p => (p.1, f p.1 p.2)).lookup e = (xs.lookup e).map (f e) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨i, dk⟩
    by_cases h : e = i
    · subst i
      simp
    · simp [List.lookup_cons, Bool.beq_eq_decide_eq, h, ih]

/-- Transforming the decapsulation keys preserves the epochs exposed by corruption. -/
private theorem vuln_mapDk (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    vuln (st.mapDk f) = vuln st := by
  simp [vuln, State.mapDk, List.map_map, Function.comp_def]

/-- The predicate selecting epoch `t` and epoch `t + 1` when its key is still fresh. -/
def hiddenDk (t : ℕ) (updated : Finset ℤ) (e : ℤ) : Prop :=
  e = (t : ℤ) ∨ (e = (t : ℤ) + 1 ∧ e ∉ updated)

instance (t : ℕ) (updated : Finset ℤ) (e : ℤ) : Decidable (hiddenDk t updated e) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- Replace the selected decapsulation keys in `st` with `filler`. -/
def State.maskDk (t : ℕ) (filler : DK) (st : State Par EK DK CT Sym) :
    State Par EK DK CT Sym :=
  st.mapDk fun e dk => if hiddenDk t st.req.updated e then filler else dk

/-- Masking preserves the corruption vulnerability test, including the fresh/updated flags. -/
@[simp] theorem vuln_maskDk (t : ℕ) (filler : DK) (st : State Par EK DK CT Sym) :
    vuln (st.maskDk t filler) = vuln st := vuln_mapDk _ _

/-- Every retained key selected by the mask exposes its positive target epoch. -/
private theorem vulnerable_of_hiddenDk (st : State Par EK DK CT Sym) {t : ℕ} (ht : 0 < t)
    {e : ℤ} {dk : DK} (he : (e, dk) ∈ st.req.dk)
    (hh : hiddenDk t st.req.updated e) : t ∈ vuln st := by
  rcases hh with rfl | ⟨rfl, hfresh⟩
  · exact (mem_vuln_iff st t).mpr ⟨ht, Or.inl ⟨dk, he⟩⟩
  · exact (mem_vuln_iff st t).mpr ⟨ht, Or.inr ⟨⟨dk, he⟩, hfresh⟩⟩

/-- Masking at `t > 0` leaves `st` unchanged if corrupting `st` does not expose `t`. -/
theorem State.maskDk_eq_of_not_vulnerable (st : State Par EK DK CT Sym)
    {t : ℕ} (ht : 0 < t) (hv : t ∉ vuln st) (filler : DK) :
    st.maskDk t filler = st := by
  have hm : st.req.dk.map
      (fun p => (p.1, if hiddenDk t st.req.updated p.1 then filler else p.2)) =
      st.req.dk := by
    conv_rhs => rw [← List.map_id st.req.dk]
    apply List.map_congr_left
    intro p hp
    have hn : ¬hiddenDk t st.req.updated p.1 :=
      fun h => hv (vulnerable_of_hiddenDk st ht hp h)
    simp [hn]
  unfold State.maskDk State.mapDk
  rw [hm]

/-! ## Receiving with masked keys -/

/-- Filtering out a consumed epoch commutes with transforming the remaining keys. -/
private theorem mapDk_filter (f : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) :
    (xs.map fun p => (p.1, f p.1 p.2)).filter (fun p => p.1 != e) =
      (xs.filter fun p => p.1 != e).map (fun p => (p.1, f p.1 p.2)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨i, dk⟩
    by_cases h : i = e <;> simp [h, ih]

/-- Masking commutes with recorded receives, which check only the presence of the key. -/
theorem recvRecorded_maskDk [DecidableEq Sym] (T : Transcript EK DK CT K)
    (t : ℕ) (filler : DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvRecorded T ecEk ecCt (st.maskDk t filler) ρ =
      (recvRecorded T ecEk ecCt st ρ).map fun (key, epoch, st') =>
        (key, epoch, st'.maskDk t filler) := by
  unfold recvRecorded recvFrom
  have hreq : recvReq (st.maskDk t filler) ρ = recvReq st ρ := rfl
  simp only [hreq]
  dsimp +instances only [State.maskDk, State.mapDk]
  by_cases hst : ρ.tRes < st.req.reqEpoch
  · simp only [hst, ite_true]
    rfl
  · simp only [hst, ite_false]
    by_cases hpk : (st.res.ekPeer (recvReq st ρ + 1)).isNone = true ∧ ρ.bit = some 0
    · simp only [hpk]
      cases (insertChunkAndDecode ecEk st.req.receivedChunks ρ.ch).2 <;> rfl
    · simp only [hpk, ite_false]
      by_cases hct : recvReq st ρ ∉ (incorporateAck st.ack ρ).ctRec ∧ ρ.bit = some 1
      · simp only [hct]
        cases (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).2 with
        | none => rfl
        | some ct =>
          let f := fun i (dk : DK) => if hiddenDk t st.req.updated i then filler else dk
          rw [lookup_mapDk f, mapDk_filter f]
          cases st.req.dk.lookup (recvReq st ρ) <;>
            cases st.res.ekPeer (recvReq st ρ + 1) <;>
            cases (T (recvReq st ρ)).enc <;> rfl
      · simp only [hct, ite_false]
        rfl

/-! ## Installing keys and emitting messages -/

/-- Setting the key of an epoch commutes with transformations that agree outside that epoch. -/
private theorem setKey_map_change (f g : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) (dk : DK)
    (h : ∀ i k, (i, k) ∈ xs → i ≠ e → f i k = g i k) :
    EpochTable.set (xs.map fun p => (p.1, f p.1 p.2)) e (some (g e dk)) =
      (EpochTable.set xs e (some dk)).map fun p => (p.1, g p.1 p.2) := by
  simp only [EpochTable.set_list_some, List.map_cons, mapDk_filter]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, k⟩ hk
  obtain ⟨hmem, hne⟩ := List.mem_filter.mp hk
  have hne' : i ≠ e := by simpa using hne
  simp only [h i k hmem hne']

/-- A newly installed fresh decapsulation key is masked at epochs `t` and `t + 1`. -/
theorem installFresh_maskDk (st : State Par EK DK CT Sym) (keys : EK × DK)
    (t : ℕ) (filler : DK) :
    (installFresh st keys).maskDk t filler =
      installFresh (st.maskDk t filler)
        (keys.1, if st.res.resEpoch + 3 = (t : ℤ) ∨ st.res.resEpoch + 3 = (t : ℤ) + 1
          then filler else keys.2) := by
  let e := st.res.resEpoch + 3
  let f := fun i dk => if hiddenDk t st.req.updated i then filler else dk
  let g := fun i dk => if hiddenDk t (st.req.updated.erase e) i then filler else dk
  have hg : g e keys.2 =
      (if e = (t : ℤ) ∨ e = (t : ℤ) + 1 then filler else keys.2) := by
    simp [g, hiddenDk]
  have hm := setKey_map_change f g st.req.dk e keys.2 (by
    intro i dk _ hi
    simp [f, g, hiddenDk, hi]
    rfl)
  rw [hg] at hm
  simp only [State.maskDk, State.mapDk, installFresh]
  have he : st.res.resEpoch + 2 + 1 = e := by dsimp [e]; omega
  simp only [he]
  congr 2
  exact hm.symm

/-- The updated decapsulation key is masked exactly when its epoch is `t`. -/
theorem installEncaps_maskDk (st : State Par EK DK CT Sym) (ct : CT) (dk : DK)
    (t : ℕ) (filler : DK) :
    (installEncaps st ct dk).maskDk t filler =
      installEncaps (st.maskDk t filler) ct
        (if st.res.resEpoch + 1 = (t : ℤ) then filler else dk) := by
  let e := st.res.resEpoch + 1
  let f := fun i k => if hiddenDk t st.req.updated i then filler else k
  let g := fun i k => if hiddenDk t (insert e st.req.updated) i then filler else k
  have hg : g e dk = (if e = (t : ℤ) then filler else dk) := by
    simp [g, hiddenDk]
  have hm := setKey_map_change f g st.req.dk e dk (by
    intro i k _ hi
    simp [f, g, hiddenDk, hi]
    rfl)
  rw [hg] at hm
  simp only [State.maskDk, State.mapDk, installEncaps]
  congr 2
  exact hm.symm

/-- Masking the sender state preserves the emitted key, message and epoch. -/
theorem emitSend_maskDk (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K))
    (st : State Par EK DK CT Sym) (t : ℕ) (filler : DK) :
    emitSend ecEk ecCt key (st.maskDk t filler) =
      (emitSend ecEk ecCt key st).map fun (key', msg, epoch, st') =>
        (key', msg, epoch, st'.maskDk t filler) := by
  rcases st with ⟨res, ⟨epoch, keys, ek, chunks, updated⟩, ack, par⟩
  unfold emitSend
  dsimp +instances only [State.maskDk, State.mapDk]
  by_cases hp : res.resEpoch + 1 ∉ ack.ekRec
  · simp only [hp, not_false_eq_true, ↓reduceIte]
    cases ek <;> rfl
  · simp only [hp, ↓reduceIte]
    by_cases hc : res.resEpoch ∉ ack.ctRec <;>
      simp only [hc, not_false_eq_true, ↓reduceIte] <;> rfl

end oppRkemCKA
