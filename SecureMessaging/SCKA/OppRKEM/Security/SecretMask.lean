/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Exposure
public import SecureMessaging.SCKA.OppRKEM.Security.RecordedReceive

/-!
# Secret-key masking at a selected challenge epoch

Masking replaces the receiving secret key at the target epoch and the following fresh secret
key, preserving their epoch tags and presence. It leaves send guards, vulnerability sets, and
recorded receive behavior unchanged. A state whose corruption does not expose the positive
target epoch is unchanged by masking.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Transform secret-key values without changing their epoch tags or any other local field. -/
def State.mapSecrets (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    State Par EK DK CT Sym :=
  { st with req := { st.req with dk := st.req.dk.map fun p => (p.1, f p.1 p.2) } }

/-- Lookup after transforming secret values keeps the same epoch and transforms its value. -/
theorem lookup_mapSecrets (f : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) :
    (xs.map fun p => (p.1, f p.1 p.2)).lookup e = (xs.lookup e).map (f e) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨i, dk⟩
    by_cases h : e = i
    · subst i
      simp
    · simp [List.lookup_cons, Bool.beq_eq_decide_eq, h, ih]

/-- Transforming secret values preserves the list of retained epochs. -/
@[simp] theorem State.mapSecrets_epochs (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    ((st.mapSecrets f).req.dk.map Prod.fst) = st.req.dk.map Prod.fst := by
  simp [State.mapSecrets, List.map_map, Function.comp_def]

/-- Secret-value transformations preserve corruption vulnerability. -/
@[simp] theorem vuln_mapSecrets (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    vuln (st.mapSecrets f) = vuln st := by
  simp [vuln, State.mapSecrets, List.map_map, Function.comp_def]

/-- Secret-value transformations preserve the fresh-generation guard. -/
@[simp] theorem canAdvance_mapSecrets (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    canAdvance (st.mapSecrets f) = canAdvance st := rfl

/-- Secret-value transformations preserve the encapsulation guard. -/
@[simp] theorem canEncaps_mapSecrets (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) :
    canEncaps (st.mapSecrets f) = canEncaps st := rfl

/-- Secret material excluded from a forward-security view at target epoch `t`. -/
def hiddenSecret (t : ℕ) (updated : Finset ℤ) (e : ℤ) : Prop :=
  e = (t : ℤ) ∨ (e = (t : ℤ) + 1 ∧ e ∉ updated)

instance (t : ℕ) (updated : Finset ℤ) (e : ℤ) : Decidable (hiddenSecret t updated e) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- Replace only the target's receiving secret and the following fresh secret by a filler. -/
def State.maskSecrets (t : ℕ) (filler : DK) (st : State Par EK DK CT Sym) :
    State Par EK DK CT Sym :=
  st.mapSecrets fun e dk => if hiddenSecret t st.req.updated e then filler else dk

/-- Masking preserves the corruption vulnerability test, including the fresh/updated flags. -/
@[simp] theorem vuln_maskSecrets (t : ℕ) (filler : DK) (st : State Par EK DK CT Sym) :
    vuln (st.maskSecrets t filler) = vuln st := vuln_mapSecrets _ _

/-- Every retained key selected by the mask exposes its positive target epoch. -/
theorem vulnerable_of_hiddenSecret (st : State Par EK DK CT Sym) {t : ℕ} (ht : 0 < t)
    {e : ℤ} {dk : DK} (he : (e, dk) ∈ st.req.dk)
    (hh : hiddenSecret t st.req.updated e) : t ∈ vuln st := by
  rcases hh with rfl | ⟨rfl, hfresh⟩
  · exact (mem_vuln_iff st t).mpr ⟨ht, Or.inl ⟨dk, he⟩⟩
  · exact (mem_vuln_iff st t).mpr ⟨ht, Or.inr ⟨⟨dk, he⟩, hfresh⟩⟩

/-- A permitted corruption that keeps `t` unexposed returns exactly the masked local state. -/
theorem State.maskSecrets_eq_of_not_vulnerable (st : State Par EK DK CT Sym)
    {t : ℕ} (ht : 0 < t) (hv : t ∉ vuln st) (filler : DK) :
    st.maskSecrets t filler = st := by
  have hm : st.req.dk.map
      (fun p => (p.1, if hiddenSecret t st.req.updated p.1 then filler else p.2)) =
      st.req.dk := by
    conv_rhs => rw [← List.map_id st.req.dk]
    apply List.map_congr_left
    intro p hp
    have hn : ¬hiddenSecret t st.req.updated p.1 :=
      fun h => hv (vulnerable_of_hiddenSecret st ht hp h)
    simp [hn]
  unfold State.maskSecrets State.mapSecrets
  rw [hm]

/-- Filtering out a consumed epoch commutes with transforming all remaining secret values. -/
theorem mapSecrets_filter (f : ℤ → DK → DK) (xs : List (ℤ × DK)) (e : ℤ) :
    (xs.map fun p => (p.1, f p.1 p.2)).filter (fun p => p.1 != e) =
      (xs.filter fun p => p.1 != e).map (fun p => (p.1, f p.1 p.2)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨i, dk⟩
    by_cases h : i = e <;> simp [h, ih]

/-- Transforming local secret values commutes with the receive-state constructor. -/
theorem recvFinish_mapSecrets (f : ℤ → DK → DK) (st : State Par EK DK CT Sym) (q : ℤ)
    (peer : ℤ → Option EK) (keys : List (ℤ × DK)) (chunks : Finset (ℕ × Sym))
    (ack : Acknowledgements) :
    recvFinish (st.mapSecrets f) q peer (keys.map fun p => (p.1, f p.1 p.2)) chunks ack =
      (recvFinish st q peer keys chunks ack).mapSecrets f := rfl

/-- Recorded receive uses secret-key presence, and never the secret-key values themselves. -/
theorem recvRecorded_mapSecrets [DecidableEq Sym] (T : Transcript EK DK CT K)
    (f : ℤ → DK → DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvRecorded T ecEk ecCt (st.mapSecrets f) ρ =
      (recvRecorded T ecEk ecCt st ρ).map fun (key, epoch, st') =>
        (key, epoch, st'.mapSecrets f) := by
  unfold recvRecorded recvFrom
  have hreq : recvReq (st.mapSecrets f) ρ = recvReq st ρ := rfl
  simp only [hreq]
  dsimp +instances only [State.mapSecrets]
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
          rw [lookup_mapSecrets]
          cases st.req.dk.lookup (recvReq st ρ) <;>
            simp only [Option.map_none, Option.map_some, Option.bind_eq_bind,
              Option.bind_none, Option.bind_some]
          · rfl
          · cases st.res.ekPeer (recvReq st ρ + 1) <;>
              simp only [Option.bind_none, Option.bind_some]
            · rfl
            · cases (T (recvReq st ρ)).enc <;>
                simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some]
              · rfl
              · rw [mapSecrets_filter]
                rfl
      · simp only [hct, ite_false]
        rfl

end oppRkemCKA
