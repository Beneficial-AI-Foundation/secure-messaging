/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RecordedExecution
public import SecureMessaging.SCKA.OppRKEM.Security.TapeMask

/-!
# Recorded receives on masked tapes

The target mask preserves every recorded decapsulation result. Receiving also preserves the
updated-key flags that determine the local secret mask. Thus a receive on the masked tape and
masked local state returns the same key and epoch, together with the masked successor state.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Receiving never changes whether a retained epoch has an updated key. -/
theorem recvRecorded_updated [DecidableEq Sym] (T : Transcript EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym)
    (out : Option (ℕ × K) × ℕ × State Par EK DK CT Sym)
    (h : recvRecorded T ecEk ecCt st ρ = some out) : out.2.2.req.updated = st.req.updated := by
  unfold recvRecorded recvFrom at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h <;> cases h <;> rfl
    · split at h
      · split at h
        · cases h; rfl
        · cases hd : st.req.dk.lookup (recvReq st ρ) <;>
            simp only [hd, Option.bind_eq_bind, Option.bind_none, Option.bind_some] at h
          · cases h
          · cases he : st.res.ekPeer (recvReq st ρ + 1) <;>
              simp only [he, Option.bind_none, Option.bind_some] at h
            · cases h
            · cases hr : (T (recvReq st ρ)).enc <;>
                simp only [hr, Option.map_none, Option.map_some,
                  Option.bind_none, Option.bind_some] at h
              · cases h
              · cases h; rfl
      · cases h; rfl

/-- Recorded receives commute with the epoch-dependent local secret mask. -/
theorem recvRecorded_maskSecrets [DecidableEq Sym] (T : Transcript EK DK CT K)
    (t : ℕ) (filler : DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvRecorded T ecEk ecCt (st.maskSecrets t filler) ρ =
      (recvRecorded T ecEk ecCt st ρ).map fun (key, epoch, st') =>
        (key, epoch, st'.maskSecrets t filler) := by
  rw [State.maskSecrets, recvRecorded_mapSecrets]
  cases hr : recvRecorded T ecEk ecCt st ρ with
  | none => rfl
  | some out =>
    have hu := recvRecorded_updated T ecEk ecCt st ρ out hr
    simp only [Option.map_some, State.maskSecrets, hu]

namespace rleakSampler

variable {RKey REnc : Type}

/-- Masking a list of rounds preserves its recorded receiver keys and updated public keys. -/
theorem maskRoundsFrom_receiverView (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (maskRoundsFrom t fill e rounds).map (fun r => (r.receiverKey, r.updated.1)) =
      rounds.map (fun r => (r.receiverKey, r.updated.1)) := by
  induction rounds generalizing e with
  | nil => rfl
  | cons round rest ih => simp only [maskRoundsFrom, List.map_cons, maskRound, maskUpdated, ih]

/-- The masked partial sampler records exactly the same decapsulation results at every epoch. -/
theorem maskSampler_receiverView (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc) (e : ℤ) :
    (((maskSampler t fill s).forget.transcript e).enc.map
      fun r => (r.receiverKey, r.updated.1)) =
      ((s.forget.transcript e).enc.map fun r => (r.receiverKey, r.updated.1)) := by
  simp only [oppRkemCKA.SamplerState.transcript, SamplerState.forget, maskSampler]
  by_cases he : 0 < e
  · simp only [he, ite_true, List.getElem?_map, Option.map_map]
    have hm := congrArg (fun xs => xs[e.toNat - 1]?)
      (maskRoundsFrom_receiverView t fill 1 s.history)
    simp only [List.getElem?_map] at hm
    exact hm
  · simp only [he, ite_false, Option.map_none]

/-- Masking the primitive tape leaves every recorded receive computation unchanged. -/
theorem recvRecorded_maskSampler [DecidableEq Sym] (t : ℕ)
    (fill : MaskFillers DK RKey REnc) (s : SamplerState Par EK DK CT K RKey REnc)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvRecorded (maskSampler t fill s).forget.transcript ecEk ecCt st ρ =
      recvRecorded s.forget.transcript ecEk ecCt st ρ := by
  unfold recvRecorded
  apply recvFrom_congr
  intro _ _ _ _ _ _ _ _ _
  exact maskSampler_receiverView t fill s _

/-- Masking both the partial tape and local state commutes with receiving, preserving the
reported epoch and any generated key. -/
theorem recvRecorded_mask [DecidableEq Sym] (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvRecorded (maskSampler t fill s).forget.transcript ecEk ecCt
      (st.maskSecrets t fill.secret) ρ =
      (recvRecorded s.forget.transcript ecEk ecCt st ρ).map fun (key, epoch, st') =>
        (key, epoch, st'.maskSecrets t fill.secret) := by
  rw [recvRecorded_maskSampler, recvRecorded_maskSecrets]

end rleakSampler
end oppRkemCKA
