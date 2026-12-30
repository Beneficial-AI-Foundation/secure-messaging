/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript

/-!
# Opp-RKEM transcript projections

The secret-key and public-key projections identify the inputs and outputs of a recorded
decapsulation. Acknowledging ciphertext `q` changes the public-key projection only at `q + 1`.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- A recorded updated pair determines its retained secret-key projection. -/
theorem Transcript.secret_eq_of_updatedPair (T : Transcript EK DK CT K)
    {e : ℤ} {keys : EK × DK} (h : T.updatedPair e = some keys) :
    T.secret e = some keys.2 := by
  unfold Transcript.secret
  by_cases he : e = 1
  · simp only [he, true_or, ite_true]
    simpa only [he, Option.map_some] using congrArg (Option.map Prod.snd) h
  · have hp : (T (e - 1)).enc.isSome = true := by
      unfold Transcript.updatedPair at h
      simp only [he, ite_false] at h
      cases hec : (T (e - 1)).enc with
      | none => simp [hec] at h
      | some round => simp
    simp [hp, h]

/-- Acknowledging ciphertext `q` leaves every other public-key projection unchanged. -/
theorem Transcript.public_insert_of_ne (T : Transcript EK DK CT K) (ack : Finset ℤ)
    (q e : ℤ) (hne : e ≠ q + 1) :
    T.public (insert q ack) e = T.public ack e := by
  have hpred : e - 1 ≠ q := by omega
  simp [Transcript.public, hpred]

/-- Acknowledging a positive recorded ciphertext selects its updated sender public key. -/
theorem Transcript.public_insert_current (T : Transcript EK DK CT K) (ack : Finset ℤ)
    {q : ℤ} (hqpos : 0 < q) {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T q).enc = some round) :
    T.public (insert q ack) (q + 1) = some round.updated.1 := by
  have hne : q + 1 ≠ 1 := by omega
  simp [Transcript.public, Transcript.updatedPair, hne, henc]

/-- Before acknowledging a ciphertext, its sender's public-key projection is fresh. -/
theorem Transcript.public_next_of_not_mem (T : Transcript EK DK CT K) (ack : Finset ℤ)
    {q : ℤ} (hqpos : 0 < q) (hqnot : q ∉ ack) :
    T.public ack (q + 1) = (T (q + 1)).keypair.map Prod.fst := by
  have hne : q + 1 ≠ 1 := by omega
  simp [Transcript.public, hne, hqnot]

/-- Deterministic decapsulation of a recorded ciphertext using the transcript projections
returns its recorded receiver key and updated sender public key. -/
theorem Transcript.Valid.decaps_eq
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    (hvalid : T.Valid rkem hDet ik) (role : Role) (ack : Finset ℤ)
    {q : ℤ} {round : RKEMScheme.ChainRound EK DK CT K}
    (henc : (T q).enc = some round) (hqpar : q % 2 = role.reqParity)
    (hqnot : q ∉ ack) {dk : DK} {ek : EK}
    (hdk : T.secret q = some dk) (hek : T.public ack (q + 1) = some ek) :
    role.decaps rkem hDet ik.1 dk round.ciphertext ek =
      (round.receiverKey, round.updated.1) := by
  have hqpos := hvalid.enc_pos q round henc
  obtain ⟨peer, hpeer, _, hdec⟩ := hvalid.enc_inputs q round henc
  have hdk' := T.secret_eq_of_updatedPair hpeer
  have hdkEq : dk = peer.2 := Option.some.inj (hdk.symm.trans hdk')
  rw [T.public_next_of_not_mem ack hqpos hqnot, hvalid.enc_fresh q round henc] at hek
  have hekEq : ek = round.fresh.1 := (Option.some.inj hek).symm
  subst dk
  subst ek
  cases role <;> simp only [Role.reqParity] at hqpar <;>
    simpa [hqpar, Role.decaps] using hdec

end oppRkemCKA
