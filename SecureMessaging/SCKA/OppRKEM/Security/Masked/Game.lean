/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RecordedExecution
public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Secrets
public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Tape

/-!
# Masking the Opp-RKEM security game

The function `maskGame` masks both parties' decapsulation keys and the corresponding keys
and coins on the completed RKEM tape for a target epoch `t`.

Masking commutes with initialization (`initGameState_mask`, `completedFromTape_mask`).
Every receive query on the masked state returns the same reply and leaves the masked
successor state (`recordedReceiveStep_mask`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Masking a list of rounds preserves its recorded receiver keys and updated public keys. -/
private theorem maskRoundsFrom_receiverView (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (maskRoundsFrom t fill e rounds).map (fun r => (r.receiverKey, r.updated.1)) =
      rounds.map (fun r => (r.receiverKey, r.updated.1)) := by
  induction rounds generalizing e with
  | nil => rfl
  | cons round rest ih => simp only [maskRoundsFrom, List.map_cons, maskRound, maskUpdated, ih]

/-- The masked partial sampler records exactly the same decapsulation results at every epoch. -/
private theorem maskSampler_receiverView (t : ℕ) (fill : MaskFillers DK RKey REnc)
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
private theorem recvRecorded_maskSampler [DecidableEq Sym] (t : ℕ)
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


/-! ## The protocol state and the completed tape -/

/-- Mask both parties' decapsulation keys and retain the game's tables and counters. -/
def maskProtocol (t : ℕ) (filler : DK) (s : ProtocolGameState Par EK DK CT K Sym) :
    ProtocolGameState Par EK DK CT K Sym :=
  { s with stA := s.stA.maskSecrets t filler, stB := s.stB.maskSecrets t filler }

/-- Apply the same target mask to protocol state and completed primitive tape. -/
def maskGame (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (maskProtocol t fill.secret z.1, maskCompleted t fill z.2)

/-- Mask the initial key pair, recorded rounds and final fresh pair. -/
def maskTape (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with initial := maskUpdated t fill 1 tape.initial
              rounds := maskRoundsFrom t fill 1 tape.rounds
              lookahead := maskFresh t fill (tape.rounds.length + 1) tape.lookahead }

/-- Masking commutes with turning an initialized full tape into a completed sampler. -/
theorem completedFromTape_mask (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (q : ℕ) :
    completedFromTape (maskTape t fill tape) q =
      maskCompleted t fill (completedFromTape tape q) := by
  simp [completedFromTape, maskTape, maskCompleted, maskSampler,
    initialSamplerState, maskRoundsFrom]

/-- Each party starts in the masked state when the initial key pair is masked. -/
private theorem initialState_mask (role : Role) (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (par : Par) (pair : EK × DK) :
    initialState (CT := CT) (Sym := Sym) role (par, maskUpdated t fill 1 pair) =
      (initialState role (par, pair)).maskSecrets t fill.secret := by
  have ht : (1 : ℤ) = (t : ℤ) ↔ t = 1 := by omega
  cases role <;>
    simp [initialState, initA, initB, maskUpdated, State.maskSecrets, State.mapSecrets,
      hiddenSecret, ht]

/-- Masking commutes with protocol-game initialization from the sampled bootstrap pair. -/
theorem initGameState_mask (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (par : Par) (pair : EK × DK) :
    (initGameState (initialState (CT := CT) (Sym := Sym) .A (par, maskUpdated t fill 1 pair))
      (initialState .B (par, maskUpdated t fill 1 pair)) : ProtocolGameState Par EK DK CT K Sym) =
      maskProtocol t fill.secret
        (initGameState (initialState .A (par, pair)) (initialState .B (par, pair))) := by
  rw [initialState_mask, initialState_mask]
  rfl

/-- Masking commutes with A's send bookkeeping. -/
theorem sendAUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (key : Option (ℕ × K))
    (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym) :
    sendAUpdate (maskProtocol t filler s) key msg epoch (st.maskSecrets t filler) =
      maskProtocol t filler (sendAUpdate s key msg epoch st) := by
  cases key <;> rfl

/-- Masking commutes with B's send bookkeeping. -/
theorem sendBUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (key : Option (ℕ × K))
    (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym) :
    sendBUpdate (maskProtocol t filler s) key msg epoch (st.maskSecrets t filler) =
      maskProtocol t filler (sendBUpdate s key msg epoch st) := by
  cases key <;> rfl

/-- Masking commutes with A's receive bookkeeping. -/
private theorem recvAUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (sentEpoch : ℕ) (key : Option (ℕ × K))
    (epoch : ℕ) (st : State Par EK DK CT Sym) :
    recvAUpdate (maskProtocol t filler s) sentEpoch key epoch (st.maskSecrets t filler) =
      maskProtocol t filler (recvAUpdate s sentEpoch key epoch st) := by
  cases key <;> rfl

/-- Masking commutes with B's receive bookkeeping. -/
private theorem recvBUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (sentEpoch : ℕ) (key : Option (ℕ × K))
    (epoch : ℕ) (st : State Par EK DK CT Sym) :
    recvBUpdate (maskProtocol t filler s) sentEpoch key epoch (st.maskSecrets t filler) =
      maskProtocol t filler (recvBUpdate s sentEpoch key epoch st) := by
  cases key <;> rfl

/-- Masking commutes with every receive query, including refused deliveries. -/
theorem recordedReceiveStep_mask [DecidableEq K] [DecidableEq Sym]
    (role : Role) (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (sampler : SamplerState Par EK DK CT K RKey REnc)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (n : ℕ) :
    recordedReceiveStep role (maskSampler t fill sampler).forget.transcript ecEk ecCt n
      (maskProtocol t fill.secret s) =
      let out := recordedReceiveStep role sampler.forget.transcript ecEk ecCt n s
      (out.1, maskProtocol t fill.secret out.2) := by
  cases role with
  | A =>
    simp only [recordedReceiveStep, maskProtocol]
    cases hm : s.msgB n with
    | none => rfl
    | some msg =>
      rcases msg with ⟨msg, sentEpoch⟩
      dsimp only
      rw [recvRecorded_mask]
      cases hr : recvRecorded sampler.forget.transcript ecEk ecCt s.stA msg with
      | none => rfl
      | some out =>
        simp only [Option.map_some]
        exact congrArg (fun state => (some (out.2.1, out.1.map Prod.fst), state))
          (recvAUpdate_mask t fill.secret s sentEpoch out.1 out.2.1 out.2.2)
  | B =>
    simp only [recordedReceiveStep, maskProtocol]
    cases hm : s.msgA n with
    | none => rfl
    | some msg =>
      rcases msg with ⟨msg, sentEpoch⟩
      dsimp only
      rw [recvRecorded_mask]
      cases hr : recvRecorded sampler.forget.transcript ecEk ecCt s.stB msg with
      | none => rfl
      | some out =>
        simp only [Option.map_some]
        exact congrArg (fun state => (some (out.2.1, out.1.map Prod.fst), state))
          (recvBUpdate_mask t fill.secret s sentEpoch out.1 out.2.1 out.2.2)

end oppRkemCKA.rleakSampler
