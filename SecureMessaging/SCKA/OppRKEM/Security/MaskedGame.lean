/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedReceive

/-!
# Target masking in the security-game state

Masking changes the two parties' secret values and the corresponding primitive-tape fields.
It retains all game key tables, message stores, counters, exposure and challenge sets, and the
correctness flag. Recorded receive updates commute with this transformation.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Mask both parties' secret keys while retaining the security game's bookkeeping. -/
def maskProtocol (t : ℕ) (filler : DK) (s : ProtocolGameState Par EK DK CT K Sym) :
    ProtocolGameState Par EK DK CT K Sym :=
  { s with stA := s.stA.maskSecrets t filler, stB := s.stB.maskSecrets t filler }

/-- Apply the same target mask to protocol state and completed primitive tape. -/
def maskGame (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (maskProtocol t fill.secret z.1, maskCompleted t fill z.2)

/-- Mask a full initialized tape, including its bootstrap receiving key and lookahead pair. -/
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

/-- Masking the bootstrap pair agrees with masking each role's initialized secret state. -/
theorem initialState_mask (role : Role) (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (par : Par) (pair : EK × DK) :
    initialState (CT := CT) (Sym := Sym) role (par, maskUpdated t fill 1 pair) =
      (initialState role (par, pair)).maskSecrets t fill.secret := by
  have ht : (1 : ℤ) = (t : ℤ) ↔ t = 1 := by omega
  cases role <;>
    simp [initialState, maskUpdated, State.maskSecrets, State.mapSecrets, hiddenSecret, ht]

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
theorem recvAUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (sentEpoch : ℕ) (key : Option (ℕ × K))
    (epoch : ℕ) (st : State Par EK DK CT Sym) :
    recvAUpdate (maskProtocol t filler s) sentEpoch key epoch (st.maskSecrets t filler) =
      maskProtocol t filler (recvAUpdate s sentEpoch key epoch st) := by
  cases key <;> rfl

/-- Masking commutes with B's receive bookkeeping. -/
theorem recvBUpdate_mask [DecidableEq K] (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) (sentEpoch : ℕ) (key : Option (ℕ × K))
    (epoch : ℕ) (st : State Par EK DK CT Sym) :
    recvBUpdate (maskProtocol t filler s) sentEpoch key epoch (st.maskSecrets t filler) =
      maskProtocol t filler (recvBUpdate s sentEpoch key epoch st) := by
  cases key <;> rfl

/-- The entire recorded receive query commutes with masking, including refused deliveries
and updates to the correctness flag. -/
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
