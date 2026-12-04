/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SendDistribution
public import SecureMessaging.SCKA.OppRKEM.Security.Refusal
public import SecureMessaging.SCKA.OppRKEM.Security.Invariant
public import SecureMessaging.SCKA.OppRKEM.Correctness.Quantitative

/-!
# Full security queries over the coin-retaining sampler

Ordinary sends and receives use the correctness reduction with primitive coins discarded from
the responses. Leaking sends retain those coins and check exposure conflicts before sampling.
Challenges and corruptions perform the existing game's operations, using only ambient
randomness and leaving the primitive sampler unchanged.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- The protocol security-game state, including exposure and challenge bookkeeping. -/
abbrev ProtocolGameState (Par EK DK CT K Sym : Type) :=
  GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)

/-- The protocol state paired with its partial primitive chain and coins. -/
abbrev SamplerGameState (Par EK DK CT K Sym RKey REnc : Type) :=
  ProtocolGameState Par EK DK CT K Sym × SamplerState Par EK DK CT K RKey REnc

/-- The correctness control invariant applied to the sampler after discarding its coins. -/
abbrev SamplerGameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (z : SamplerGameState Par EK DK CT K Sym RKey REnc) (budget : ℕ) : Prop :=
  oppRkemCKA.SamplerGameInv rkem hDet ik ecEk ecCt (z.1, z.2.forget) budget

/-- Uniform sampling forwarded to the security sampler's ambient randomness interface. -/
def probImpl : QueryImpl unifSpec (OracleComp (samplerFullSpec EK DK CT K RKey REnc)) :=
  fun n => (samplerFullSpec EK DK CT K RKey REnc).query (.inl n)

/-- Running ambient randomness leaves the primitive chain unchanged. -/
theorem probImpl_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) {α : Type} (oa : ProbComp α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (simulateQ (samplerFullImpl leak) (simulateQ probImpl oa)).run s =
      (fun a => (a, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, probImpl]
    change (do
      let answer ← (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t))
      (simulateQ (samplerFullImpl leak) (simulateQ probImpl (oa answer))).run s) =
        (fun a => (a, s)) <$> ((liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) >>= oa)
    rw [map_bind]
    exact bind_congr fun answer => ih answer s

/-- A's leaking-send handler rejects exposure conflicts before requesting any primitive. -/
def sampledOracleSendArleak [DecidableEq K]
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message Sym × SendRand RKey REnc))
      (StateT (ProtocolGameState Par EK DK CT K Sym)
        (OracleComp (samplerFullSpec EK DK CT K RKey REnc))) := fun () s => do
  if plannedExposure s.stA ∩ s.challenged ≠ ∅ then return (none, s)
  let out ← sampledSend ecEk ecCt s.stA
  match out with
  | none => pure (none, s)
  | some (key, msg, epoch, st, coins) =>
    pure (some (epoch, key.map Prod.fst, msg, coins),
      { sendAUpdate s key msg epoch st with exposed := s.exposed ∪ plannedExposure s.stA })

/-- The version of `sampledOracleSendArleak` for B. -/
def sampledOracleSendBrleak [DecidableEq K]
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message Sym × SendRand RKey REnc))
      (StateT (ProtocolGameState Par EK DK CT K Sym)
        (OracleComp (samplerFullSpec EK DK CT K RKey REnc))) := fun () s => do
  if plannedExposure s.stB ∩ s.challenged ≠ ∅ then return (none, s)
  let out ← sampledSend ecEk ecCt s.stB
  match out with
  | none => pure (none, s)
  | some (key, msg, epoch, st, coins) =>
    pure (some (epoch, key.map Prod.fst, msg, coins),
      { sendBUpdate s key msg epoch st with exposed := s.exposed ∪ plannedExposure s.stB })

/-- The complete security interface using indexed primitive requests. -/
def sampledSecurityImpl {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym) (StateT (ProtocolGameState Par EK DK CT K Sym)
      (OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand))) :=
  (forgetImpl (RKey := leak.KeygenRand) (REnc := leak.EncRand)).mapStateTBase
    (oppRkemCKA.sampledCorrectnessImpl rkem hDet ecEk ecCt) +
    sampledOracleSendArleak (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) ecEk ecCt +
    sampledOracleSendBrleak (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) ecEk ecCt +
    (probImpl (EK := EK) (DK := DK) (CT := CT) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand)).mapStateTBase
      (oracleChall b (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)) +
    (probImpl (EK := EK) (DK := DK) (CT := CT) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand)).mapStateTBase
      (oracleCorruptA (vuln : State Par EK DK CT Sym → Finset ℕ)
        (State Par EK DK CT Sym) K (Message Sym)) +
    (probImpl (EK := EK) (DK := DK) (CT := CT) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand)).mapStateTBase
      (oracleCorruptB (vuln : State Par EK DK CT Sym → Finset ℕ)
        (State Par EK DK CT Sym) K (Message Sym))

/-- The full security handler interpreted jointly with its bounded primitive sampler. -/
def samplerGameImpl {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  ((samplerFullImpl leak).mapStateTBase
    (sampledSecurityImpl leak hDet ecEk ecCt b)).flattenStateT

/-- The joint handler is the product-state form of the two nested state interpretations. -/
theorem samplerGameImpl_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b t).run z =
      (fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak)
          ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1)).run z.2 := rfl

/-- Initialization establishes the control and allowance invariant with all coins absent. -/
theorem samplerGameInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ) :
    SamplerGameInv (RKey := RKey) (REnc := REnc) rkem hDet ik ecEk ecCt
      (initGameState (initialState .A ik) (initialState .B ik),
        initialSamplerState ik.1 ik.2 q) q :=
  oppRkemCKA.samplerGameInv_initial rkem hDet ik ecEk ecCt q

/-- Exposure and challenge bookkeeping preserve the sampler control invariant. -/
theorem samplerGameInv_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {z : SamplerGameState Par EK DK CT K Sym RKey REnc}
    {budget : ℕ} (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (E C : Finset ℕ) :
    SamplerGameInv rkem hDet ik ecEk ecCt
      ({ z.1 with exposed := E, challenged := C }, z.2) budget :=
  ⟨h.control.with_security_bookkeeping E C, h.coherent, h.par, h.initial, h.allowance⟩

end oppRkemCKA.rleakSampler
