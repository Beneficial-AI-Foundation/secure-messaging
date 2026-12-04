/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerGame

/-!
# Challenges and corruptions leave the primitive chain unchanged

These security queries use the original game handlers. Their only persistent effects are
changes to the exposed and challenged epoch sets. They preserve the control invariant with
the same primitive transcript and remaining allowance.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The challenge and two corruption queries, indexed separately from sends and receives. -/
inductive BookkeepingQuery where
  | challenge (epoch : ℕ)
  | corruptA
  | corruptB

/-- Embed a bookkeeping query in the security game's query interface. -/
def BookkeepingQuery.index : BookkeepingQuery →
    (sckaSecuritySpec Unit Unit Unit Unit Unit).Domain
  | .challenge e => .inl (.inl (.inr e))
  | .corruptA => .inl (.inr ())
  | .corruptB => .inr ()

/-- A bookkeeping query uses its actual security-game operation and preserves the sampler. -/
theorem samplerGame_bookkeeping_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : BookkeepingQuery)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b t.index).run z =
      (fun w => (w.1, (w.2, z.2))) <$>
        (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t.index).run
          z.1 := by
  rw [samplerGameImpl_run]
  cases t with
  | challenge e =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ (samplerFullImpl leak) (simulateQ probImpl
        ((oracleChall b _ _ _ _ e).run z.1))).run z.2 = _
    rw [probImpl_run]
    simp only [Functor.map_map]
    rfl
  | corruptA =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ (samplerFullImpl leak) (simulateQ probImpl
        ((oracleCorruptA vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_run]
    simp only [Functor.map_map]
    rfl
  | corruptB =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ (samplerFullImpl leak) (simulateQ probImpl
        ((oracleCorruptB vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_run]
    simp only [Functor.map_map]
    rfl

/-- A bookkeeping query has exactly its actual joint reply/protocol-state computation. -/
theorem samplerGame_bookkeeping_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : BookkeepingQuery)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (fun w => (w.1, w.2.1)) <$>
      (samplerGameImpl leak hDet ecEk ecCt b t.index).run z =
        (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t.index).run
          z.1 := by
  rw [samplerGame_bookkeeping_run]
  simp only [Functor.map_map, Prod.mk.eta, id_map']

/-- A bookkeeping query preserves the control invariant and its remaining send budget. -/
theorem samplerGame_bookkeeping_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (b : Bool) (t : BookkeepingQuery)
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (w : (securitySpec leak Sym).Range t.index ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((samplerGameImpl leak hDet ecEk ecCt b t.index).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2 budget := by
  rw [samplerGame_bookkeeping_run, support_map, Set.mem_image] at hw
  obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
  let Inv := fun s : ProtocolGameState Par EK DK CT K Sym =>
    SamplerGameInv rkem hDet ik ecEk ecCt (s, z.2) budget
  have hE : ∀ s E, Inv s → Inv { s with exposed := E } := by
    intro s E hinv
    exact samplerGameInv_bookkeeping hinv E s.challenged
  have hC : ∀ s C, Inv s → Inv { s with challenged := C } := by
    intro s C hinv
    exact samplerGameInv_bookkeeping hinv s.exposed C
  cases t with
  | challenge e => exact oracleChall_preservesInv b Inv hC e z.1 h (answer, state) hs
  | corruptA => exact oracleCorruptA_preservesInv vuln Inv hE () z.1 h (answer, state) hs
  | corruptB => exact oracleCorruptB_preservesInv vuln Inv hE () z.1 h (answer, state) hs

end oppRkemCKA.rleakSampler
