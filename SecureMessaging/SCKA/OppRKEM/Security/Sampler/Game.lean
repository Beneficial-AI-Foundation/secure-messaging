/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler.Send
public import SecureMessaging.SCKA.OppRKEM.Security.Refusal
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Game
public import ToVCVio.OracleComp.SimSemantics.StateT.MapStateTBase

/-!
# The security game with an RKEM sampler

This module defines the security oracles `samplerGameImpl` and the invariant
`SamplerGameInv` relating the game state, RKEM sampler and remaining send budget.
Ordinary sends discard the sampled coins. Leaking sends check for conflicts with
earlier challenges before sampling and return the coins on success.

Each permitted query preserves the invariant. Discarding the sampler state gives
the joint distribution of the reply and game state in the SCKA security experiment.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.Security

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
  oppRkemCKA.SamplerGameInv rkem hDet ik ecEk ecCt z.1 z.2.forget budget

/-- Forward uniform queries to the uniform component of the sampler. -/
@[simps -isSimp]
def probImpl : QueryImpl unifSpec (OracleComp (samplerFullSpec EK DK CT K RKey REnc)) :=
  .mk fun n => (samplerFullSpec EK DK CT K RKey REnc).query (.inl n)

/-- Uniform queries leave the RKEM sampler unchanged. -/
private theorem probImpl_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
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

/-- The ordinary reply and protocol update obtained by discarding an indexed send's coins. -/
def ordinarySendReply [DecidableEq K] (role : Role)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    SendOutput Par EK DK CT K Sym RKey REnc →
      Option (ℕ × Option ℕ × Message Sym) × ProtocolGameState Par EK DK CT K Sym
  | none => (none, s)
  | some (key, msg, epoch, st, _) =>
    (some (epoch, key.map Prod.fst, msg),
      match role with
      | .A => sendAUpdate s key msg epoch st
      | .B => sendBUpdate s key msg epoch st)

/-- Select a party's local state from the protocol security game. -/
def partyState (role : Role) (s : ProtocolGameState Par EK DK CT K Sym) : State Par EK DK CT Sym :=
  match role with
  | .A => s.stA
  | .B => s.stB

/-- A successful leaking send returns the coins and records the exposed epochs. -/
def leakingSendReply [DecidableEq K] (role : Role)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    SendOutput Par EK DK CT K Sym RKey REnc →
      Option (ℕ × Option ℕ × Message Sym × SendRand RKey REnc) ×
        ProtocolGameState Par EK DK CT K Sym
  | none => (none, s)
  | some (key, msg, epoch, st, coins) =>
    (some (epoch, key.map Prod.fst, msg, coins),
      { (ordinarySendReply role s (some (key, msg, epoch, st, coins))).2 with
        exposed := s.exposed ∪ plannedExposure (partyState role s) })

/-- The ordinary send handler discards the sampled coins. -/
@[simps -isSimp]
def sampledOracleSend [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message Sym))
      (StateT (ProtocolGameState Par EK DK CT K Sym)
        (OracleComp (samplerFullSpec EK DK CT K RKey REnc))) :=
  .mk fun () s => ordinarySendReply role s <$> sampledSend ecEk ecCt (partyState role s)

/-- A leaking send checks for a conflict with earlier challenges before sampling. -/
@[simps -isSimp]
def sampledOracleSendRleak [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message Sym × SendRand RKey REnc))
      (StateT (ProtocolGameState Par EK DK CT K Sym)
        (OracleComp (samplerFullSpec EK DK CT K RKey REnc))) :=
  .mk fun () s =>
    if plannedExposure (partyState role s) ∩ s.challenged ≠ ∅ then pure (none, s)
    else leakingSendReply role s <$> sampledSend ecEk ecCt (partyState role s)

section Oracles

variable {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
  [DecidableEq K] [DecidableEq Sym] [SampleableType K] (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)

/-- Answer SCKA security queries using the RKEM sampler. -/
def sampledSecurityImpl :
    QueryImpl (securitySpec leak Sym) (StateT (ProtocolGameState Par EK DK CT K Sym)
      (OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand))) :=
  let prob := probImpl (EK := EK) (DK := DK) (CT := CT) (K := K)
    (RKey := leak.KeygenRand) (REnc := leak.EncRand)
  let protocol := scheme rkem hDet ecEk ecCt leak
  prob.mapStateTBase
    (oracleUnif (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)) +
    sampledOracleSend (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) .A ecEk ecCt +
    sampledOracleSend (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) .B ecEk ecCt +
    prob.mapStateTBase (oracleRecvA protocol) + prob.mapStateTBase (oracleRecvB protocol) +
    sampledOracleSendRleak (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) .A ecEk ecCt +
    sampledOracleSendRleak (Par := Par) (DK := DK) (K := K)
      (RKey := leak.KeygenRand) (REnc := leak.EncRand) .B ecEk ecCt +
    prob.mapStateTBase
      (oracleChall b (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)) +
    prob.mapStateTBase
      (oracleCorruptA (vuln : State Par EK DK CT Sym → Finset ℕ)
        (State Par EK DK CT Sym) K (Message Sym)) +
    prob.mapStateTBase
      (oracleCorruptB (vuln : State Par EK DK CT Sym → Finset ℕ)
        (State Par EK DK CT Sym) K (Message Sym))

/-- Run the security oracles on a game state paired with a bounded RKEM sampler. -/
def samplerGameImpl :
    QueryImpl (securitySpec leak Sym)
      (StateT (SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  ((samplerFullImpl leak).mapStateTBase
    (sampledSecurityImpl leak hDet ecEk ecCt b)).flattenStateT

/-- A query returns the reply and updates both the protocol game and sampler states. -/
theorem samplerGameImpl_run (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b t).run z =
      (fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak)
          ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1)).run z.2 := rfl

end Oracles

/-- Initialization establishes the control and allowance invariant with all coins absent. -/
theorem samplerGameInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ) :
    SamplerGameInv (RKey := RKey) (REnc := REnc) rkem hDet ik ecEk ecCt
      (initGameState (initA ik) (initB ik),
        initialSamplerState ik.1 ik.2 q) q :=
  oppRkemCKA.samplerGameInv_initial rkem hDet ik ecEk ecCt q

/-- Changing the exposed and challenged sets preserves `ControlInv` for the same transcript. -/
private theorem controlInv_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {T : Transcript EK DK CT K}
    {s : ProtocolGameState Par EK DK CT K Sym}
    (h : ControlInv rkem hDet ik ecEk ecCt T s) (E C : Finset ℕ) :
    ControlInv rkem hDet ik ecEk ecCt T { s with exposed := E, challenged := C } := by
  cases h
  constructor <;> assumption

/-- Exposure and challenge bookkeeping preserve the sampler control invariant. -/
private theorem samplerGameInv_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {z : SamplerGameState Par EK DK CT K Sym RKey REnc}
    {budget : ℕ} (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (E C : Finset ℕ) :
    SamplerGameInv rkem hDet ik ecEk ecCt
      ({ z.1 with exposed := E, challenged := C }, z.2) budget :=
  ⟨controlInv_bookkeeping h.control E C, h.coherent, h.par, h.allowance⟩

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
  (hDet : rkem.DeterministicDecaps)

/-! ## Challenges and corruptions -/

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
private theorem samplerGame_bookkeeping_run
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

/-- A challenge or corruption gives the same reply and state as the security oracle. -/
theorem samplerGame_bookkeeping_projection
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
theorem samplerGame_bookkeeping_preserves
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

/-! ## Ordinary queries -/

omit [DecidableEq Sym] [SampleableType K] in
/-- Each sampled send preserves the control invariant and uses at most one round. -/
private theorem samplerGame_send_preserves (role : Role) {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym}
    {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand}
    {budget : ℕ} (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget)
    (out : SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (s' : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hout : (out, s') ∈ support ((simulateQ (samplerFullImpl leak)
      (sampledSend ecEk ecCt (partyState role z.1))).run z.2)) :
    SamplerGameInv rkem hDet ik ecEk ecCt
      ((ordinarySendReply role z.1 out).2, s') (budget - 1) := by
  have hrem : z.2.forget.remaining ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hb h.allowance)
  have hproj : (eraseSendRand out, s'.forget) ∈ support
      ((simulateQ (oppRkemCKA.samplerImpl rkem)
        (oppRkemCKA.sampledSend ecEk ecCt (partyState role z.1))).run z.2.forget) := by
    rw [← sampledSend_run_forget leak ecEk ecCt _ _, support_map]
    exact Set.mem_image_of_mem _ hout
  cases role with
  | A =>
    obtain ⟨hc, hp, hr, key?, msg, epoch, st, heq, hv, hback, hpar,
        hmono, hprefix, hkeys, hown, hpeer⟩ :=
      oppRkemCKA.sampledSend_preserves h.coherent h.control.valid
        h.control.partyA h.control.partyB h.control.parA h.par hrem (z.1.nA + 1) _ hproj
    rcases out with _ | ⟨key, msg', t, st', coins⟩
    · cases heq
    simp only [eraseSendRand, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨h.control.sendAUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
      hc, hp.trans h.par, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩
  | B =>
    obtain ⟨hc, hp, hr, key?, msg, epoch, st, heq, hv, hback, hpar,
        hmono, hprefix, hkeys, hown, hpeer⟩ :=
      oppRkemCKA.sampledSend_preserves h.coherent h.control.valid
        h.control.partyB h.control.partyA h.control.parB h.par hrem (z.1.nB + 1) _ hproj
    rcases out with _ | ⟨key, msg', t, st', coins⟩
    · cases heq
    simp only [eraseSendRand, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨h.control.sendBUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
      hc, hp.trans h.par, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩

/-- Uniform sampling and receives leave the RKEM sampler unchanged. -/
private theorem samplerGame_nonSend_run
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain) (ht : isSendQuery t = false)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z =
      (fun w => (w.1, (w.2, z.2))) <$>
        (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run z.1 := by
  rw [samplerGameImpl_run]
  have hquery :
      (sampledSecurityImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z.1 =
        simulateQ probImpl ((sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run z.1) := by
    rcases t with ((((n | u) | u) | n) | n) <;> first | rfl | cases ht
  rw [hquery, probImpl_run]
  simp only [Functor.map_map]
  rfl

/-- An allowed ordinary query preserves the security sampler invariant with its send cost. -/
theorem samplerGame_base_preserves (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬SCKAScheme.isSendQuery t = true ∨ 0 < budget)
    (w : (sckaCorrectnessSpec (Message Sym)).Range t ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support
      ((samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if SCKAScheme.isSendQuery t = true then budget - 1 else budget) := by
  by_cases ht : isSendQuery t = true
  · have hb := hcan.resolve_left (by simpa using ht)
    rw [ite_eq_left ht]
    rw [samplerGameImpl_run] at hw
    rcases t with ((((n | u) | u) | n) | n)
    · cases ht
    · cases u
      change w ∈ support ((fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak)
          (ordinarySendReply .A z.1 <$> sampledSend ecEk ecCt z.1.stA)).run z.2) at hw
      rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at hw
      obtain ⟨⟨out, s'⟩, hout, rfl⟩ := hw
      exact samplerGame_send_preserves leak .A h hb out s' hout
    · cases u
      change w ∈ support ((fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak)
          (ordinarySendReply .B z.1 <$> sampledSend ecEk ecCt z.1.stB)).run z.2) at hw
      rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at hw
      obtain ⟨⟨out, s'⟩, hout, rfl⟩ := hw
      exact samplerGame_send_preserves leak .B h hb out s' hout
    · cases ht
    · cases ht
  · rw [ite_eq_right ht]
    have hn := Bool.eq_false_iff.mpr ht
    rw [samplerGame_nonSend_run leak hDet ecEk ecCt b t hn, support_map] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    have hc := ControlInv.nonSend rkem hDet ecEk ecCt leak h.control hEk hCt t hn w hw
    exact { h with control := hc }

/-- For an ordinary query within budget, the reply and game state have the same joint
distribution as in the SCKA correctness game. -/
theorem samplerGame_base_projection (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬SCKAScheme.isSendQuery t = true ∨ 0 < budget) :
    (fun w => (w.1, w.2.1)) <$>
      (samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z =ᵈ
        (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run z.1 := by
  by_cases ht : isSendQuery t = true
  · have hb := hcan.resolve_left (by simpa using ht)
    have hrem : z.2.remaining ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hb h.allowance)
    rw [samplerGameImpl_run]
    rcases t with ((((n | u) | u) | n) | n)
    · cases ht
    · cases u
      change (fun w => (w.1, w.2.1)) <$> ((fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak) (ordinarySendReply .A z.1 <$>
          sampledSend ecEk ecCt z.1.stA)).run z.2) =ᵈ
        (oracleSendA (scheme rkem hDet ecEk ecCt leak) ()).run z.1
      rw [simulateQ_map, StateT.run_map, oracleSendA_run_eq]
      have hm := (sampledSend_marginal leak h.coherent h.control.valid h.control.partyA
        h.control.partyB h.control.parA h.par hrem).map (ordinarySendReply .A z.1)
      simp only [Functor.map_map] at hm ⊢
      refine hm.trans ?_
      simp only [scheme, sendA, send_eq_map_sendRleak .A rkem leak,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun out => ?_
      cases out <;> rfl
    · cases u
      change (fun w => (w.1, w.2.1)) <$> ((fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (samplerFullImpl leak) (ordinarySendReply .B z.1 <$>
          sampledSend ecEk ecCt z.1.stB)).run z.2) =ᵈ
        (oracleSendB (scheme rkem hDet ecEk ecCt leak) ()).run z.1
      rw [simulateQ_map, StateT.run_map, oracleSendB_run_eq]
      have hm := (sampledSend_marginal leak h.coherent h.control.valid h.control.partyB
        h.control.partyA h.control.parB h.par hrem).map (ordinarySendReply .B z.1)
      simp only [Functor.map_map] at hm ⊢
      refine hm.trans ?_
      simp only [scheme, sendB, send_eq_map_sendRleak .B rkem leak,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun out => ?_
      cases out <;> rfl
    · cases ht
    · cases ht
  · rw [samplerGame_nonSend_run leak hDet ecEk ecCt b t (Bool.eq_false_iff.mpr ht)]
    simp only [Functor.map_map, Prod.mk.eta, id_map', EvalDistEq.refl]

/-! ## Leaking sends -/

variable {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
  {ecCt : ErasureCodePayload CT Sym}
  {z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand} {budget : ℕ}
  (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget) (hb : 0 < budget)

/-- Run a leaking send for either party and retain the new sampler state. -/
def runLeakingSend (role : Role) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :=
  (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (samplerFullImpl leak)
      ((sampledOracleSendRleak role ecEk ecCt ()).run z.1)).run z.2

omit [DecidableEq Sym] [SampleableType K] in
/-- The sampler is consulted only after the exposure check succeeds. -/
private theorem runLeakingSend_eq (role : Role) :
    runLeakingSend leak role ecEk ecCt z =
      (if plannedExposure (partyState role z.1) ∩ z.1.challenged ≠ ∅ then pure (none, z) else
        (fun w => let a := leakingSendReply role z.1 w.1
                  (a.1, (a.2, w.2))) <$>
          (simulateQ (samplerFullImpl leak)
            (sampledSend ecEk ecCt (partyState role z.1))).run z.2) := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (samplerFullImpl leak)
      (if plannedExposure (partyState role z.1) ∩ z.1.challenged ≠ ∅ then pure (none, z.1)
       else leakingSendReply role z.1 <$> sampledSend ecEk ecCt (partyState role z.1))).run z.2 = _
  split
  · simp [simulateQ_pure, StateT.run_pure]
  · simp only [simulateQ_map, StateT.run_map, Functor.map_map]

include h hb in
omit [DecidableEq Sym] [SampleableType K] in
/-- A leaking send preserves the invariant with one less send available, even on refusal. -/
theorem samplerGame_leak_preserves (role : Role)
    (w : Option (ℕ × Option ℕ × Message Sym × SendRand leak.KeygenRand leak.EncRand) ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support (runLeakingSend leak role ecEk ecCt z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2 (budget - 1) := by
  rw [runLeakingSend_eq] at hw
  split at hw
  · obtain rfl := (mem_support_pure_iff _ _).mp hw
    exact { h with allowance := (Nat.sub_le _ _).trans h.allowance }
  · rw [support_map] at hw
    obtain ⟨⟨out, s'⟩, hout, rfl⟩ := hw
    have hp := samplerGame_send_preserves leak role h hb out s' hout
    cases out with
    | none => exact hp
    | some _ => exact samplerGameInv_bookkeeping hp _ _

include h hb in
omit [SampleableType K] in
/-- Discarding the sampler state preserves the joint distribution of the reply, coins
and game state of the protocol's leaking-send oracle. -/
theorem samplerGame_leak_projection (role : Role) :
    (fun w => (w.1, w.2.1)) <$> runLeakingSend leak role ecEk ecCt z =ᵈ
      (match role with
      | .A => (oracleSendArleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run z.1
      | .B => (oracleSendBrleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run z.1) := by
  rw [runLeakingSend_eq]
  have hrem : z.2.remaining ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hb h.allowance)
  have hm : Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (sampledSend ecEk ecCt (partyState role z.1))).run z.2 =ᵈ
      sendRleak role rkem leak ecEk ecCt (partyState role z.1) := by
    cases role with
    | A =>
      exact sampledSend_marginal leak h.coherent h.control.valid
        h.control.partyA h.control.partyB h.control.parA h.par hrem
    | B =>
      exact sampledSend_marginal leak h.coherent h.control.valid
        h.control.partyB h.control.partyA h.control.parB h.par hrem
  trans (
    if plannedExposure (partyState role z.1) ∩ z.1.challenged ≠ ∅ then pure (none, z.1)
    else leakingSendReply role z.1 <$>
      sendRleak role rkem leak ecEk ecCt (partyState role z.1))
  · split
    · simp
    · simpa only [Functor.map_map] using hm.map (leakingSendReply role z.1)
  · cases role
    case A =>
      refine EvalDistEq.trans ?_ (oracleSendArleak_run_planned rkem hDet ecEk ecCt leak z.1).symm
      simp only [partyState, sendArleak, map_eq_bind_pure_comp, Function.comp_def]
      split
      · rfl
      · refine EvalDistEq.bind_right _ fun out => ?_
        cases out <;> rfl
    case B =>
      refine EvalDistEq.trans ?_ (oracleSendBrleak_run_planned rkem hDet ecEk ecCt leak z.1).symm
      simp only [partyState, sendBrleak, map_eq_bind_pure_comp, Function.comp_def]
      split
      · rfl
      · refine EvalDistEq.bind_right _ fun out => ?_
        cases out <;> rfl

end oppRkemCKA.Security
