/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerSend
public import SecureMessaging.SCKA.OppRKEM.Correctness.SamplerSendCoupling

/-!
# Distribution of indexed sends with their coins

The protocol control invariant identifies each requested fresh pair and encapsulation. Under
that invariant, the indexed send returns exactly the ordinary leaking-send distribution,
including the joint correlation between its output state and both kinds of primitive coins.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type}

/-- Encapsulation with its coins, for the indicated protocol role. -/
def encaps (role : Role) {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → EK → DK → ProbComp ((CT × K × DK) × leak.EncRand) :=
  match role with
  | .A => leak.rencARleak
  | .B => leak.rencBRleak

/-- The encapsulation and emission stages of the construction's leaking send. -/
def ordinaryFinish (role : Role) {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (keyCoins : Option leak.KeygenRand) :
    ProbComp (SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand) := do
  if canEncaps st then
    let some ek := st.res.ekPeer st.res.resEpoch | return none
    let some dk := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← encaps role leak st.par ek dk
    return emitEncapsulation ecEk ecCt st keyCoins enc
  else
    return emitWithCoins ecEk ecCt none st keyCoins none

/-- The construction's leaking send with a shared role argument. -/
def sendRleak (role : Role) {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    ProbComp (SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :=
  sendWith (chainFreshRleak leak role.chainRole) (encaps role leak) ecEk ecCt st

/-- Separate the fresh-generation stage of the construction's leaking send. -/
theorem sendRleak_staged (role : Role) {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    sendRleak role leak ecEk ecCt st = (do
      if canAdvance st then
        let fresh ← chainFreshRleak leak role.chainRole st.par
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2)
      else ordinaryFinish role leak ecEk ecCt st none) := by
  unfold sendRleak sendWith prepareSendWith
  by_cases ha : canAdvance st = true
  · simp only [ha, ite_true, bind_assoc, pure_bind]
    apply bind_congr
    intro fresh
    unfold prepareEncapsWith ordinaryFinish
    by_cases hc : canEncaps (installFresh st fresh.1) = true
    · simp only [hc, ite_true]
      cases hek : (installFresh st fresh.1).res.ekPeer (installFresh st fresh.1).res.resEpoch <;>
        cases hdk : (installFresh st fresh.1).req.dk.lookup
          ((installFresh st fresh.1).res.resEpoch + 1) <;>
        simp [emitEncapsulation, emitWithCoins]
    · simp [hc, emitWithCoins]
  · simp only [ha, Bool.false_eq_true, ite_false, pure_bind]
    unfold prepareEncapsWith ordinaryFinish
    by_cases hc : canEncaps st = true
    · simp only [hc, ite_true]
      cases hek : st.res.ekPeer st.res.resEpoch <;>
        cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) <;>
        simp [emitEncapsulation, emitWithCoins]
    · simp [hc, emitWithCoins]

/-- A matching indexed encapsulation distribution gives the ordinary final send stages,
including their returned coins. -/
theorem sampledFinish_marginal {S : Type} (role : Role)
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (impl : QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (coins : Option leak.KeygenRand) (s : S)
    (henc : ∀ ek dk, canEncaps st = true → st.res.ekPeer st.res.resEpoch = some ek →
      st.req.dk.lookup (st.res.resEpoch + 1) = some dk →
      Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
        some <$> encaps role leak st.par ek dk) :
    Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st coins)).run s =ᵈ
      ordinaryFinish role leak ecEk ecCt st coins := by
  unfold sampledFinish ordinaryFinish
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true]
    cases hek : st.res.ekPeer st.res.resEpoch with
    | none => simp [simulateQ_pure, StateT.run_pure]
    | some ek =>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
      | none => simp [simulateQ_pure, StateT.run_pure]
      | some dk =>
        have h := henc ek dk hc hek hdk
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          map_bind, map_pure]
        have heq : (do
            let x ← (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s
            pure (x.1.bind (emitEncapsulation ecEk ecCt st coins))) =
            (fun x => x.bind (emitEncapsulation ecEk ecCt st coins)) <$>
              (Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rw [heq]
        refine (h.map _).trans ?_
        simp [map_eq_bind_pure_comp, bind_assoc]
  · simp [hc, simulateQ_pure, StateT.run_pure]

/-- Fresh generation and both possible continuations determine the complete leaking send's
output distribution, jointly with the coins returned by the construction. -/
theorem sampledSend_marginal_of_callbacks {S : Type} (role : Role)
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (impl : QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S) (freshState : (EK × DK) × leak.KeygenRand → S)
    (hgen : canAdvance st = true →
      (simulateQ impl (requestFresh (st.res.resEpoch + 2).toNat)).run s = (do
        let fresh ← chainFreshRleak leak role.chainRole st.par
        pure (some fresh, freshState fresh)))
    (hfinishFresh : canAdvance st = true →
      ∀ fresh ∈ support (chainFreshRleak leak role.chainRole st.par),
      Prod.fst <$> (simulateQ impl
        (sampledFinish ecEk ecCt (installFresh st fresh.1) (some fresh.2))).run
          (freshState fresh) =ᵈ
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2))
    (hfinishOld : canAdvance st = false →
      Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st none)).run s =ᵈ
        ordinaryFinish role leak ecEk ecCt st none) :
    Prod.fst <$> (simulateQ impl (sampledSend ecEk ecCt st)).run s =ᵈ
      sendRleak role leak ecEk ecCt st := by
  rw [sendRleak_staged]
  unfold sampledSend
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, StateT.run_bind]
    rw [hgen hc]
    simp only [bind_assoc, pure_bind, map_bind]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ (hfinishFresh hc)
  · have hf : canAdvance st = false := Bool.eq_false_iff.mpr hc
    simpa only [hf, Bool.false_eq_true, ite_false] using hfinishOld hf

end oppRkemCKA.rleakSampler
