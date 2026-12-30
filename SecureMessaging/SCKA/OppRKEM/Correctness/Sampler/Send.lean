/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.SCKA.OppRKEM.Correctness.Send

/-!
# Local send simulation by indexed sampling

The send computation separates fresh-key preparation from encapsulation and message emission.
This form allows each indexed request to be replaced by its ordinary primitive distribution.
-/

@[expose] public section

open OracleComp OracleSpec

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- The encapsulation and emission stages with indexed sampling. -/
def sampledFinish (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) : OracleComp (samplerSpec EK DK CT K)
      (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  if canEncaps st then
    let some _ := st.res.ekPeer st.res.resEpoch | return none
    let some _ := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← requestEncaps st.res.resEpoch.toNat
    return enc.bind (emitEncapsulation ecEk ecCt st)
  else
    return emitSend ecEk ecCt none st

/-- Send using indexed requests to the bounded RKEM sampler. -/
def sampledSend (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    OracleComp (samplerSpec EK DK CT K)
      (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  if canAdvance st then
    let fresh ← requestFresh (st.res.resEpoch + 2).toNat
    match fresh with
    | none => pure none
    | some keys => sampledFinish ecEk ecCt (installFresh st keys)
  else sampledFinish ecEk ecCt st

/-- If the encapsulation request has the primitive's output distribution, so does the complete
encapsulation and emission stage after forgetting sampler state. -/
theorem sampledFinish_marginal {S : Type} (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (impl : QueryImpl (samplerSpec EK DK CT K) (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S)
    (henc : ∀ ek dk, canEncaps st = true → st.res.ekPeer st.res.resEpoch = some ek →
      st.req.dk.lookup (st.res.resEpoch + 1) = some dk →
      Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
        some <$> role.encaps rkem st.par ek dk) :
    Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st)).run s =ᵈ
      ordinaryFinish role rkem ecEk ecCt st := by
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
            pure (x.1.bind (emitEncapsulation ecEk ecCt st))) =
            (fun x => x.bind (emitEncapsulation ecEk ecCt st)) <$>
              (Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rw [heq]
        refine (h.map _).trans ?_
        simp [map_eq_bind_pure_comp, bind_assoc]
  · simp [hc, simulateQ_pure, StateT.run_pure]

/-- Exact fresh-request sampling and matching continuation distributions imply the ordinary
send distribution after forgetting the sampler state. -/
theorem sampledSend_marginal_of_callbacks {S : Type} (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (impl : QueryImpl (samplerSpec EK DK CT K) (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S) (freshState : EK × DK → S)
    (hgen : canAdvance st = true →
      (simulateQ impl (requestFresh (st.res.resEpoch + 2).toNat)).run s = (do
        let fresh ← role.keygen rkem st.par
        pure (some fresh, freshState fresh)))
    (hfinishFresh : canAdvance st = true → ∀ fresh ∈ support (role.keygen rkem st.par),
      Prod.fst <$> (simulateQ impl
        (sampledFinish ecEk ecCt (installFresh st fresh))).run (freshState fresh) =ᵈ
        ordinaryFinish role rkem ecEk ecCt (installFresh st fresh))
    (hfinishOld : canAdvance st = false →
      Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st)).run s =ᵈ
        ordinaryFinish role rkem ecEk ecCt st) :
    Prod.fst <$> (simulateQ impl (sampledSend ecEk ecCt st)).run s =ᵈ
      send role rkem ecEk ecCt st := by
  unfold sampledSend
  rw [send_staged]
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, StateT.run_bind]
    rw [hgen hc]
    simp only [bind_assoc, pure_bind, map_bind]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ (hfinishFresh hc)
  · have hf : canAdvance st = false := Bool.eq_false_iff.mpr hc
    simpa only [hf, Bool.false_eq_true, ite_false] using hfinishOld hf

end oppRkemCKA
