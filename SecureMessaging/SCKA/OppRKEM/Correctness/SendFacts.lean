/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Send

/-!
# Outcomes of Opp-RKEM sends

A successful send consists of an optional fresh-key step, an optional encapsulation step,
and deterministic message emission. The relations below record the primitive samples and
the conditions for these steps.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- A possible state change during fresh-key preparation. -/
inductive FreshStep (keygen : Par → ProbComp (EK × DK))
    (st : State Par EK DK CT Sym) : State Par EK DK CT Sym → Prop
  /-- The advance guard is false, so no key is sampled. -/
  | waiting (h : canAdvance st = false) : FreshStep keygen st st
  /-- The advance guard is true and a possible fresh pair is installed. -/
  | generated (h : canAdvance st = true) (keys : EK × DK)
      (hkeys : keys ∈ support (keygen st.par)) :
      FreshStep keygen st (installFresh st keys)

/-- A successful state change during encapsulation preparation. -/
inductive EncapsStep (encaps : Par → EK → DK → ProbComp (CT × K × DK))
    (st : State Par EK DK CT Sym) : Option (ℕ × K) → State Par EK DK CT Sym → Prop
  /-- The encapsulation guard is false, so the state and emitted key remain unchanged. -/
  | waiting (h : canEncaps st = false) : EncapsStep encaps st none st
  /-- Required keys are present and a possible encapsulation is installed. -/
  | encapsulated (h : canEncaps st = true) (ek : EK) (dk : DK) (ct : CT) (key : K) (dk' : DK)
      (hek : st.res.ekPeer st.res.resEpoch = some ek)
      (hdk : st.req.dk.lookup (st.res.resEpoch + 1) = some dk)
      (henc : (ct, key, dk') ∈ support (encaps st.par ek dk)) :
      EncapsStep encaps st (some (st.res.resEpoch.toNat, key)) (installEncaps st ct dk')

/-- For every possible send result, some choice of fresh-key step leads to that result. -/
theorem send_support_fresh (role : Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (out)
    (h : out ∈ support (send role rkem ecEk ecCt st)) :
    ∃ fresh, FreshStep (role.keygen rkem) st fresh ∧
      out ∈ support (ordinaryFinish role rkem ecEk ecCt fresh) := by
  rw [send_staged] at h
  split at h
  · obtain ⟨keys, hkeys, hfinish⟩ := (mem_support_bind_iff _ _ _).mp h
    exact ⟨_, .generated ‹_› keys hkeys, hfinish⟩
  · exact ⟨_, .waiting (by simp_all), h⟩

/-- Every successful send has a fresh-key step, an encapsulation step, and an emission step. -/
theorem send_support_steps (role : Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st st' : State Par EK DK CT Sym) (key? : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (h : some (key?, msg, epoch, st') ∈ support (send role rkem ecEk ecCt st)) :
    ∃ fresh ready emittedKey,
      FreshStep (role.keygen rkem) st fresh ∧
      EncapsStep (role.encaps rkem) fresh emittedKey ready ∧
      emitSend ecEk ecCt emittedKey ready = some (key?, msg, epoch, st') := by
  obtain ⟨fresh, hgen, hfinish⟩ := send_support_fresh role rkem ecEk ecCt st _ h
  cases hc : canEncaps fresh with
  | false =>
    simp only [ordinaryFinish, hc, Bool.false_eq_true, ite_false, mem_support_pure_iff] at hfinish
    exact ⟨_, _, _, hgen, .waiting hc, hfinish.symm⟩
  | true =>
    cases he : fresh.res.ekPeer fresh.res.resEpoch with
    | none => simp [ordinaryFinish, hc, he] at hfinish
    | some ek =>
      cases hd : fresh.req.dk.lookup (fresh.res.resEpoch + 1) with
      | none => simp [ordinaryFinish, hc, he, hd] at hfinish
      | some dk =>
        simp only [ordinaryFinish, hc, ite_true, he, hd] at hfinish
        obtain ⟨⟨ct, key, dk'⟩, henc, hout⟩ := (mem_support_bind_iff _ _ _).mp hfinish
        rw [mem_support_pure_iff] at hout
        exact ⟨_, _, _, hgen, .encapsulated hc ek dk ct key dk' he hd henc,
          hout.symm⟩

/-- A successful emission preserves local material and records exactly the supplied optional key. -/
theorem emitSend_fields (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st st' : State Par EK DK CT Sym) (key? key?' : Option (ℕ × K)) (msg : Message Sym)
    (epoch : ℕ) (h : emitSend ecEk ecCt key? st = some (key?', msg, epoch, st')) :
    key?' = key? ∧ st' = { st with res := { st.res with ich := st'.res.ich } } ∧
      msg.tRes = st.res.resEpoch ∧ msg.tReq = st.req.reqEpoch ∧
      msg.ack.ctRec = decide (st.req.reqEpoch ∈ st.ack.ctRec) ∧
      epoch = st.ack.sendingHorizon := by
  by_cases he : st.res.resEpoch + 1 ∈ st.ack.ekRec
  · by_cases hc : st.res.resEpoch ∈ st.ack.ctRec <;>
      simp only [emitSend, he, hc, not_true_eq_false, not_false_eq_true,
        ite_true, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;> simp [finishMessage]
  · cases hk : st.req.ek <;>
      simp only [emitSend, he, hk, not_false_eq_true, ite_true, Option.pure_def,
        Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp [finishMessage]

end oppRkemCKA
