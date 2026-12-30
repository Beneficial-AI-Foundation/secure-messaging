/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Completion
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.SendCoupling
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameRecv
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameSend

/-!
# Coupling the correctness game to the RKEM chain

Each send uses the sampler for fresh keys and encapsulation. Forgetting the sampler gives
the ordinary send distribution, and completing the sampler gives the same distribution of
rounds as before the query. Receives and uniform queries leave the sampler unchanged.
-/

@[expose] public section

open OracleSpec OracleComp SCKAScheme sckaCorrectnessSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- The two party states and the message and key tables of the correctness game. -/
abbrev CorrectnessState (Par EK DK CT K Sym : Type) :=
  GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)

/-- The protocol invariant and sampler coherence, indexed by the remaining send budget. -/
structure SamplerGameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (g : CorrectnessState Par EK DK CT K Sym) (s : SamplerState Par EK DK CT K)
    (budget : ℕ) : Prop where
  /-- The sampler transcript explains both protocol parties and the correctness flag. -/
  control : ControlInv rkem hDet ik ecEk ecCt s.transcript g
  /-- The next canonical role and receiver pair agree with the completed-round prefix. -/
  coherent : s.Coherent
  /-- Sampling retains the shared setup parameter. -/
  par : s.par = ik.1
  /-- Sampling retains the initial updated pair. -/
  initial : s.initial = ik.2
  /-- Each remaining adversarial send has an available canonical round. -/
  allowance : budget ≤ s.remaining

/-- Initialization establishes the joint invariant with the entire send allowance. -/
theorem samplerGameInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ) :
    SamplerGameInv rkem hDet ik ecEk ecCt
      (initGameState (initA ik) (initB ik))
      (initialSamplerState ik.1 ik.2 q) q := by
  refine ⟨?_, initialSamplerState_coherent ik.1 ik.2 q, rfl, rfl, le_rfl⟩
  rw [initialSamplerState_transcript]
  exact controlInv_initial rkem hDet ik ecEk ecCt

/-- A good sampler history forces the protocol correctness flag through the joint invariant. -/
theorem SamplerGameInv.correct [DecidableEq K]
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {g : CorrectnessState Par EK DK CT K Sym}
    {s : SamplerState Par EK DK CT K} {b : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt g s b) (hbad : s.bad = false) :
    g.correct = true :=
  h.control.correct (s.transcript_agrees_iff.mpr hbad)

/-- A coupling of a query `query` to a sampler starting in `s`. The joint sample must
preserve the law of the completed chain and satisfy `post` for every possible result. -/
def CoupledStep (rkem : RKEMScheme ProbComp Par EK DK CT K) {α : Type}
    (s : SamplerState Par EK DK CT K) (query : ProbComp α)
    (post : α → SamplerState Par EK DK CT K → Prop) : Prop :=
  ∃ joint : ProbComp (α × SamplerState Par EK DK CT K),
    (Prod.fst <$> joint =ᵈ query) ∧
    ((joint >>= fun z => completeHistory rkem z.2) =ᵈ completeHistory rkem s) ∧
    ∀ z ∈ support joint, post z.1 z.2

/-- A sampled computation with the right marginal also couples any deterministic
postprocessing of the result, including the game's send update. -/
private theorem coupledStep_map {α β : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {s : SamplerState Par EK DK CT K} {op : OracleComp (samplerSpec EK DK CT K) α}
    {actual : ProbComp α} {f : α → β} {post : β → SamplerState Par EK DK CT K → Prop}
    (hm : Prod.fst <$> (simulateQ (samplerImpl rkem) op).run s =ᵈ actual)
    (hp : ∀ out s', (out, s') ∈ support ((simulateQ (samplerImpl rkem) op).run s) →
      post (f out) s') :
    CoupledStep rkem s (f <$> actual) post := by
  refine ⟨(fun z => (f z.1, z.2)) <$> (simulateQ (samplerImpl rkem) op).run s, ?_, ?_, ?_⟩
  · simpa only [Functor.map_map] using hm.map f
  · rw [bind_map_left]
    exact completeHistory_run rkem op s
  · intro z hz
    rw [support_map] at hz
    obtain ⟨⟨out, s'⟩, hout, rfl⟩ := hz
    exact hp out s' hout

variable [DecidableEq K] [DecidableEq Sym]
  (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
  (leak : rkem.RandLeak)

/-- Uniform randomness and honest receives preserve the fixed-transcript control invariant. -/
theorem ControlInv.nonSend {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}
    {s : GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)}
    (h : ControlInv rkem hDet ik ecEk ecCt T s)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain) (hnot : isSendQuery t = false)
    (w : (sckaCorrectnessSpec (Message Sym)).Range t ×
      GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym))
    (hw : w ∈ support ((sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run s)) :
    ControlInv rkem hDet ik ecEk ecCt T w.2 := by
  rcases t with ((((n | u) | u) | n) | n)
  · exact oracleUnif_preservesInv (ControlInv rkem hDet ik ecEk ecCt T) n s h w hw
  · cases hnot
  · cases hnot
  · rcases (mem_support_oracleRecvA_run_iff _ s n w).mp hw with
      ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
        ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
    · exact h
    · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
        partyInv_recv_step h.partyA h.partyB hmsg hEk hCt h.valid h.parA
      have hrecv' : recv .A rkem hDet ecEk ecCt s.stA msg = none := hrecv
      rw [hrecv'] at hsuccess
      cases hsuccess
    · exact h.recvAUpdate hEk hCt hmsg hrecv
  · rcases (mem_support_oracleRecvB_run_iff _ s n w).mp hw with
      ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
        ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
    · exact h
    · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
        partyInv_recv_step h.partyB h.partyA hmsg hEk hCt h.valid h.parB
      have hrecv' : recv .B rkem hDet ecEk ecCt s.stB msg = none := hrecv
      rw [hrecv'] at hsuccess
      cases hsuccess
    · exact h.recvBUpdate hEk hCt hmsg hrecv

/-- Every query allowed by the remaining budget preserves the joint invariant. -/
theorem samplerGame_step {ik : InitKey Par EK DK}
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    {g : CorrectnessState Par EK DK CT K Sym} {s : SamplerState Par EK DK CT K} {b : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt g s b) (hcan : ¬isSendQuery t = true ∨ 0 < b) :
    CoupledStep rkem s ((sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run g)
      (fun z s' => SamplerGameInv rkem hDet ik ecEk ecCt z.2 s'
        (if isSendQuery t then b - 1 else b)) := by
  by_cases ht : isSendQuery t = true
  · have hb := hcan.resolve_left (by simpa using ht)
    have hrem : s.remaining ≠ 0 := by have := h.allowance; omega
    rw [ite_eq_left ht]
    rcases t with ((((n | u) | u) | n) | n)
    · cases ht
    · cases u
      change CoupledStep _ _ ((oracleSendA (scheme rkem hDet ecEk ecCt leak) ()).run g) _
      rw [oracleSendA_run_eq]
      refine coupledStep_map (sampledSend_marginal h.coherent h.control.valid
        h.control.partyA h.control.partyB h.control.parA h.par hrem) ?_
      intro out s' hout
      obtain ⟨hc, hp, hi, hr, key?, msg, epoch, st, rfl, hv, hback, hpar,
          hmono, hprefix, hkeys, hown, hpeer⟩ :=
        sampledSend_preserves h.coherent h.control.valid h.control.partyA h.control.partyB
          h.control.parA h.par hrem (g.nA + 1) out hout
      exact ⟨h.control.sendAUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
        hc, hp.trans h.par, hi.trans h.initial, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩
    · cases u
      change CoupledStep _ _ ((oracleSendB (scheme rkem hDet ecEk ecCt leak) ()).run g) _
      rw [oracleSendB_run_eq]
      refine coupledStep_map (sampledSend_marginal h.coherent h.control.valid
        h.control.partyB h.control.partyA h.control.parB h.par hrem) ?_
      intro out s' hout
      obtain ⟨hc, hp, hi, hr, key?, msg, epoch, st, rfl, hv, hback, hpar,
          hmono, hprefix, hkeys, hown, hpeer⟩ :=
        sampledSend_preserves h.coherent h.control.valid h.control.partyB h.control.partyA
          h.control.parB h.par hrem (g.nB + 1) out hout
      exact ⟨h.control.sendBUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
        hc, hp.trans h.par, hi.trans h.initial, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩
    · cases ht
    · cases ht
  · rw [ite_eq_right ht]
    let query := (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run g
    refine ⟨(fun z => (z, s)) <$> query, ?_, ?_, ?_⟩
    · simp [query]
    · rw [bind_map_left]
      exact EvalDistEq.bind_const query (completeHistory rkem s)
    · intro z hz
      rw [support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hc := ControlInv.nonSend rkem hDet ecEk ecCt leak h.control hEk hCt t
        (Bool.eq_false_iff.mpr ht) w hw
      exact { h with control := hc }

end oppRkemCKA
