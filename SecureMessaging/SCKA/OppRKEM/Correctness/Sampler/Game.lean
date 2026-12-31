/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Send
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Game

/-!
# Coupling the correctness game to the RKEM chain

## Definitions

* The invariant `SamplerGameInv` relates a correctness game state to a coherent sampler
  state with at least one round available per remaining send.
* A game state satisfies the predicate `GameInv` if some sampler state satisfies this
  invariant for a send budget of one.
* The predicate `CoupledStep` asserts that a query result and a new sampler state can be
  sampled jointly to satisfy a given postcondition while preserving the distributions of
  the query result and the completed RKEM chain.

## Results

Assume deterministic decapsulation and correct erasure codes.

* Every query within the send budget admits a coupling that preserves `SamplerGameInv`.
  Only send queries decrease the budget, each by one (`samplerGame_step`).
* Under `SamplerGameInv`, agreement in every recorded round implies that the game's
  correctness flag is `true` (`SamplerGameInv.correct`).
* Every reachable game state satisfies `GameInv` (`simulateQ_gameInv`).
-/

@[expose] public section

open OracleSpec OracleComp SCKAScheme sckaCorrectnessSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- State space of the Opp-RKEM-CKA correctness game. -/
abbrev CorrectnessState (Par EK DK CT K Sym : Type) :=
  GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)

/-- Invariant relating game state `g` and sampler state `s` for the remaining send budget. -/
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
  /-- Each remaining adversarial send has an available canonical round. -/
  allowance : budget ≤ s.remaining

/-- Initialization establishes the joint invariant with the entire send allowance. -/
theorem samplerGameInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ) :
    SamplerGameInv rkem hDet ik ecEk ecCt
      (initGameState (initA ik) (initB ik))
      (initialSamplerState ik.1 ik.2 q) q := by
  refine ⟨?_, initialSamplerState_coherent ik.1 ik.2 q, rfl, le_rfl⟩
  rw [initialSamplerState_transcript]
  exact controlInv_initial rkem hDet ik ecEk ecCt

/-- If the recorded keys agree in every round, all correctness checks have passed. -/
theorem SamplerGameInv.correct [DecidableEq K]
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {g : CorrectnessState Par EK DK CT K Sym}
    {s : SamplerState Par EK DK CT K} {b : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt g s b) (hbad : s.bad = false) :
    g.correct = true :=
  h.control.correct (s.transcript_agrees_iff.mpr hbad)

/-- Setting both the send budget and the remaining round count to `r` preserves the invariant. -/
theorem SamplerGameInv.withRemaining
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {g : CorrectnessState Par EK DK CT K Sym}
    {s : SamplerState Par EK DK CT K} {b : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt g s b) (r : ℕ) :
    SamplerGameInv rkem hDet ik ecEk ecCt g { s with remaining := r } r :=
  ⟨h.control, ⟨h.coherent.role, h.coherent.peer⟩, h.par, le_rfl⟩

/-- Game state `g` and some sampler state satisfy `SamplerGameInv` for one remaining send. -/
def GameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (g : CorrectnessState Par EK DK CT K Sym) : Prop :=
  ∃ s, SamplerGameInv rkem hDet ik ecEk ecCt g s 1

/-- The result of `query` and a new sampler state admit a coupling that satisfies `post`
on every outcome and preserves the distribution of the chain completed from `s`. -/
def CoupledStep (rkem : RKEMScheme ProbComp Par EK DK CT K) {α : Type}
    (s : SamplerState Par EK DK CT K) (query : ProbComp α)
    (post : α → SamplerState Par EK DK CT K → Prop) : Prop :=
  ∃ joint : ProbComp (α × SamplerState Par EK DK CT K),
    (Prod.fst <$> joint =ᵈ query) ∧
    ((joint >>= fun z => completeHistory rkem z.2) =ᵈ completeHistory rkem s) ∧
    ∀ z ∈ support joint, post z.1 z.2

/-- Every possible result of a coupled query comes with a sampler state satisfying `post`. -/
theorem CoupledStep.exists_post {rkem : RKEMScheme ProbComp Par EK DK CT K} {α : Type}
    {s : SamplerState Par EK DK CT K} {query : ProbComp α}
    {post : α → SamplerState Par EK DK CT K → Prop}
    (h : CoupledStep rkem s query post) {a : α} (ha : a ∈ support query) : ∃ s', post a s' := by
  obtain ⟨joint, hm, -, hpost⟩ := h
  rw [← support_eq_of_evalDistEq hm, support_map] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  exact ⟨z.2, hpost z hz⟩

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
  · exact controlInv_oracleRecvA hEk hCt leak n s h w hw
  · exact controlInv_oracleRecvB hEk hCt leak n s h w hw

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
      obtain ⟨hc, hp, hr, key?, msg, epoch, st, rfl, hv, hback, hpar,
          hmono, hprefix, hkeys, hown, hpeer⟩ :=
        sampledSend_preserves h.coherent h.control.valid h.control.partyA h.control.partyB
          h.control.parA h.par hrem (g.nA + 1) out hout
      exact ⟨h.control.sendAUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
        hc, hp.trans h.par, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩
    · cases u
      change CoupledStep _ _ ((oracleSendB (scheme rkem hDet ecEk ecCt leak) ()).run g) _
      rw [oracleSendB_run_eq]
      refine coupledStep_map (sampledSend_marginal h.coherent h.control.valid
        h.control.partyB h.control.partyA h.control.parB h.par hrem) ?_
      intro out s' hout
      obtain ⟨hc, hp, hr, key?, msg, epoch, st, rfl, hv, hback, hpar,
          hmono, hprefix, hkeys, hown, hpeer⟩ :=
        sampledSend_preserves h.coherent h.control.valid h.control.partyB h.control.partyA
          h.control.parB h.par hrem (g.nB + 1) out hout
      exact ⟨h.control.sendBUpdate hv hback hpar hmono hprefix hkeys hown hpeer,
        hc, hp.trans h.par, (Nat.sub_le_sub_right h.allowance 1).trans hr⟩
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

/-- Every query of the correctness game preserves the game invariant. This control result
does not assume RKEM key agreement. -/
theorem gameInv_preserved (ik : InitKey Par EK DK)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) :
    QueryImpl.PreservesInv (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  intro t g ⟨s, h⟩ z hz
  obtain ⟨s', h'⟩ := (samplerGame_step rkem hDet ecEk ecCt leak hEk hCt t h
    (Or.inr Nat.one_pos)).exists_post hz
  exact ⟨_, h'.withRemaining 1⟩

/-- Every state reached by an adversary satisfies the game invariant. -/
theorem simulateQ_gameInv (ik : InitKey Par EK DK)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (adv : SCKACorrectnessAdversary (Message Sym))
    (z : Bool × CorrectnessState Par EK DK CT K Sym)
    (hz : z ∈ support ((simulateQ (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run
      (initGameState (initA ik) (initB ik)))) :
    GameInv rkem hDet ik ecEk ecCt z.2 :=
  simulateQ_run_preservesInv _ _ (gameInv_preserved rkem hDet ecEk ecCt leak ik hEk hCt)
    adv _ ⟨_, samplerGameInv_initial rkem hDet ik ecEk ecCt 1⟩ z hz

end oppRkemCKA
