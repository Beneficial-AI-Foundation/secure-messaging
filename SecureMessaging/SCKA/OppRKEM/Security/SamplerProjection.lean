/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler

/-!
# Forgetting the bounded sampler's coins

Each primitive query, after projecting both its response and successor state, has exactly the
correctness sampler's computation. The projection retains the parameter, pending pairs,
completed rounds, and remaining allowance. It therefore transports the existing control
invariants without identifying a revealed-coin program with a program that never sees coins.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Erase all primitive coins while retaining the partial chain and pending pairs. -/
def SamplerState.forget (s : SamplerState Par EK DK CT K RKey REnc) :
    oppRkemCKA.SamplerState Par EK DK CT K :=
  ⟨s.par, s.initial, s.history.map ChainRoundRleak.toChainRound, s.role, s.peer,
    s.remaining, s.current.map Prod.fst, s.next.map Prod.fst⟩

/-- Erasing coins commutes with advancing the completed-round prefix. -/
@[simp] theorem SamplerState.forget_advance (s : SamplerState Par EK DK CT K RKey REnc)
    (round : ChainRoundRleak EK DK CT K RKey REnc) :
    (s.advance round).forget = s.forget.advance round.toChainRound := by
  simp [advance, forget, oppRkemCKA.SamplerState.advance]

/-- Forget the primitive coins in the response to a sampler query. -/
def forgetAnswer (t : SamplerQuery) :
    (samplerSpec EK DK CT K RKey REnc).Range t → (oppRkemCKA.samplerSpec EK DK CT K).Range t :=
  match t with
  | .position => id
  | .current => Prod.fst
  | .next => Option.map Prod.fst
  | .encaps => Option.map Prod.fst

/-- Forgetting fresh-generation coins recovers the ordinary pending-pair sampler. -/
@[simp] theorem pendingFresh_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (role : ChainRole) (par : Par)
    (pending : Option ((EK × DK) × leak.KeygenRand)) :
    Prod.fst <$> pendingFresh leak role par pending =
      oppRkemCKA.pendingFresh rkem role par (pending.map Prod.fst) := by
  cases pending <;> simp [pendingFresh, oppRkemCKA.pendingFresh]

/-- Erasing coins from a round with a previously sampled fresh pair recovers its ordinary
complete-round computation, with the same receiving pair and parameter. -/
@[simp] theorem roundWithFresh_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (role : ChainRole) (par : Par) (peer : EK × DK)
    (fresh : (EK × DK) × leak.KeygenRand) :
    ChainRoundRleak.toChainRound <$> roundWithFresh leak role par peer fresh =
      oppRkemCKA.roundWithFresh rkem role par peer fresh.1 := by
  cases role with
  | A =>
    simp only [roundWithFresh, oppRkemCKA.roundWithFresh]
    rw [← leak.rencA_fst par peer.1 fresh.1.2]
    simp [map_eq_bind_pure_comp, bind_assoc]
  | B =>
    simp only [roundWithFresh, oppRkemCKA.roundWithFresh]
    rw [← leak.rencB_fst par peer.1 fresh.1.2]
    simp [map_eq_bind_pure_comp, bind_assoc]

/-- Every coin-retaining primitive query projects to the ordinary sampler, jointly in its
answer and next state. -/
theorem samplerImpl_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (t : SamplerQuery)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (forgetAnswer t z.1, z.2.forget)) <$> (samplerImpl leak t).run s =
      (oppRkemCKA.samplerImpl rkem t).run s.forget := by
  cases t with
  | position => simp [samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
      forgetAnswer, SamplerState.forget]
  | current =>
    simp only [samplerImpl, oppRkemCKA.samplerImpl, StateT.run, SamplerState.forget]
    rw [← pendingFresh_forget leak s.role s.par s.current]
    simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer]
  | next =>
    by_cases h : s.remaining = 0
    · simp [samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h,
        forgetAnswer, SamplerState.forget]
    · simp only [samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
        SamplerState.forget, h, ↓reduceIte]
      rw [← pendingFresh_forget leak s.role.other s.par s.next]
      simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer]
  | encaps =>
    by_cases h : s.remaining = 0
    · simp [samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h,
        forgetAnswer, SamplerState.forget]
    · cases hf : s.current with
      | none => simp [samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h, hf,
          forgetAnswer, SamplerState.forget]
      | some fresh =>
        simp only [samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
          SamplerState.forget, h, ↓reduceIte, hf, Option.map_some]
        rw [← roundWithFresh_forget leak s.role s.par s.peer fresh]
        simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer,
          SamplerState.advance, oppRkemCKA.SamplerState.advance]

/-- Every possible coin-retaining primitive step projects to a possible ordinary step. -/
theorem samplerImpl_forget_support {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (t : SamplerQuery)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (z : (samplerSpec EK DK CT K leak.KeygenRand leak.EncRand).Range t ×
      SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hz : z ∈ support ((samplerImpl leak t).run s)) :
    (forgetAnswer t z.1, z.2.forget) ∈
      support ((oppRkemCKA.samplerImpl rkem t).run s.forget) := by
  rw [← samplerImpl_forget leak t s, support_map]
  exact Set.mem_image_of_mem _ hz

/-- Forget coins in a primitive response and retain ambient uniform responses. -/
def forgetFullAnswer (t : (oppRkemCKA.samplerFullSpec EK DK CT K).Domain) :
    (samplerFullSpec EK DK CT K RKey REnc).Range t →
      (oppRkemCKA.samplerFullSpec EK DK CT K).Range t :=
  match t with
  | .inl _ => id
  | .inr t => forgetAnswer t

/-- Implement the ordinary sampler interface by requesting and discarding primitive coins. -/
def forgetImpl : QueryImpl (oppRkemCKA.samplerFullSpec EK DK CT K)
    (OracleComp (samplerFullSpec EK DK CT K RKey REnc)) := fun t =>
  forgetFullAnswer t <$> (samplerFullSpec EK DK CT K RKey REnc).query t

/-- Each lifted query projects jointly to the ordinary sampler. -/
theorem forgetImpl_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (t : (oppRkemCKA.samplerFullSpec EK DK CT K).Domain)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (forgetImpl t)).run s =
        (oppRkemCKA.samplerFullImpl rkem t).run s.forget := by
  simp only [forgetImpl, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
  cases t with
  | inl n => simp [samplerFullImpl, oppRkemCKA.samplerFullImpl, forgetFullAnswer,
      StateT.run, map_eq_bind_pure_comp]
  | inr t => exact samplerImpl_forget leak t s

/-- A program using the ordinary interface has exactly its original joint answer/state
computation when its implementation samples coins and then forgets them. -/
theorem simulateQ_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) {α : Type}
    (oa : OracleComp (oppRkemCKA.samplerFullSpec EK DK CT K) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (simulateQ forgetImpl oa)).run s =
        (simulateQ (oppRkemCKA.samplerFullImpl rkem) oa).run s.forget := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      _ = (do
        let z ← (simulateQ (samplerFullImpl leak) (forgetImpl t)).run s
        (simulateQ (oppRkemCKA.samplerFullImpl rkem) (oa z.1)).run z.2.forget) := by
          apply bind_congr
          intro z
          exact ih z.1 z.2
      _ = _ := by
        rw [← forgetImpl_run leak t s]
        simp

/-- Lifting the indexed fresh request only adds coins that are immediately forgotten. -/
theorem requestFresh_forget (e : ℕ) :
    simulateQ (forgetImpl (RKey := RKey) (REnc := REnc))
      (oppRkemCKA.requestFresh (EK := EK) (DK := DK) (CT := CT) (K := K) e) =
        Option.map Prod.fst <$> requestFresh e := by
  simp only [oppRkemCKA.requestFresh, requestFresh, simulateQ_bind, simulateQ_spec_query,
    forgetImpl, forgetFullAnswer, forgetAnswer, id_map, map_bind]
  apply bind_congr
  intro n
  by_cases h : e = n + 1 <;> by_cases hnext : e = n + 2 <;>
    simp [h, hnext, simulateQ_pure, forgetImpl, forgetFullAnswer, forgetAnswer,
      map_eq_bind_pure_comp]

/-- Lifting the indexed encapsulation request discards the returned encapsulation coins. -/
theorem requestEncaps_forget (e : ℕ) :
    simulateQ (forgetImpl (RKey := RKey) (REnc := REnc))
      (oppRkemCKA.requestEncaps (EK := EK) (DK := DK) (CT := CT) (K := K) e) =
        Option.map Prod.fst <$> requestEncaps e := by
  simp only [oppRkemCKA.requestEncaps, requestEncaps, simulateQ_bind, simulateQ_spec_query,
    forgetImpl, forgetFullAnswer, forgetAnswer, id_map, map_bind]
  apply bind_congr
  intro n
  split <;> simp [simulateQ_pure,
    forgetImpl, forgetFullAnswer, forgetAnswer]

end oppRkemCKA.rleakSampler
