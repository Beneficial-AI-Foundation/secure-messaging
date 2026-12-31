/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler

/-!
# Projection to the correctness sampler

`SamplerState.forget` discards the coins in a security sampler state. The query
implementation `forgetImpl` also discards them in each reply.

For any adaptive program of the correctness sampler, the joint distribution of its
result and final state is preserved by this projection (`simulateQ_forget`).
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}
  {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)

/-- Erase all primitive coins while retaining the partial chain and pending pairs. -/
def SamplerState.forget (s : SamplerState Par EK DK CT K RKey REnc) :
    oppRkemCKA.SamplerState Par EK DK CT K :=
  ⟨s.par, s.initial, s.history.map ChainRoundRleak.toChainRound, s.role, s.peer,
    s.remaining, s.current.map Prod.fst, s.next.map Prod.fst⟩

/-- Appending a round commutes with erasing its coins. -/
@[simp] private theorem SamplerState.forget_advance (s : SamplerState Par EK DK CT K RKey REnc)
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
@[simp] private theorem pendingFresh_forget (role : Role) (par : Par)
    (pending : Option ((EK × DK) × leak.KeygenRand)) :
    Prod.fst <$> pendingFresh leak role par pending =
      oppRkemCKA.pendingFresh rkem role par (pending.map Prod.fst) := by
  cases pending <;> simp [pendingFresh, oppRkemCKA.pendingFresh]

/-- Erasing coins from both the reply and the new state gives the correctness sampler's query. -/
private theorem samplerImpl_forget (t : SamplerQuery)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (forgetAnswer t z.1, z.2.forget)) <$> (samplerImpl leak t).run s =
      (oppRkemCKA.samplerImpl rkem t).run s.forget := by
  cases t with
  | position => simp [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
      forgetAnswer, SamplerState.forget]
  | current =>
    simp only [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
      SamplerState.forget]
    rw [← pendingFresh_forget leak s.role s.par s.current]
    simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer]
  | next =>
    by_cases h : s.remaining = 0
    · simp [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h,
        forgetAnswer, SamplerState.forget]
    · simp only [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
        SamplerState.forget, h, ↓reduceIte]
      rw [← pendingFresh_forget leak s.role.peer s.par s.next]
      simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer]
  | encaps =>
    by_cases h : s.remaining = 0
    · simp [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h,
        forgetAnswer, SamplerState.forget]
    · cases hf : s.current with
      | none => simp [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run, h, hf,
          forgetAnswer, SamplerState.forget]
      | some fresh =>
        simp only [QueryImpl.mk_apply, samplerImpl, oppRkemCKA.samplerImpl, StateT.run,
          SamplerState.forget, h, ↓reduceIte, hf, Option.map_some]
        rw [← roundWithFreshRleak_forget leak s.role s.par s.peer fresh]
        simp [map_eq_bind_pure_comp, bind_assoc, forgetAnswer,
          SamplerState.advance, oppRkemCKA.SamplerState.advance]

/-- Implement the ordinary sampler interface by requesting and discarding primitive coins. -/
def forgetImpl : QueryImpl (oppRkemCKA.samplerSpec EK DK CT K)
    (OracleComp (samplerFullSpec EK DK CT K RKey REnc)) :=
  .mk fun t => forgetAnswer t <$> (samplerFullSpec EK DK CT K RKey REnc).query (.inr t)

/-- Erasing the remaining coins after a query recovers the correctness sampler. -/
private theorem forgetImpl_run (t : (oppRkemCKA.samplerSpec EK DK CT K).Domain)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (forgetImpl t)).run s =
        (oppRkemCKA.samplerImpl rkem t).run s.forget := by
  simp only [forgetImpl, QueryImpl.mk_apply, simulateQ_map, simulateQ_spec_query, StateT.run_map,
    Functor.map_map]
  exact samplerImpl_forget leak t s

/-- After any adaptive sequence of queries through `forgetImpl`, erasing the remaining
coins gives the same output and final state as the correctness sampler. -/
theorem simulateQ_forget {α : Type}
    (oa : OracleComp (oppRkemCKA.samplerSpec EK DK CT K) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (simulateQ forgetImpl oa)).run s =
        (simulateQ (oppRkemCKA.samplerImpl rkem) oa).run s.forget := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      _ = (do
        let z ← (simulateQ (samplerFullImpl leak) (forgetImpl t)).run s
        (simulateQ (oppRkemCKA.samplerImpl rkem) (oa z.1)).run z.2.forget) := by
          apply bind_congr
          intro z
          exact ih z.1 z.2
      _ = _ := by
        rw [← forgetImpl_run leak t s]
        simp

/-- A fresh-pair request through `forgetImpl` discards the key generation coins. -/
theorem requestFresh_forget (e : ℕ) :
    simulateQ (forgetImpl (RKey := RKey) (REnc := REnc))
      (oppRkemCKA.requestFresh (EK := EK) (DK := DK) (CT := CT) (K := K) e) =
        Option.map Prod.fst <$> requestFresh e := by
  simp only [oppRkemCKA.requestFresh, requestFresh, simulateQ_bind, simulateQ_spec_query,
    forgetImpl, forgetAnswer, id_map, map_bind]
  apply bind_congr
  intro n
  by_cases h : e = n + 1 <;> by_cases hnext : e = n + 2 <;>
    simp [h, hnext, simulateQ_pure, map_eq_bind_pure_comp]

/-- An encapsulation request through `forgetImpl` discards the encapsulation coins. -/
theorem requestEncaps_forget (e : ℕ) :
    simulateQ (forgetImpl (RKey := RKey) (REnc := REnc))
      (oppRkemCKA.requestEncaps (EK := EK) (DK := DK) (CT := CT) (K := K) e) =
        Option.map Prod.fst <$> requestEncaps e := by
  simp only [oppRkemCKA.requestEncaps, requestEncaps, simulateQ_bind, simulateQ_spec_query,
    forgetImpl, forgetAnswer, id_map, map_bind]
  apply bind_congr
  intro n
  split <;> simp [simulateQ_pure]

end oppRkemCKA.rleakSampler
