/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerFacts
public import SecureMessaging.SCKA.OppRKEM.Correctness.SamplerSend

/-!
# Indexed sends retaining primitive coins

A send requests at most one fresh pair and one encapsulation. Its returned coins belong to
those requests. Erasing the returned coins and the sampler's coins gives the existing sampled
send jointly with its successor sampler state.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- A successful send with the fresh-generation and encapsulation coins retained. -/
abbrev SendOutput (Par EK DK CT K Sym RKey REnc : Type) :=
  Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)

/-- Attach the primitive coins to a successful emission. -/
def emitWithCoins (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (key : Option (ℕ × K)) (st : State Par EK DK CT Sym)
    (keyCoins : Option RKey) (encCoins : Option REnc) : SendOutput Par EK DK CT K Sym RKey REnc :=
  (emitSend ecEk ecCt key st).map fun (key, msg, epoch, st) =>
    (key, msg, epoch, st, ⟨keyCoins, encCoins⟩)

/-- Erasing emission coins recovers the ordinary emission. -/
@[simp] theorem emitWithCoins_forget (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (key : Option (ℕ × K)) (st : State Par EK DK CT Sym)
    (keyCoins : Option RKey) (encCoins : Option REnc) :
    eraseSendRand (emitWithCoins ecEk ecCt key st keyCoins encCoins) =
      emitSend ecEk ecCt key st := by
  simp only [emitWithCoins, eraseSendRand, Option.map_map]
  exact congrFun Option.map_id _

/-- Emit after installing an encapsulation, retaining its coins and any generation coins. -/
def emitEncapsulation (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (keyCoins : Option RKey) (enc : (CT × K × DK) × REnc) :
    SendOutput Par EK DK CT K Sym RKey REnc :=
  emitWithCoins ecEk ecCt (some (st.res.resEpoch.toNat, enc.1.2.1))
    (installEncaps st enc.1.1 enc.1.2.2) keyCoins (some enc.2)

/-- Encapsulation and message emission using the indexed sampler. -/
def sampledFinish (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (keyCoins : Option RKey) :
    OracleComp (samplerFullSpec EK DK CT K RKey REnc)
      (SendOutput Par EK DK CT K Sym RKey REnc) := do
  if canEncaps st then
    let some _ := st.res.ekPeer st.res.resEpoch | return none
    let some _ := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← requestEncaps st.res.resEpoch.toNat
    return enc.bind (emitEncapsulation ecEk ecCt st keyCoins)
  else
    return emitWithCoins ecEk ecCt none st keyCoins none

/-- A complete indexed send, with the coins of its fresh generation and encapsulation. -/
def sampledSend (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    OracleComp (samplerFullSpec EK DK CT K RKey REnc)
      (SendOutput Par EK DK CT K Sym RKey REnc) := do
  if canAdvance st then
    let fresh ← requestFresh (st.res.resEpoch + 2).toNat
    match fresh with
    | none => pure none
    | some fresh => sampledFinish ecEk ecCt (installFresh st fresh.1) (some fresh.2)
  else sampledFinish ecEk ecCt st none

/-- The final send stages commute with forgetting primitive coins. -/
theorem sampledFinish_forget (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (coins : Option RKey) :
    eraseSendRand <$> sampledFinish (K := K) (REnc := REnc) ecEk ecCt st coins =
      simulateQ forgetImpl (oppRkemCKA.sampledFinish ecEk ecCt st) := by
  unfold sampledFinish oppRkemCKA.sampledFinish
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true]
    cases hek : st.res.ekPeer st.res.resEpoch <;>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) <;>
      simp only [simulateQ_pure, map_pure]
    all_goals try rfl
    rw [simulateQ_bind, requestEncaps_forget]
    simp only [map_bind, bind_map_left]
    apply bind_congr
    intro enc
    cases enc <;> simp [simulateQ_pure, emitEncapsulation, oppRkemCKA.emitEncapsulation]
    rfl
  · simp [hc, simulateQ_pure]

/-- Erasing a complete indexed send's returned coins is the lifted ordinary indexed send. -/
theorem sampledSend_forget (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) :
    eraseSendRand <$> sampledSend (K := K) (RKey := RKey) (REnc := REnc) ecEk ecCt st =
      simulateQ forgetImpl (oppRkemCKA.sampledSend ecEk ecCt st) := by
  rw [oppRkemCKA.sampledSend_staged]
  unfold sampledSend
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, map_bind]
    rw [requestFresh_forget, bind_map_left]
    apply bind_congr
    intro fresh
    cases fresh <;> simp [simulateQ_pure, sampledFinish_forget, eraseSendRand]
  · simp only [hc]
    exact sampledFinish_forget ecEk ecCt st none

/-- The send response and successor sampler project jointly to the correctness sampler. -/
theorem sampledSend_run_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (eraseSendRand z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt st)).run s =
        (simulateQ (oppRkemCKA.samplerFullImpl rkem)
          (oppRkemCKA.sampledSend ecEk ecCt st)).run s.forget := by
  rw [← simulateQ_forget leak (oppRkemCKA.sampledSend ecEk ecCt st) s,
    ← sampledSend_forget ecEk ecCt st]
  simp [simulateQ_map, StateT.run_map, Functor.map_map]

end oppRkemCKA.rleakSampler
