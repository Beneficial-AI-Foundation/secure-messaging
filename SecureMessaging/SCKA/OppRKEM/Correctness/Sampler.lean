/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Correctness.Chain
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Sampling RKEM rounds as messages arrive

After `n` encapsulations, the next encapsulation must be for epoch `n + 1`. Its sender and
the sender of epoch `n + 2` may already have generated their fresh pairs. The sampler
keeps one slot per pair and records each round when the sender encapsulates.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- Complete one RKEM round using a fresh pair that has already been sampled. -/
def roundWithFresh (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : ChainRole) (par : Par) (peer fresh : EK × DK) : ProbComp (ChainRound EK DK CT K) := do
  let (ct, key, dk) ← match role with
    | .A => rkem.rencA par peer.1 fresh.2
    | .B => rkem.rencB par peer.1 fresh.2
  let (key', ek) ← match role with
    | .A => rkem.rdecB par peer.2 ct fresh.1
    | .B => rkem.rdecA par peer.2 ct fresh.1
  pure ⟨fresh, ct, key, key', (ek, dk)⟩

/-- The canonical round samples its fresh pair before using it. -/
theorem chainRound_eq_roundWithFresh (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : ChainRole) (par : Par) (peer : EK × DK) :
    chainRound rkem role par peer =
      (chainFresh rkem role par >>= roundWithFresh rkem role par peer) := rfl

/-- Reuse an existing fresh pair, or sample it if it has not yet been generated. -/
def pendingFresh (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : ChainRole) (par : Par) (pending : Option (EK × DK)) : ProbComp (EK × DK) :=
  match pending with
  | none => chainFresh rkem role par
  | some fresh => pure fresh

/-- A partial chain with two pending fresh pairs and a bound on its remaining rounds. -/
structure SamplerState (Par EK DK CT K : Type) where
  /-- Public parameter. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Completed round records. -/
  history : List (ChainRound EK DK CT K)
  /-- Sender of the next complete round. -/
  role : ChainRole
  /-- Updated receiver pair for the next complete round. -/
  peer : EK × DK
  /-- Number of complete rounds still available. -/
  remaining : ℕ
  /-- Next sender's fresh pair, if already sampled. -/
  current : Option (EK × DK)
  /-- Following sender's fresh pair, if already sampled. -/
  next : Option (EK × DK)

/-- Advance the partial chain after completing its next round. -/
def SamplerState.advance (s : SamplerState Par EK DK CT K) (round : ChainRound EK DK CT K) :
    SamplerState Par EK DK CT K :=
  { s with
    history := s.history ++ [round]
    role := s.role.other
    peer := round.updated
    remaining := s.remaining - 1
    current := s.next
    next := none }

/-- Empty online sampler with `q` complete rounds available. -/
def initialSamplerState (par : Par) (peer : EK × DK) (q : ℕ) : SamplerState Par EK DK CT K :=
  ⟨par, peer, [], .A, peer, q, none, none⟩

/-- Whether an online sampler's completed history contains a disagreement. -/
def SamplerState.bad [DecidableEq K] (s : SamplerState Par EK DK CT K) : Bool :=
  s.history.any ChainRound.bad

/-- Request the number of completed rounds, either pending key pair, or an encapsulation. -/
inductive SamplerQuery where
  | position
  | current
  | next
  | encaps

/-- Responses from the bounded primitive sampler. -/
abbrev samplerSpec (EK DK CT K : Type) : OracleSpec SamplerQuery
  | .position => ℕ
  | .current => EK × DK
  | .next => Option (EK × DK)
  | .encaps => Option (CT × K × DK)

/-- Online sampling with two fresh-pair slots and sequential complete rounds. -/
@[simps]
def samplerImpl (rkem : RKEMScheme ProbComp Par EK DK CT K) :
    QueryImpl (samplerSpec EK DK CT K) (StateT (SamplerState Par EK DK CT K) ProbComp) :=
  .mk fun
  | .position => fun s => pure (s.history.length, s)
  | .current => fun s => do
      let fresh ← pendingFresh rkem s.role s.par s.current
      pure (fresh, { s with current := some fresh })
  | .next => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let fresh ← pendingFresh rkem s.role.other s.par s.next
      pure (some fresh, { s with next := some fresh })
  | .encaps => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let some fresh := s.current | pure (none, s)
      let round ← roundWithFresh rkem s.role s.par s.peer fresh
      pure (some (round.ciphertext, round.senderKey, round.updated.2), s.advance round)

/-- Read the fresh pair for encapsulation epoch `e`, when it is the next or following round. -/
def requestFresh (e : ℕ) : OracleComp (samplerSpec EK DK CT K) (Option (EK × DK)) := do
  let n : ℕ ← (samplerSpec EK DK CT K).query .position
  if e = n + 1 then
    let fresh ← (samplerSpec EK DK CT K).query .current
    pure (some fresh)
  else if e = n + 2 then
    (samplerSpec EK DK CT K).query .next
  else
    pure none

/-- Read the encapsulation for epoch `e`, provided it is the next complete round. -/
def requestEncaps (e : ℕ) : OracleComp (samplerSpec EK DK CT K) (Option (CT × K × DK)) := do
  let n : ℕ ← (samplerSpec EK DK CT K).query .position
  if e = n + 1 then (samplerSpec EK DK CT K).query .encaps else pure none

end oppRkemCKA
