/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Execution
public import SecureMessaging.SCKA.OppRKEM.Security.SamplerCompletion

/-!
# Full-security replay on a pre-sampled RKEM chain

Sample `q` complete alternating rounds with all primitive coins and one fresh lookahead pair.
Running the security adversary with indexed reads from that tape has the same output law as
the actual SCKA game when at most `q` ordinary and leaking sends occur. Both games sample the
parameter and bootstrap updated pair. Replay retains the original corruption replies and
leaked coins; exposure conflicts are refused before any tape read.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The full security program over indexed primitive requests, returning its final protocol
state together with the adversary's answer. -/
def securityProgram {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (ik : InitKey Par EK DK) :
    OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (Bool × ProtocolGameState Par EK DK CT K Sym) :=
  (simulateQ (sampledSecurityImpl leak hDet ecEk ecCt b) adv).run
    (initGameState (initialState .A ik) (initialState .B ik))

/-- Interpreting the indexed security program is the same computation as running the joint
security sampler game, after the product states are reassociated. -/
theorem sampledSecurityExecution_eq_program {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) :
    sampledSecurityExecution leak hDet ecEk ecCt b adv q =
      (fun w => (w.1.1, (w.1.2, w.2))) <$> (do
        let s ← initialSampler leak q
        (simulateQ (samplerFullImpl leak)
          (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial))).run s) := by
  rw [sampledSecurityExecution, initialSampler_eq_initKeyGen]
  simp only [bind_assoc, pure_bind, map_bind]
  apply bind_congr
  intro ik
  rw [securityProgram, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map, samplerGameImpl, initialSamplerState, Prod.mk.eta, id_map']

/-- Execute the indexed security program using a pre-sampled chain and one lookahead pair. -/
def replaySecurityExecution {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) :
    ProbComp (Bool × ProtocolGameState Par EK DK CT K Sym) := do
  let tape ← chainTapeRleak leak .A q
  (simulateQ completedSamplerFullImpl
    (securityProgram leak hDet ecEk ecCt b adv (tape.par, tape.initial))).run'
      (completedFromTape tape q)

/-- Pre-sampling the entire chain preserves the adversary's answer and the final protocol
state jointly, even when oracle scheduling depends on previously revealed primitive coins. -/
theorem replaySecurityExecution_eq_sampled {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) :
    replaySecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      (fun w => (w.1, w.2.1)) <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q := by
  rw [sampledSecurityExecution_eq_program]
  simp only [Functor.map_map, map_bind]
  calc
    _ = (do
      let c ← initialSampler leak q >>= completeSampler leak
      (simulateQ completedSamplerFullImpl
        (securityProgram leak hDet ecEk ecCt b adv (c.1.par, c.1.initial))).run' c) := by
          rw [initialCompletion_eq_chain]
          simp [replaySecurityExecution, completedFromTape, initialSamplerState]
    _ = (do
      let s ← initialSampler leak q
      let c ← completeSampler leak s
      (simulateQ completedSamplerFullImpl
        (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial))).run' c) := by
          simp [completeSampler, bind_assoc]
    _ =ᵈ _ := by
      refine EvalDistEq.bind_right _ fun s => ?_
      exact samplerFull_run'_completion leak
        (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial)) s

/-- The adversary's output from replay on the full chain. -/
def replaySecurityExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) : ProbComp Bool :=
  Prod.fst <$> replaySecurityExecution leak hDet ecEk ecCt b adv q

/-- Every security adversary making at most `q` ordinary and leaking sends has exactly its
actual fixed-bit output distribution when replayed on a pre-sampled chain of `q` rounds. -/
theorem replaySecurityExp_eq_actual {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    replaySecurityExp leak hDet ecEk ecCt b adv q =ᵈ
      securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  have h := EvalDistEq.map
    (replaySecurityExecution_eq_sampled leak hDet ecEk ecCt b adv q) Prod.fst
  simp only [Functor.map_map] at h
  exact h.trans (sampledSecurityExecution_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)

end oppRkemCKA.rleakSampler
