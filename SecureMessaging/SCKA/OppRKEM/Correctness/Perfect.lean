/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Game

/-!
# Perfect correctness of Opp-RKEM-CKA

Assume the RKEM agreement and distribution errors are zero. B starts with a directly
generated updated pair. Induction on the epoch shows that every receiver pair in a valid
transcript could have been generated directly at the same public parameter, so every
recorded round has matching keys (`Transcript.Valid.agrees_of_perfect`).

The game invariant then implies correctness for every adversary, without a bound on the
number of sends (`correctness_of_perfectRKEM`). Without any RKEM correctness assumption,
no send is refused at a reachable state (`sends_never_rejected`).
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

/-! ## Key agreement in a valid transcript -/

section Transcript

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
  {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}

/-- Each recorded encapsulation, together with its deterministic decapsulation, is a
possible RKEM round for the receiver pair recorded at the same epoch. -/
private theorem Transcript.Valid.round_mem (hvalid : T.Valid rkem hDet ik)
    {e : ℤ} {round : ChainRound EK DK CT K} (henc : (T e).enc = some round) :
    ∃ peer, T.updatedPair e = some peer ∧
      round ∈ support (chainRound rkem (responder e) ik.1 peer) := by
  obtain ⟨peer, hpeer, hsupp, hdec⟩ := hvalid.enc_inputs e round henc
  have hepos := hvalid.enc_pos e round henc
  have hfresh := hvalid.fresh_mem (e + 1) round.fresh (by omega) (hvalid.enc_fresh e round henc)
  rw [responder_succ, Role.peer_peer] at hfresh
  simp only [chainRound, roundWithFresh, Role.decapsM_eq _ rkem hDet, pure_bind,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  exact ⟨peer, hpeer, round.fresh, hfresh,
    (round.ciphertext, round.senderKey, round.updated.2), hsupp, by simp only [hdec]⟩

variable [DecidableEq K]

/-- Every recorded receiver pair at a positive epoch is a possible output of the
receiver's updated-key generator at the initial public parameter. -/
private theorem Transcript.Valid.updatedPair_mem_of_perfect (hvalid : T.Valid rkem hDet ik)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hpar : ik.1 ∈ support rkem.rsetup) (hinit : ik.2 ∈ support (rkem.rkeygenBUpdated ik.1))
    {e : ℤ} {keys : EK × DK} (he : 1 ≤ e) (hkeys : T.updatedPair e = some keys) :
    keys ∈ support ((responder e).peer.keygenUpdated rkem ik.1) := by
  induction e, he using Int.leInduction generalizing keys with
  | base =>
      have heq : ik.2 = keys := by simpa [Transcript.updatedPair, hvalid.bootstrap] using hkeys
      rw [← heq]
      exact hinit
  | succ e he ih =>
      have hne : e + 1 ≠ 1 := by omega
      simp only [Transcript.updatedPair, hne, ite_false, add_sub_cancel_right,
        Option.map_eq_some_iff] at hkeys
      obtain ⟨round, henc, rfl⟩ := hkeys
      obtain ⟨peer, hpeer, hround⟩ := hvalid.round_mem henc
      rw [responder_succ, Role.peer_peer]
      exact (chainRound_correct_of_perfect rkem hcorr _ hpar (ih hpeer) hround).2

/-- Under perfect RKEM correctness, every valid transcript from a possible initialization
has matching sender and receiver keys. -/
theorem Transcript.Valid.agrees_of_perfect (hvalid : T.Valid rkem hDet ik)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hik : ik ∈ support (initKeyGen rkem)) : T.Agrees := by
  have hinit : ik.1 ∈ support rkem.rsetup ∧ ik.2 ∈ support (rkem.rkeygenBUpdated ik.1) := by
    rcases ik with ⟨par, ek, dk⟩
    simpa [initKeyGen, and_comm] using hik
  intro e round henc
  obtain ⟨peer, hpeer, hround⟩ := hvalid.round_mem henc
  have he := hvalid.enc_pos e round henc
  have hp := hvalid.updatedPair_mem_of_perfect hcorr hinit.1 hinit.2 (by omega) hpeer
  exact (chainRound_correct_of_perfect rkem hcorr _ hinit.1 hp hround).1

end Transcript

/-! ## The correctness game -/

section Game

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Assume deterministic decapsulation, correct erasure codes, and zero RKEM agreement and
distribution errors. Then the Opp-RKEM-CKA correctness experiment succeeds with
probability one for every adversary. -/
theorem correctness_of_perfectRKEM
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym)) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] = 1 := by
  rw [correctnessExp_eq_bind_map]
  refine prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
  rw [mem_support_bind_iff] at hresult
  obtain ⟨ik, hik, hrun⟩ := hresult
  rw [support_map] at hrun
  obtain ⟨z, hz, rfl⟩ := hrun
  obtain ⟨s, h⟩ := simulateQ_gameInv rkem hDet ecEk ecCt leak ik hEk hCt adv z hz
  exact h.control.correct (h.control.valid.agrees_of_perfect hcorr hik)

/-- Neither party refuses a send at a reachable state. The claim is separate from the
correctness flag, since the correctness game permits refused sends. -/
theorem sends_never_rejected
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (z : Bool × SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym))
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run
      (SCKAScheme.initGameState (initA ik) (initB ik)))) :
    none ∉ support (sendA rkem ecEk ecCt z.2.stA) ∧
      none ∉ support (sendB rkem ecEk ecCt z.2.stB) := by
  obtain ⟨s, h⟩ := simulateQ_gameInv rkem hDet ecEk ecCt leak ik hEk hCt adv z hz
  have hrem : s.remaining ≠ 0 := Nat.pos_iff_ne_zero.mp h.allowance
  exact ⟨send_ne_none h.coherent h.control.valid h.control.partyA h.control.partyB
      h.control.parA h.par hrem,
    send_ne_none h.coherent h.control.valid h.control.partyB h.control.partyA
      h.control.parB h.par hrem⟩

end Game

end oppRkemCKA
