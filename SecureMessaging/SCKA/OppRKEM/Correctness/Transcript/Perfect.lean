/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript
public import SecureMessaging.RKEM.Correctness.Perfect

/-!
# Key agreement in a valid Opp-RKEM transcript

Assume the RKEM agreement and distribution errors are zero. B starts with a
directly generated updated pair.
Induction on the epoch shows that every receiver pair in the transcript could have
been generated directly at the same public parameter. Thus every recorded round
satisfies the one-round agreement guarantee.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
  {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {T : Transcript EK DK CT K}

/-- A encapsulates at odd epochs and B at even epochs. -/
private def sender (e : ℤ) : ChainRole := if e % 2 = 1 then .A else .B

/-- Each recorded encapsulation, together with its deterministic decapsulation, is a
possible RKEM round for the receiver pair recorded at the same epoch. -/
private theorem Transcript.Valid.round_mem (hvalid : T.Valid rkem hDet ik)
    {e : ℤ} {round : ChainRound EK DK CT K} (henc : (T e).enc = some round) :
    ∃ peer, T.updatedPair e = some peer ∧
      round ∈ support (chainRound rkem (sender e) ik.1 peer) := by
  obtain ⟨peer, hpeer, hsupp, hdec⟩ := hvalid.enc_inputs e round henc
  have hepos := hvalid.enc_pos e round henc
  have hfresh := hvalid.fresh_mem (e + 1) round.fresh (by omega) (hvalid.enc_fresh e round henc)
  refine ⟨peer, hpeer, ?_⟩
  have he : (e + 1) % 2 = 0 ↔ e % 2 = 1 := by omega
  by_cases hp : e % 2 = 1
  all_goals
    simp only [he, hp, ite_true, ite_false, Role.keygen, Role.encaps, Role.decaps]
      at hfresh hsupp hdec
    simp only [sender, hp, ite_true, ite_false, chainRound, chainFresh, hDet.rdecA_eq,
      hDet.rdecB_eq, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    refine ⟨round.fresh, hfresh, (round.ciphertext, round.senderKey, round.updated.2), hsupp, ?_⟩
    simp only [hdec]

variable [DecidableEq K]

/-- Every recorded receiver pair at a positive epoch is a possible output of the
receiver's updated-key generator at the initial public parameter. -/
private theorem Transcript.Valid.updatedPair_mem_of_perfect (hvalid : T.Valid rkem hDet ik)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hpar : ik.1 ∈ support rkem.rsetup) (hinit : ik.2 ∈ support (rkem.rkeygenBUpdated ik.1))
    {e : ℤ} {keys : EK × DK} (he : 1 ≤ e) (hkeys : T.updatedPair e = some keys) :
    keys ∈ support (chainUpdated rkem (sender e).other ik.1) := by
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
      have hrole : (sender (e + 1)).other = sender e := by
        unfold sender
        split_ifs <;> first | rfl | omega
      rw [hrole]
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

end oppRkemCKA
