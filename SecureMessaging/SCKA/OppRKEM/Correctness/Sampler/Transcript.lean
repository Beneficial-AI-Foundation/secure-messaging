/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendSteps

/-!
# The RKEM sampler's transcript

## Definitions

* Let `s` be a sampler state after `n` RKEM rounds. Its transcript `s.transcript` is a table
  indexed by epoch. It records B's initial key pair, the completed rounds and any fresh pairs
  already sampled for rounds `n + 1` and `n + 2`.
* The coherence predicate `s.Coherent` requires the next sender in `s` to be the responder
  of epoch `n + 1` and the receiver's key pair to match the transcript for that epoch.

## Results

Assume the sampler state `s` is coherent after `n` rounds and both parties satisfy
`PartyInv` for its valid transcript.

* If a party can advance, its fresh pair goes into an empty slot for round `n + 1` or `n + 2`
  (`PartyInv.canAdvance_sampler_route`).
* If a party can encapsulate, it is the sender for round `n + 1`. Its inputs are the receiver's
  encapsulation key and its own fresh decapsulation key for that round
  (`PartyInv.canEncaps_sampler_inputs`).
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- The protocol transcript indexed by epoch, computed from the sampler state `s`. -/
def SamplerState.transcript (s : SamplerState Par EK DK CT K) : Transcript EK DK CT K :=
  fun e =>
    { keypair :=
        if e = 1 then some s.initial
        else if e = (s.history.length : ℤ) + 2 then s.current
        else if e = (s.history.length : ℤ) + 3 then s.next
        else if 1 < e then (s.history[(e - 2).toNat]?).map ChainRound.fresh else none
      enc := if 0 < e then s.history[e.toNat - 1]? else none }

/-- The empty initial sampler represents exactly the bootstrap transcript. -/
theorem initialSamplerState_transcript (par : Par) (peer : EK × DK) (q : ℕ) :
    (initialSamplerState (CT := CT) (K := K) par peer q).transcript =
      Transcript.initial peer := by
  funext e
  simp [SamplerState.transcript, initialSamplerState, Transcript.initial]

/-- Caching the next sender's pair inserts it at the next receiving epoch. -/
theorem SamplerState.transcript_current (s : SamplerState Par EK DK CT K)
    (fresh : EK × DK) :
    ({ s with current := some fresh } : SamplerState Par EK DK CT K).transcript =
      s.transcript.setKeypair ((s.history.length : ℤ) + 2) fresh := by
  funext e
  by_cases he : e = (s.history.length : ℤ) + 2
  · subst e
    simp [SamplerState.transcript, Transcript.setKeypair,
      show (s.history.length : ℤ) + 2 ≠ 1 by omega]
  · simp [SamplerState.transcript, Transcript.setKeypair, he]

/-- Caching the following sender's pair inserts it one receiving epoch further ahead. -/
theorem SamplerState.transcript_next (s : SamplerState Par EK DK CT K)
    (fresh : EK × DK) :
    ({ s with next := some fresh } : SamplerState Par EK DK CT K).transcript =
      s.transcript.setKeypair ((s.history.length : ℤ) + 3) fresh := by
  funext e
  by_cases he : e = (s.history.length : ℤ) + 3
  · subst e
    simp [SamplerState.transcript, Transcript.setKeypair,
      show (s.history.length : ℤ) + 3 ≠ 1 by omega]
  · simp [SamplerState.transcript, Transcript.setKeypair, he]

/-- Completing the next round records its encapsulation and retains every sampled pair. -/
theorem SamplerState.transcript_advance (s : SamplerState Par EK DK CT K)
    (round : ChainRound EK DK CT K) (hfresh : s.current = some round.fresh) :
    (s.advance round).transcript =
      s.transcript.setEnc ((s.history.length : ℤ) + 1) round := by
  funext e
  apply congrArg₂ EpochTranscript.mk
  · change (if e = 1 then some s.initial
      else if e = ((s.history ++ [round]).length : ℤ) + 2 then s.next
      else if e = ((s.history ++ [round]).length : ℤ) + 3 then none
      else if 1 < e then ((s.history ++ [round])[(e - 2).toNat]?).map ChainRound.fresh
      else none) = (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).keypair
    have hr : (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).keypair =
        (s.transcript e).keypair := by
      by_cases he : e = (s.history.length : ℤ) + 1 <;>
        simp [Transcript.setEnc, he]
    rw [hr]
    simp only [SamplerState.transcript, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one,
      show (s.history.length : ℤ) + 1 + 2 = s.history.length + 3 by omega,
      show (s.history.length : ℤ) + 1 + 3 = s.history.length + 4 by omega]
    by_cases h1 : e = 1
    · simp [h1]
    by_cases h2 : e = (s.history.length : ℤ) + 2
    · subst e
      simp [h1, hfresh, show 1 < (s.history.length : ℤ) + 2 by omega]
    by_cases h3 : e = (s.history.length : ℤ) + 3
    · simp [h3]
    by_cases h4 : e = (s.history.length : ℤ) + 4
    · subst e
      simp [h1, h2, h3, show 1 < (s.history.length : ℤ) + 4 by omega,
        List.getElem?_eq_none (show s.history.length ≤
          ((s.history.length : ℤ) + 4 - 2).toNat by omega)]
    simp only [h1, h2, h3, h4, ite_false]
    split_ifs with he
    · by_cases hlt : (e - 2).toNat < s.history.length
      · rw [List.getElem?_append, ite_eq_left hlt]
      · have hlarge : s.history.length + 1 ≤ (e - 2).toNat := by omega
        rw [List.getElem?_eq_none (by simpa using hlarge),
          List.getElem?_eq_none (by omega)]
    · rfl
  · change (if 0 < e then (s.history ++ [round])[e.toNat - 1]? else none) =
      (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).enc
    by_cases he : e = (s.history.length : ℤ) + 1
    · subst e
      simp [Transcript.setEnc, show 0 < (s.history.length : ℤ) + 1 by omega]
    · simp only [Transcript.setEnc, Function.update_of_ne he, SamplerState.transcript]
      split_ifs with hpos
      · by_cases hlt : e.toNat - 1 < s.history.length
        · rw [List.getElem?_append, ite_eq_left hlt]
        · have hlarge : s.history.length + 1 ≤ e.toNat - 1 := by omega
          rw [List.getElem?_eq_none (by simpa using hlarge),
            List.getElem?_eq_none (by omega)]
      · rfl

/-- Every recorded sampler round lies at a positive epoch within the completed prefix. -/
theorem SamplerState.transcript_enc_some_iff (s : SamplerState Par EK DK CT K) (e : ℤ) :
    (s.transcript e).enc.isSome = true ↔ 0 < e ∧ e ≤ s.history.length := by
  simp only [SamplerState.transcript]
  split_ifs with he
  · by_cases hle : e ≤ s.history.length
    · have hi : e.toNat - 1 < s.history.length := by omega
      simp [List.getElem?_eq_getElem hi, he, hle]
    · have hi : s.history.length ≤ e.toNat - 1 := by omega
      simp [List.getElem?_eq_none hi, he, hle]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- Agreement of the represented transcript is equivalent to absence of a bad history round. -/
theorem SamplerState.transcript_agrees_iff [DecidableEq K]
    (s : SamplerState Par EK DK CT K) : s.transcript.Agrees ↔ s.bad = false := by
  constructor
  · intro h
    rw [SamplerState.bad, List.any_eq_false]
    intro round hr
    obtain ⟨i, hi, hround⟩ := List.mem_iff_getElem.mp hr
    have he : (s.transcript ((i : ℤ) + 1)).enc = some round := by
      simpa [SamplerState.transcript, show 0 < (i : ℤ) + 1 by omega,
        show ((i : ℤ) + 1).toNat - 1 = i by omega, List.getElem?_eq_getElem hi] using
        congrArg some hround
    simp [ChainRound.bad, h _ round he]
  · intro h e round he
    have hmem : round ∈ s.history := by
      simp only [SamplerState.transcript] at he
      split_ifs at he with hepos
      · exact List.mem_of_getElem? he
    rw [SamplerState.bad, List.any_eq_false] at h
    simpa [ChainRound.bad] using h round hmem

/-! ## Routing protocol operations to the sampler -/

variable {Sym : Type}

/-- An enabled encapsulation is exactly the next unrecorded canonical round. -/
theorem PartyInv.canEncaps_epoch
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hcan : canEncaps st = true) : st.res.resEpoch = (s.history.length : ℤ) + 1 := by
  obtain ⟨hpos, hempty⟩ := canEncaps_current h hcan
  have hnot : ¬st.res.resEpoch ≤ s.history.length := by
    intro he
    have hh := (s.transcript_enc_some_iff st.res.resEpoch).mpr ⟨hpos, he⟩
    simp [hempty] at hh
  have hpred := ((canEncaps_iff st).mp hcan).2.2.2
  have hprev : st.res.resEpoch - 1 ≤ s.history.length := by
    by_cases hp : 0 < st.res.resEpoch - 1
    · have hpar : (st.res.resEpoch - 1) % 2 = reqParity role := by
        have hr := h.res_parity
        parity_omega role
      exact ((s.transcript_enc_some_iff _).mp (h.ctRec_req_enc _ hpred hp hpar)).2
    · omega
  omega

/-- Fresh generation prepares the next or following canonical round and fills an empty slot. -/
theorem PartyInv.canAdvance_epoch
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true) :
    (st.res.resEpoch + 2 = (s.history.length : ℤ) + 1 ∨
      st.res.resEpoch + 2 = (s.history.length : ℤ) + 2) ∧
      (s.transcript (st.res.resEpoch + 2 + 1)).keypair = none := by
  have hg := (canAdvance_iff st).mp hcan
  have hr := h.res_parity
  have hl := h.res_lower
  have hlow : st.res.resEpoch ≤ s.history.length := by
    by_cases hp : 0 < st.res.resEpoch
    · have hm := h.ctRec_res_peer _ hg.2.1 hr
      have he := hpeer.ctRec_req_enc _ hm hp (by simpa using hr)
      exact ((s.transcript_enc_some_iff _).mp he).2
    · omega
  have hpar : (st.res.resEpoch + 2) % 2 = resParity role := by omega
  have hemp := h.enc_future (st.res.resEpoch + 2) hpar (by omega)
  have hhigh : s.history.length < st.res.resEpoch + 2 := by
    by_contra hn
    have he := (s.transcript_enc_some_iff (st.res.resEpoch + 2)).mpr
      ⟨by omega, by omega⟩
    simp [hemp] at he
  refine ⟨by omega, ?_⟩
  apply h.keypair_future _ _ (by omega)
  parity_omega role

/-- The next-round branch of fresh generation has an empty current sampler slot. -/
theorem PartyInv.canAdvance_current_empty
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true)
    (he : st.res.resEpoch + 2 = (s.history.length : ℤ) + 1) : s.current = none := by
  have hemp := (h.canAdvance_epoch hpeer hcan).2
  have he' : st.res.resEpoch + 2 + 1 = (s.history.length : ℤ) + 2 := by omega
  simpa [SamplerState.transcript, he',
    show (s.history.length : ℤ) + 2 ≠ 1 by omega] using hemp

/-- The following-round branch of fresh generation has an empty lookahead sampler slot. -/
theorem PartyInv.canAdvance_next_empty
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true)
    (he : st.res.resEpoch + 2 = (s.history.length : ℤ) + 2) : s.next = none := by
  have hemp := (h.canAdvance_epoch hpeer hcan).2
  have he' : st.res.resEpoch + 2 + 1 = (s.history.length : ℤ) + 3 := by omega
  simpa [SamplerState.transcript, he',
    show (s.history.length : ℤ) + 3 ≠ 1 by omega,
    show (s.history.length : ℤ) + 3 ≠ (s.history.length : ℤ) + 2 by omega] using hemp

/-! ## Coherence of the sampler's role and receiver pair -/

/-- Predicate requiring the next sender and the receiver's key pair in sampler state `s`
to agree with the completed rounds. -/
structure SamplerState.Coherent (s : SamplerState Par EK DK CT K) : Prop where
  /-- The next sender is the responder of the next epoch. -/
  role : s.role = responder ((s.history.length : ℤ) + 1)
  /-- The next receiving pair is the initial pair or the preceding round's updated pair. -/
  peer : s.transcript.updatedPair ((s.history.length : ℤ) + 1) = some s.peer

/-- The initial sampler has the bootstrap pair and A as its first sender. -/
theorem initialSamplerState_coherent (par : Par) (peer : EK × DK) (q : ℕ) :
    (initialSamplerState (CT := CT) (K := K) par peer q).Coherent := by
  constructor
  · simp [initialSamplerState, responder]
  · simp [initialSamplerState, Transcript.updatedPair, SamplerState.transcript]

/-- Sampling the current fresh pair preserves sampler coherence. -/
theorem SamplerState.Coherent.current {s : SamplerState Par EK DK CT K}
    (h : s.Coherent) (fresh : EK × DK) :
    ({ s with current := some fresh } : SamplerState Par EK DK CT K).Coherent := by
  refine ⟨h.role, ?_⟩
  change ({ s with current := some fresh } : SamplerState Par EK DK CT K).transcript.updatedPair
    ((s.history.length : ℤ) + 1) = some s.peer
  rw [s.transcript_current fresh, Transcript.setKeypair_updatedPair]
  · exact h.peer
  · omega

/-- Sampling the following fresh pair preserves sampler coherence. -/
theorem SamplerState.Coherent.next {s : SamplerState Par EK DK CT K}
    (h : s.Coherent) (fresh : EK × DK) :
    ({ s with next := some fresh } : SamplerState Par EK DK CT K).Coherent := by
  refine ⟨h.role, ?_⟩
  change ({ s with next := some fresh } : SamplerState Par EK DK CT K).transcript.updatedPair
    ((s.history.length : ℤ) + 1) = some s.peer
  rw [s.transcript_next fresh, Transcript.setKeypair_updatedPair]
  · exact h.peer
  · omega

/-- Completing a round advances the role and installs that round's updated receiver pair. -/
theorem SamplerState.Coherent.advance {s : SamplerState Par EK DK CT K}
    (h : s.Coherent) (round : ChainRound EK DK CT K)
    (hfresh : s.current = some round.fresh) : (s.advance round).Coherent := by
  constructor
  · change s.role.peer = responder (((s.history ++ [round]).length : ℤ) + 1)
    rw [h.role, ← responder_succ]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  · change (s.advance round).transcript.updatedPair
      (((s.history ++ [round]).length : ℤ) + 1) = some round.updated
    rw [s.transcript_advance round hfresh]
    have he : (((s.history ++ [round]).length : ℤ) + 1) = (s.history.length : ℤ) + 2 := by
      simp [add_assoc]
    rw [he]
    have hne : (s.history.length : ℤ) + 2 ≠ 1 := by omega
    simp [Transcript.updatedPair, hne, Transcript.setEnc,
      show (s.history.length : ℤ) + 2 - 1 = (s.history.length : ℤ) + 1 by omega]

/-- An enabled protocol encapsulation uses the sampler's next role and its exact cached inputs. -/
theorem PartyInv.canEncaps_sampler_inputs
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hcan : canEncaps st = true) :
    role = s.role ∧ ∃ fresh, s.current = some fresh ∧
      st.res.ekPeer st.res.resEpoch = some s.peer.1 ∧
      st.req.dk.lookup (st.res.resEpoch + 1) = some fresh.2 := by
  have he := h.canEncaps_epoch hcan
  obtain ⟨_, _, _, fresh, peerPair, hfresh, hpeer, hek, hdk⟩ :=
    canEncaps_facts hvalid h hcan
  have hpair : peerPair = s.peer := by
    rw [he] at hpeer
    exact Option.some.inj (hpeer.symm.trans hcoh.peer)
  subst peerPair
  refine ⟨?_, fresh, ?_, hek, hdk⟩
  · rw [hcoh.role, ← he]
    exact ((responder_eq_iff _ _).mpr h.res_parity).symm
  · have hn : (s.history.length : ℤ) + 1 + 1 = (s.history.length : ℤ) + 2 := by omega
    simpa [he, hn, SamplerState.transcript,
      show (s.history.length : ℤ) + 2 ≠ 1 by omega] using hfresh

/-- Fresh generation is routed to an empty current or following slot with its matching role. -/
theorem PartyInv.canAdvance_sampler_route
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hcan : canAdvance st = true) :
    (st.res.resEpoch + 2 = (s.history.length : ℤ) + 1 ∧
      role = s.role ∧ s.current = none) ∨
    (st.res.resEpoch + 2 = (s.history.length : ℤ) + 2 ∧
      role = s.role.peer ∧ s.next = none) := by
  have hr := h.res_parity
  obtain ⟨he | he, _⟩ := h.canAdvance_epoch hpeer hcan
  · refine Or.inl ⟨he, ?_, h.canAdvance_current_empty hpeer hcan he⟩
    rw [hcoh.role]
    exact ((responder_eq_iff _ _).mpr (by omega)).symm
  · refine Or.inr ⟨he, ?_, h.canAdvance_next_empty hpeer hcan he⟩
    rw [hcoh.role, ← responder_succ]
    exact ((responder_eq_iff _ _).mpr (by omega)).symm

end oppRkemCKA
