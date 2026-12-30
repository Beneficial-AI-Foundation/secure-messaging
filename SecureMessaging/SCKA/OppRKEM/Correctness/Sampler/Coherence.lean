/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Control

/-!
# Coherence of sampler roles and protocol inputs

The sampler's next role and updated receiver pair agree with its completed-round prefix.
Together with the protocol invariant, this identifies the exact keys used by encapsulation.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Advancing one additional round changes the sender to its peer. -/
theorem chainRole_advance_succ (role : ChainRole) (n : ℕ) :
    role.advance (n + 1) = (role.advance n).other := by
  induction n generalizing role with
  | zero => rfl
  | succ n ih => simpa only [ChainRole.advance] using ih role.other

/-- The canonical sender at round `n + 1` is determined by the round's parity. -/
theorem Role.chainRole_eq_advance_iff (role : Role) (n : ℕ) :
    role.chainRole = ChainRole.A.advance n ↔ (n + 1 : ℤ) % 2 = role.resParity := by
  induction n generalizing role with
  | zero => cases role <;> simp [Role.chainRole, ChainRole.advance, Role.resParity]
  | succ n ih =>
    rw [chainRole_advance_succ]
    have hs : role.chainRole = (ChainRole.A.advance n).other ↔
        role.peer.chainRole = ChainRole.A.advance n := by
      cases role <;> cases ChainRole.A.advance n <;>
        simp [Role.chainRole, Role.peer, ChainRole.other]
    rw [hs, ih role.peer, Role.peer_resParity]
    cases role <;> simp only [Role.reqParity, Role.resParity] <;> omega

/-- The sampler's cached next-role and receiver pair match its completed prefix. -/
structure SamplerState.Coherent (s : SamplerState Par EK DK CT K) : Prop where
  /-- A sends the first round and roles alternate thereafter. -/
  role : s.role = ChainRole.A.advance s.history.length
  /-- The next receiving pair is the initial pair or the preceding round's updated pair. -/
  peer : s.transcript.updatedPair ((s.history.length : ℤ) + 1) = some s.peer

/-- The initial sampler has the bootstrap pair and A as its first sender. -/
theorem initialSamplerState_coherent (par : Par) (peer : EK × DK) (q : ℕ) :
    (initialSamplerState (CT := CT) (K := K) par peer q).Coherent := by
  constructor
  · rfl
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
  · change s.role.other = ChainRole.A.advance (s.history ++ [round]).length
    simp only [List.length_append, List.length_singleton, chainRole_advance_succ, h.role]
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
    role.chainRole = s.role ∧ ∃ fresh, s.current = some fresh ∧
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
  · rw [hcoh.role, role.chainRole_eq_advance_iff]
    rw [← he]
    exact h.res_parity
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
      role.chainRole = s.role ∧ s.current = none) ∨
    (st.res.resEpoch + 2 = (s.history.length : ℤ) + 2 ∧
      role.chainRole = s.role.other ∧ s.next = none) := by
  have hr := h.res_parity
  obtain ⟨he | he, _⟩ := h.canAdvance_epoch hpeer hcan
  · refine Or.inl ⟨he, ?_, h.canAdvance_current_empty hpeer hcan he⟩
    rw [hcoh.role, role.chainRole_eq_advance_iff]
    omega
  · refine Or.inr ⟨he, ?_, h.canAdvance_next_empty hpeer hcan he⟩
    rw [hcoh.role, ← chainRole_advance_succ, role.chainRole_eq_advance_iff]
    omega

/-- Protocol and canonical fresh-key generation coincide for equal sender roles. -/
theorem Role.keygen_eq_chainFresh (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (sender : ChainRole)
    (h : role.chainRole = sender) : role.keygen rkem = chainFresh rkem sender := by
  subst sender
  cases role <;> rfl

end oppRkemCKA
