/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SendCoupling

/-!
# The leaking-send distribution under the protocol invariant

The projected sampler transcript determines the role and primitive inputs. Generation coins
are retained with their pair, and encapsulation coins are retained with the full output state.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type}

/-- At an enabled encapsulation, the indexed response has the ordinary primitive distribution,
including its encapsulation coins. -/
theorem requestEncaps_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand}
    {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0)
    (hcan : canEncaps st = true) (ek : EK) (dk : DK)
    (hek : st.res.ekPeer st.res.resEpoch = some ek)
    (hdk : st.req.dk.lookup (st.res.resEpoch + 1) = some dk) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
      some <$> encaps role leak st.par ek dk := by
  obtain ⟨hrole, fresh, hcurrent, hek', hdk'⟩ :=
    h.canEncaps_sampler_inputs hcoh hvalid hcan
  have he := h.canEncaps_epoch hcan
  simp only [SamplerState.forget, List.length_map] at he hrole hek' hcurrent
  have heN : st.res.resEpoch.toNat = s.history.length + 1 := by omega
  have hekeq : ek = s.peer.1 := Option.some.inj (hek.symm.trans hek')
  have hdkeq : dk = fresh.2 := Option.some.inj (hdk.symm.trans hdk')
  cases hcur : s.current with
  | none => simp [hcur] at hcurrent
  | some pair =>
    have hp : pair.1 = fresh := by simpa only [hcur, Option.map_some,
      Option.some.injEq] using hcurrent
    rw [heN, requestEncaps_run_current leak s pair hrem hcur]
    have hm := roundWithFresh_encaps_marginal leak s.role s.par s.peer pair
    have hs := EvalDistEq.map hm some
    cases role <;>
      simpa [map_eq_bind_pure_comp, bind_assoc, hpar, hekeq, hdkeq, ← hrole,
        Role.chainRole, encaps, hp] using hs

/-- The final send stages have the ordinary leaking-send marginal under the joint invariant. -/
theorem sampledFinish_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand}
    {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0) (coins : Option leak.KeygenRand) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (sampledFinish ecEk ecCt st coins)).run s =ᵈ
      ordinaryFinish role leak ecEk ecCt st coins :=
  sampledFinish_marginal role leak (samplerFullImpl leak) ecEk ecCt st coins s
    (fun ek dk hc hek hdk =>
      requestEncaps_marginal_of_inv leak hcoh hvalid h hpar hrem hc ek dk hek hdk)

/-- An indexed send has exactly the construction's leaking-send distribution whenever its
sampler and both protocol states describe the same valid transcript and a round remains. -/
theorem sampledSend_marginal
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand}
    {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.forget.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (sampledSend ecEk ecCt st)).run s =ᵈ
      sendRleak role leak ecEk ecCt st := by
  have finishFresh : ∀ (fresh : (EK × DK) × leak.KeygenRand)
      (u : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand),
      fresh ∈ support (chainFreshRleak leak role.chainRole st.par) → canAdvance st = true →
      u.forget.Coherent → u.par = s.par → u.remaining = s.remaining →
      u.forget.transcript = s.forget.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh.1 →
      Prod.fst <$> (simulateQ (samplerFullImpl leak)
        (sampledFinish ecEk ecCt (installFresh st fresh.1) (some fresh.2))).run u =ᵈ
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2) := by
    intro fresh u hsample hc hu hup hur hut
    have hsample' : fresh.1 ∈ support (role.keygen rkem st.par) := by
      have hmem : fresh.1 ∈ support
          (Prod.fst <$> chainFreshRleak leak role.chainRole st.par) := by
        rw [support_map]
        exact Set.mem_image_of_mem _ hsample
      cases role <;> simpa [Role.chainRole, chainFresh, Role.keygen] using hmem
    obtain ⟨hV, hF, _⟩ := fresh_supported hvalid h hpeer hpar hc fresh.1 hsample'
    rw [← hut] at hV hF
    exact sampledFinish_marginal_of_inv leak hu hV hF
      (hpar.trans (hup.trans hspar).symm) (by rw [hur]; exact hrem) (some fresh.2)
  have finishOld := sampledFinish_marginal_of_inv leak hcoh hvalid h
    (hpar.trans hspar.symm) hrem none
  by_cases hc : canAdvance st = true
  · rcases h.canAdvance_sampler_route hcoh hpeer hc with
      ⟨he, hrole, hcurrent⟩ | ⟨he, hrole, hnext⟩
    · simp only [SamplerState.forget, List.length_map, Option.map_eq_none_iff]
        at he hrole hcurrent
      apply sampledSend_marginal_of_callbacks role leak (samplerFullImpl leak)
        ecEk ecCt st s (fun fresh => { s with current := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 1 := by omega
        rw [heNat, requestFresh_run_current leak s, hcurrent]
        simp only [pendingFresh, hrole, hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with current := some fresh } hsample hc
          (hcoh.current fresh.1) rfl rfl
        change ({ s.forget with current := some fresh.1 }).transcript = _
        rw [s.forget.transcript_current fresh.1]
        congr 1
        simp only [SamplerState.forget, List.length_map]
        omega
      · exact fun _ => finishOld
    · simp only [SamplerState.forget, List.length_map, Option.map_eq_none_iff]
        at he hrole hnext
      apply sampledSend_marginal_of_callbacks role leak (samplerFullImpl leak)
        ecEk ecCt st s (fun fresh => { s with next := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 2 := by omega
        rw [heNat, requestFresh_run_next leak s hrem, hnext]
        simp only [pendingFresh, hrole, hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with next := some fresh } hsample hc
          (hcoh.next fresh.1) rfl rfl
        change ({ s.forget with next := some fresh.1 }).transcript = _
        rw [s.forget.transcript_next fresh.1]
        congr 1
        simp only [SamplerState.forget, List.length_map]
        omega
      · exact fun _ => finishOld
  · apply sampledSend_marginal_of_callbacks role leak (samplerFullImpl leak)
      ecEk ecCt st s (fun _ => s)
    · exact fun hcan => (hc hcan).elim
    · exact fun hcan => (hc hcan).elim
    · exact fun _ => finishOld

end oppRkemCKA.rleakSampler
