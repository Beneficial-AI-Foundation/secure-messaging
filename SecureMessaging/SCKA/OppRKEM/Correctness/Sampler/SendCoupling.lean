/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Send
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Facts
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Coherence
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.SendInvariant

/-!
# Concrete primitive distributions in the sampled send

Sampler coherence and the protocol invariant identify the sender, receiving pair and fresh
secret used by an indexed encapsulation. Its visible marginal is the ordinary RKEM output.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- At an enabled encapsulation, the indexed request has exactly the ordinary primitive's
visible output distribution. -/
theorem requestEncaps_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0)
    (hcan : canEncaps st = true) (ek : EK) (dk : DK)
    (hek : st.res.ekPeer st.res.resEpoch = some ek)
    (hdk : st.req.dk.lookup (st.res.resEpoch + 1) = some dk) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
      some <$> role.encaps rkem st.par ek dk := by
  obtain ⟨hrole, fresh, hcurrent, hek', hdk'⟩ :=
    h.canEncaps_sampler_inputs hcoh hvalid hcan
  have he := h.canEncaps_epoch hcan
  have heN : st.res.resEpoch.toNat = s.history.length + 1 := by omega
  have hekeq : ek = s.peer.1 := Option.some.inj (hek.symm.trans hek')
  have hdkeq : dk = fresh.2 := Option.some.inj (hdk.symm.trans hdk')
  rw [heN, requestEncaps_run_current rkem s fresh hrem hcurrent]
  have hm := roundWithFresh_encaps_marginal rkem s.role s.par s.peer fresh
  have hs := EvalDistEq.map hm some
  cases role <;>
    simpa [map_eq_bind_pure_comp, bind_assoc, hpar, hekeq, hdkeq, ← hrole,
      Role.chainRole, Role.encaps] using hs

/-- The full encapsulation and emission stage has the ordinary send-stage marginal under the
protocol and sampler invariants. -/
theorem sampledFinish_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (sampledFinish ecEk ecCt st)).run s =ᵈ
      ordinaryFinish role rkem ecEk ecCt st :=
  sampledFinish_marginal role rkem (samplerImpl rkem) ecEk ecCt st s
    (fun ek dk hc hek hdk => requestEncaps_marginal_of_inv hcoh hvalid h hpar hrem hc ek dk hek hdk)

/-- Indexed sampling has exactly the ordinary send distribution when the sampler and both
protocol states represent the same valid transcript and a round remains available. -/
theorem sampledSend_marginal
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (sampledSend ecEk ecCt st)).run s =ᵈ
      send role rkem ecEk ecCt st := by
  have finishFresh : ∀ (fresh : EK × DK) (u : SamplerState Par EK DK CT K),
      fresh ∈ support (role.keygen rkem st.par) → canAdvance st = true →
      u.Coherent → u.par = s.par → u.remaining = s.remaining →
      u.transcript = s.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh →
      Prod.fst <$> (simulateQ (samplerImpl rkem)
        (sampledFinish ecEk ecCt (installFresh st fresh))).run u =ᵈ
        ordinaryFinish role rkem ecEk ecCt (installFresh st fresh) := by
    intro fresh u hsample hc hu hup hur hut
    obtain ⟨hV, hF, _⟩ := fresh_supported hvalid h hpeer hpar hc fresh hsample
    rw [← hut] at hV hF
    exact sampledFinish_marginal_of_inv hu hV hF
      (hpar.trans (hup.trans hspar).symm) (by rw [hur]; exact hrem)
  have finishOld := sampledFinish_marginal_of_inv hcoh hvalid h
    (hpar.trans hspar.symm) hrem
  by_cases hc : canAdvance st = true
  · rcases h.canAdvance_sampler_route hcoh hpeer hc with
      ⟨he, hrole, hcurrent⟩ | ⟨he, hrole, hnext⟩
    · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
        ecEk ecCt st s (fun fresh => { s with current := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 1 := by omega
        rw [heNat, requestFresh_run_current rkem s, hcurrent]
        simp only [pendingFresh, role.keygen_eq_chainFresh rkem s.role hrole,
          hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with current := some fresh } hsample hc
          (hcoh.current fresh) rfl rfl
        rw [s.transcript_current fresh]
        congr 1
        omega
      · exact fun _ => finishOld
    · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
        ecEk ecCt st s (fun fresh => { s with next := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 2 := by omega
        rw [heNat, requestFresh_run_next rkem s hrem, hnext]
        simp only [pendingFresh, role.keygen_eq_chainFresh rkem s.role.other hrole,
          hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with next := some fresh } hsample hc
          (hcoh.next fresh) rfl rfl
        rw [s.transcript_next fresh]
        congr 1
        omega
      · exact fun _ => finishOld
  · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
      ecEk ecCt st s (fun _ => s)
    · exact fun hcan => (hc hcan).elim
    · exact fun hcan => (hc hcan).elim
    · exact fun _ => finishOld

end oppRkemCKA
