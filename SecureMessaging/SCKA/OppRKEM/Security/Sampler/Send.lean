/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler.Projection
public import SecureMessaging.SCKA.OppRKEM.Security.Basic
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Send

/-!
# Sampling sends with randomness leakage

`sampledSend` requests each fresh key pair and encapsulation by epoch. The reply
includes the coins of each requested algorithm.

* Discarding the coins from the reply and sampler state gives the correctness sampler's
  send (`sampledSend_run_forget`).
* `sampledSend_marginal` compares the reply, including the coins, with `sendRleak`.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- A leaking send returns `none` on refusal and includes the sampled coins on success. -/
abbrev SendOutput (Par EK DK CT K Sym RKey REnc : Type) :=
  Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym × SendRand RKey REnc)

section Send

variable (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Attach the primitive coins to a successful emission. -/
def emitWithCoins
    (key : Option (ℕ × K)) (st : State Par EK DK CT Sym)
    (keyCoins : Option RKey) (encCoins : Option REnc) : SendOutput Par EK DK CT K Sym RKey REnc :=
  (emitSend ecEk ecCt key st).map fun (key, msg, epoch, st) =>
    (key, msg, epoch, st, ⟨keyCoins, encCoins⟩)

/-- Erasing emission coins recovers the ordinary emission. -/
@[simp] private theorem emitWithCoins_forget (key : Option (ℕ × K)) (st : State Par EK DK CT Sym)
    (keyCoins : Option RKey) (encCoins : Option REnc) :
    eraseSendRand (emitWithCoins ecEk ecCt key st keyCoins encCoins) =
      emitSend ecEk ecCt key st := by
  simp only [emitWithCoins, eraseSendRand, Option.map_map]
  exact congrFun Option.map_id _

/-- Emit after installing an encapsulation, retaining its coins and any generation coins. -/
def emitEncapsulation
    (st : State Par EK DK CT Sym) (keyCoins : Option RKey) (enc : (CT × K × DK) × REnc) :
    SendOutput Par EK DK CT K Sym RKey REnc :=
  emitWithCoins ecEk ecCt (some (st.res.resEpoch.toNat, enc.1.2.1))
    (installEncaps st enc.1.1 enc.1.2.2) keyCoins (some enc.2)

/-- Encapsulation and message emission using the indexed sampler. -/
def sampledFinish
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

/-- Send using the sampler and return the coins of each RKEM operation performed. -/
def sampledSend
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
private theorem sampledFinish_forget (st : State Par EK DK CT Sym) (coins : Option RKey) :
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

/-- Erasing the returned coins gives the correctness sampler's send via `forgetImpl`. -/
private theorem sampledSend_forget (st : State Par EK DK CT Sym) :
    eraseSendRand <$> sampledSend (K := K) (RKey := RKey) (REnc := REnc) ecEk ecCt st =
      simulateQ forgetImpl (oppRkemCKA.sampledSend ecEk ecCt st) := by
  unfold sampledSend oppRkemCKA.sampledSend
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, map_bind]
    rw [requestFresh_forget, bind_map_left]
    apply bind_congr
    intro fresh
    cases fresh <;> simp [simulateQ_pure, sampledFinish_forget, eraseSendRand]
  · simp only [hc]
    exact sampledFinish_forget ecEk ecCt st none

end Send

/-- Erasing the coins from the reply and successor state recovers the correctness sampler's send. -/
theorem sampledSend_run_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (fun z => (eraseSendRand z.1, z.2.forget)) <$>
      (simulateQ (samplerFullImpl leak) (sampledSend ecEk ecCt st)).run s =
        (simulateQ (oppRkemCKA.samplerImpl rkem)
          (oppRkemCKA.sampledSend ecEk ecCt st)).run s.forget := by
  rw [← simulateQ_forget leak (oppRkemCKA.sampledSend ecEk ecCt st) s,
    ← sampledSend_forget ecEk ecCt st]
  simp [simulateQ_map, StateT.run_map, Functor.map_map]

/-! ## Indexed requests -/

variable {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)

/-- A request for the next round reuses the pair and coins in `s.current` or samples both. -/
private theorem requestFresh_run_current
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (simulateQ (samplerFullImpl leak) (requestFresh (s.history.length + 1))).run s = (do
      let fresh ← pendingFresh leak s.role s.par s.current
      pure (some fresh, { s with current := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [QueryImpl.mk_apply, samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run,
    Nat.add_right_cancel_iff, bind_pure_comp, simulateQ_ite, simulateQ_map,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pure_bind, ite_true]
  change StateT.run (StateT.map
    (σ := SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) (m := ProbComp)
    some (fun u => (fun fresh => (fresh, { u with current := some fresh })) <$>
      pendingFresh leak u.role u.par u.current)) s = _
  simp [StateT.map, StateT.run, map_eq_bind_pure_comp]

/-- If a round remains, a request for the following round reuses the pair and coins in
`s.next` or samples both. -/
private theorem requestFresh_run_next
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) (h : s.remaining ≠ 0) :
    (simulateQ (samplerFullImpl leak) (requestFresh (s.history.length + 2))).run s = (do
      let fresh ← pendingFresh leak s.role.peer s.par s.next
      pure (some fresh, { s with next := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [QueryImpl.mk_apply, samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run, h]

/-- If a round remains and `s.current` holds the sender's fresh pair and coins,
the encapsulation request completes that round. -/
private theorem requestEncaps_run_current
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (fresh : (EK × DK) × leak.KeygenRand)
    (h : s.remaining ≠ 0) (hfresh : s.current = some fresh) :
    (simulateQ (samplerFullImpl leak) (requestEncaps (s.history.length + 1))).run s = (do
      let round ← roundWithFreshRleak leak s.role s.par s.peer fresh
      pure (some ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand),
        s.advance round)) := by
  simp only [requestEncaps, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [QueryImpl.mk_apply, samplerFullImpl, samplerImpl, simulateQ_pure, StateT.run, h, hfresh]

/-- Forgetting the receiver's round record recovers the encapsulation computation with its coins. -/
private theorem roundWithFresh_encaps_marginal
    (role : Role) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand) :
    (fun round : ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand =>
      ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand)) <$>
        roundWithFreshRleak leak role par peer fresh =ᵈ
      role.encapsRleak leak par peer.1 fresh.1.2 := by
  simp only [roundWithFreshRleak, map_bind, map_pure]
  refine (EvalDistEq.bind_right _ fun enc => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  simp

/-! ## The distribution of a leaking send -/

section Distribution

variable (role : Role) (leak : rkem.RandLeak)

/-- The encapsulation and emission stages of the construction's leaking send. -/
def ordinaryFinish (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (keyCoins : Option leak.KeygenRand) :
    ProbComp (SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand) := do
  if canEncaps st then
    let some ek := st.res.ekPeer st.res.resEpoch | return none
    let some dk := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← role.encapsRleak leak st.par ek dk
    return emitEncapsulation ecEk ecCt st keyCoins enc
  else
    return emitWithCoins ecEk ecCt none st keyCoins none

/-- Separate the fresh-generation stage of the construction's leaking send. -/
private theorem sendRleak_staged
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    sendRleak role rkem leak ecEk ecCt st = (do
      if canAdvance st then
        let fresh ← role.keygenRleak leak st.par
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2)
      else ordinaryFinish role leak ecEk ecCt st none) := by
  obtain ⟨⟨tRes, ekPeer, ct, ich⟩, ⟨tReq, dk, ek, ch, upd⟩, ack, par⟩ := st
  simp only [sendRleak, canAdvance, ack_at, decide_eq_true_eq, Bool.and_eq_true,
    Option.isNone_iff_eq_none, EpochTable.getElem_fun, EpochTable.getElem_list,
    EpochTable.set_list_some, EpochTable.set_finset_true, EpochTable.set_finset_false]
  -- If the epoch advances, compare the continuations for each fresh key pair.
  split <;> try (apply bind_congr; intro keys)
  all_goals
    dsimp only [ordinaryFinish, canEncaps, emitEncapsulation, installEncaps, emitWithCoins,
      emitSend, installFresh, EpochTable.set_list_some, finishMessage, Option.pure_def,
      Option.bind_eq_bind]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, and_assoc,
      Option.bind_some, Option.map_some]
    repeat' first | rfl | split
    all_goals grind only [cases Option, = Option.map_some, = Option.map_none,
      = Option.bind_some, = Option.bind_none]

/-- Assume that when encapsulation is enabled and both input keys are present,
the reply has the distribution of `role.encapsRleak`, including the coins.
Then `sampledFinish` and `ordinaryFinish` have the same output distribution after
discarding the sampler state. -/
private theorem sampledFinish_marginal {S : Type}
    (impl : QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (coins : Option leak.KeygenRand) (s : S)
    (henc : ∀ ek dk, canEncaps st = true → st.res.ekPeer st.res.resEpoch = some ek →
      st.req.dk.lookup (st.res.resEpoch + 1) = some dk →
      Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
        some <$> role.encapsRleak leak st.par ek dk) :
    Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st coins)).run s =ᵈ
      ordinaryFinish role leak ecEk ecCt st coins := by
  unfold sampledFinish ordinaryFinish
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true]
    cases hek : st.res.ekPeer st.res.resEpoch with
    | none => simp [simulateQ_pure, StateT.run_pure]
    | some ek =>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
      | none => simp [simulateQ_pure, StateT.run_pure]
      | some dk =>
        have h := henc ek dk hc hek hdk
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          map_bind, map_pure]
        have heq : (do
            let x ← (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s
            pure (x.1.bind (emitEncapsulation ecEk ecCt st coins))) =
            (fun x => x.bind (emitEncapsulation ecEk ecCt st coins)) <$>
              (Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rw [heq]
        refine (h.map _).trans ?_
        simp [map_eq_bind_pure_comp, bind_assoc]
  · simp [hc, simulateQ_pure, StateT.run_pure]

/-- If fresh key generation and the final send stages match the protocol in distribution,
so does the entire leaking send. -/
private theorem sampledSend_marginal_of_callbacks {S : Type}
    (impl : QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S) (freshState : (EK × DK) × leak.KeygenRand → S)
    (hgen : canAdvance st = true →
      (simulateQ impl (requestFresh (st.res.resEpoch + 2).toNat)).run s = (do
        let fresh ← role.keygenRleak leak st.par
        pure (some fresh, freshState fresh)))
    (hfinishFresh : canAdvance st = true →
      ∀ fresh ∈ support (role.keygenRleak leak st.par),
      Prod.fst <$> (simulateQ impl
        (sampledFinish ecEk ecCt (installFresh st fresh.1) (some fresh.2))).run
          (freshState fresh) =ᵈ
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2))
    (hfinishOld : canAdvance st = false →
      Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st none)).run s =ᵈ
        ordinaryFinish role leak ecEk ecCt st none) :
    Prod.fst <$> (simulateQ impl (sampledSend ecEk ecCt st)).run s =ᵈ
      sendRleak role rkem leak ecEk ecCt st := by
  rw [sendRleak_staged]
  unfold sampledSend
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, StateT.run_bind]
    rw [hgen hc]
    simp only [bind_assoc, pure_bind, map_bind]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ (hfinishFresh hc)
  · have hf : canAdvance st = false := Bool.eq_false_iff.mpr hc
    simpa only [hf, Bool.false_eq_true, ite_false] using hfinishOld hf

end Distribution

/-! ## Send distributions under the invariants

The sampler is coherent, shares the sender's public parameter and has a round remaining.
The sender satisfies `PartyInv` for the sampler's valid transcript. -/

variable {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK} {role : Role}
  {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
  {s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand}
  {st peer : State Par EK DK CT Sym}
  {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
  {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}

/-- When encapsulation is enabled, the reply has the distribution of `role.encapsRleak`,
including the coins. -/
private theorem requestEncaps_marginal_of_inv
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0)
    (hcan : canEncaps st = true) (ek : EK) (dk : DK)
    (hek : st.res.ekPeer st.res.resEpoch = some ek)
    (hdk : st.req.dk.lookup (st.res.resEpoch + 1) = some dk) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
      some <$> role.encapsRleak leak st.par ek dk := by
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
    simpa [map_eq_bind_pure_comp, bind_assoc, hpar, hekeq, hdkeq, ← hrole, hp] using hs

/-- After discarding the sampler state, `sampledFinish` has the distribution of `ordinaryFinish`. -/
private theorem sampledFinish_marginal_of_inv
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0) (coins : Option leak.KeygenRand) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (sampledFinish ecEk ecCt st coins)).run s =ᵈ
      ordinaryFinish role leak ecEk ecCt st coins :=
  sampledFinish_marginal role leak (samplerFullImpl leak) ecEk ecCt st coins s
    (fun ek dk hc hek hdk =>
      requestEncaps_marginal_of_inv leak hcoh hvalid h hpar hrem hc ek dk hek hdk)

/-- Assume the sampler is coherent, shares the initial public parameter with the sender
and has a round remaining. If both parties satisfy `PartyInv` for its valid transcript,
discarding the sampler state gives `sampledSend` the distribution of `sendRleak`,
including the coins. -/
theorem sampledSend_marginal
    (hcoh : s.forget.Coherent) (hvalid : s.forget.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.forget.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.forget.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerFullImpl leak)
      (sampledSend ecEk ecCt st)).run s =ᵈ
      sendRleak role rkem leak ecEk ecCt st := by
  have finishFresh : ∀ (fresh : (EK × DK) × leak.KeygenRand)
      (u : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand),
      fresh ∈ support (role.keygenRleak leak st.par) → canAdvance st = true →
      u.forget.Coherent → u.par = s.par → u.remaining = s.remaining →
      u.forget.transcript = s.forget.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh.1 →
      Prod.fst <$> (simulateQ (samplerFullImpl leak)
        (sampledFinish ecEk ecCt (installFresh st fresh.1) (some fresh.2))).run u =ᵈ
        ordinaryFinish role leak ecEk ecCt (installFresh st fresh.1) (some fresh.2) := by
    intro fresh u hsample hc hu hup hur hut
    have hsample' : fresh.1 ∈ support (role.keygen rkem st.par) := by
      have hmem : fresh.1 ∈ support
          (Prod.fst <$> role.keygenRleak leak st.par) := by
        rw [support_map]
        exact Set.mem_image_of_mem _ hsample
      simpa using hmem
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
