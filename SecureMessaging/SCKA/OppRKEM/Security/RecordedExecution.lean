/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Execution
public import SecureMessaging.SCKA.OppRKEM.Security.RecordedReceive

/-!
# Security execution with recorded receives

The oracle implementation `recordedGameImpl` reads each decapsulation result from the
transcript of RKEM rounds. The experiment `recordedSecurityExp` samples a tape of `q`
rounds and runs the adversary with these oracles.

For at most `q` ordinary and leaking sends in total, the adversary's output has the same
distribution as in the fixed-bit security experiment (`recordedSecurityExp_eq_actual`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}
  [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- A deterministic receive query using the partial chain's recorded decapsulation results. -/
def recordedReceiveStep (role : Role) (T : Transcript EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (n : ℕ) (s : ProtocolGameState Par EK DK CT K Sym) :
    Option (ℕ × Option ℕ) × ProtocolGameState Par EK DK CT K Sym :=
  match role with
  | .A => match s.msgB n with
    | none => (none, s)
    | some (msg, sentEpoch) => match recvRecorded T ecEk ecCt s.stA msg with
      | none => (none, { s with correct := false })
      | some (key, epoch, st) =>
        (some (epoch, key.map Prod.fst), recvAUpdate s sentEpoch key epoch st)
  | .B => match s.msgA n with
    | none => (none, s)
    | some (msg, sentEpoch) => match recvRecorded T ecEk ecCt s.stB msg with
      | none => (none, { s with correct := false })
      | some (key, epoch, st) =>
        (some (epoch, key.map Prod.fst), recvBUpdate s sentEpoch key epoch st)

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)

/-- The security game with decapsulation results read from the recorded RKEM rounds. -/
def recordedGameImpl
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  .mk fun
  | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n) => fun z =>
      let out := recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1
      pure (out.1, (out.2, z.2))
  | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n) => fun z =>
      let out := recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1
      pure (out.1, (out.2, z.2))
  | t => completedGameImpl leak hDet ecEk ecCt b t

/-! ## Equivalence with the security experiment -/

/-- Running a completed query pairs the updated protocol state with the updated tape. -/
theorem completedGameImpl_run
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (completedGameImpl leak hDet ecEk ecCt b t).run z =
      (fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl
          ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1)).run z.2 := rfl

/-- Under the control invariant, A's receive reads the recorded decapsulation result. -/
private theorem completedGame_recvA_recorded
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) (n : ℕ) :
    (completedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z =
      (let out := recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1
       pure (out.1, (out.2, z.2))) := by
  have hc := h.control
  have hrun : ((sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z.1) =
      pure (recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1) := by
    let protocol := scheme rkem hDet ecEk ecCt leak
    change simulateQ probImpl ((oracleRecvA protocol n).run z.1) = _
    rcases hm : z.1.msgB n with _ | ⟨msg, epoch⟩
    · rw [oracleRecvA_run_eq_of_none protocol _ hm, simulateQ_pure]
      simp [recordedReceiveStep, hm]
    · have hr := recv_eq_recvRecorded hc.partyA hc.partyB hm hCt hc.valid hc.parA
      dsimp only [CompletedGameState.online] at hr
      change protocol.recvA z.1.stA msg = _ at hr
      cases hrec : recvRecorded z.2.1.forget.transcript ecEk ecCt z.1.stA msg with
      | none =>
        rw [oracleRecvA_run_eq_of_refuse protocol _ hm (hr.trans hrec), simulateQ_pure]
        simp [recordedReceiveStep, hm, hrec]
      | some out =>
        rw [oracleRecvA_run_eq_of_accept protocol _ hm (hr.trans hrec), simulateQ_pure]
        simp [recordedReceiveStep, hm, hrec]
  rw [completedGameImpl_run, hrun, simulateQ_pure, StateT.run_pure, map_pure]

/-- The version of `completedGame_recvA_recorded` for B. -/
private theorem completedGame_recvB_recorded
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) (n : ℕ) :
    (completedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z =
      (let out := recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1
       pure (out.1, (out.2, z.2))) := by
  have hc := h.control
  have hrun : ((sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z.1) =
      pure (recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1) := by
    let protocol := scheme rkem hDet ecEk ecCt leak
    change simulateQ probImpl ((oracleRecvB protocol n).run z.1) = _
    rcases hm : z.1.msgA n with _ | ⟨msg, epoch⟩
    · rw [oracleRecvB_run_eq_of_none protocol _ hm, simulateQ_pure]
      simp [recordedReceiveStep, hm]
    · have hr := recv_eq_recvRecorded hc.partyB hc.partyA hm hCt hc.valid hc.parB
      dsimp only [CompletedGameState.online] at hr
      change protocol.recvB z.1.stB msg = _ at hr
      cases hrec : recvRecorded z.2.1.forget.transcript ecEk ecCt z.1.stB msg with
      | none =>
        rw [oracleRecvB_run_eq_of_refuse protocol _ hm (hr.trans hrec), simulateQ_pure]
        simp [recordedReceiveStep, hm, hrec]
      | some out =>
        rw [oracleRecvB_run_eq_of_accept protocol _ hm (hr.trans hrec), simulateQ_pure]
        simp [recordedReceiveStep, hm, hrec]
  rw [completedGameImpl_run, hrun, simulateQ_pure, StateT.run_pure, map_pure]

/-- Reading recorded decapsulation results preserves every query computation from a state
satisfying the control invariant. -/
private theorem recordedGame_query_eq
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) :
    (recordedGameImpl leak hDet ecEk ecCt b t).run z =
      (completedGameImpl leak hDet ecEk ecCt b t).run z := by
  rcases t with (((((t | ⟨⟩) | ⟨⟩) | e) | ⟨⟩) | ⟨⟩)
  · rcases t with ((((n | ⟨⟩) | ⟨⟩) | n) | n)
    · rfl
    · rfl
    · rfl
    · exact (completedGame_recvA_recorded leak hDet hCt b z h n).symm
    · exact (completedGame_recvB_recorded leak hDet hCt b z h n).symm
  all_goals rfl

/-- Recorded receives preserve the joint adversary-output and final-state distribution for
any adaptive program respecting the remaining send budget. -/
private theorem recordedGame_run_eq (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (h : CompletedGameInv rkem leak hDet ik ecEk ecCt z q) :
    (simulateQ (completedGameImpl leak hDet ecEk ecCt b) adv).run z =ᵈ
      (simulateQ (recordedGameImpl leak hDet ecEk ecCt b) adv).run z := by
  have hp := simulateQ_projection_of_queryBound
    (recordedGameImpl leak hDet ecEk ecCt b) (completedGameImpl leak hDet ecEk ecCt b) id
    (CompletedGameInv rkem leak hDet ik ecEk ecCt)
    (fun t => sckaSecuritySpec.isSendQuery t = true)
    (fun t z _ hz _ => by
      simp only [id_eq, Prod.mk.eta, id_map']
      rw [recordedGame_query_eq leak hDet hCt b t z hz.control])
    (completedGame_preserves leak hDet ik ecEk ecCt hEk hCt b) adv q hq z h
  simpa only [id_eq, Prod.mk.eta, id_map'] using hp

omit [DecidableEq K] [SampleableType K] in
/-- Every possible tape completes the initial sampler with the same parameter and key pair. -/
private theorem completedFromTape_supported (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tape ∈ support (chainTapeRleak leak .A q)) :
    completedFromTape tape q ∈ support
      (completeSampler leak (initialSamplerState tape.par tape.initial q)) := by
  have hc : completedFromTape tape q ∈ support (initialSampler leak q >>= completeSampler leak) :=
    by rw [initialCompletion_eq_chain, support_map]; exact ⟨tape, ht, rfl⟩
  rw [mem_support_bind_iff] at hc
  obtain ⟨s, _, hc⟩ := hc
  have he := completeSampler_fst leak s (completedFromTape tape q) hc
  rw [← he] at hc
  exact hc

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- A supported full tape initializes the completed-game invariant. -/
private theorem completedGameInv_initial
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tape ∈ support (chainTapeRleak leak .A q)) :
    CompletedGameInv rkem leak hDet (tape.par, tape.initial) ecEk ecCt
      (initGameState (initA (tape.par, tape.initial))
        (initB (tape.par, tape.initial)), completedFromTape tape q) q :=
  ⟨samplerGameInv_initial rkem hDet (tape.par, tape.initial) ecEk ecCt q,
    completedFromTape_supported leak q tape ht⟩

/-- The security experiment on a full tape, with receives reading recorded results. -/
def recordedSecurityExp
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) : ProbComp Bool := do
  let tape ← chainTapeRleak leak .A q
  (simulateQ (recordedGameImpl leak hDet ecEk ecCt b) adv).run'
    (initGameState (initA (tape.par, tape.initial))
      (initB (tape.par, tape.initial)), completedFromTape tape q)

/-- For at most `q` ordinary and leaking sends in total, replay with recorded receives
preserves the adversary's output distribution for each challenge bit `b`. -/
theorem recordedSecurityExp_eq_actual
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    recordedSecurityExp leak hDet ecEk ecCt b adv q =ᵈ
      indExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  refine EvalDistEq.trans ?_ (replaySecurityExp_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)
  simp only [recordedSecurityExp, replaySecurityExp, replaySecurityExecution, map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun tape ht => ?_
  have he := recordedGame_run_eq leak hDet (tape.par, tape.initial)
    ecEk ecCt hEk hCt b adv q hq _ (completedGameInv_initial leak hDet ecEk ecCt q tape ht)
  have hm := EvalDistEq.map he.symm Prod.fst
  have hf := simulateQ_mapStateTBase_run_eq_map_flattenStateT completedSamplerFullImpl
    (sampledSecurityImpl leak hDet ecEk ecCt b) adv
    (initGameState (initA (tape.par, tape.initial)) (initB (tape.par, tape.initial)))
    (completedFromTape tape q)
  simp only [StateT.run, StateT.run', securityProgram, completedGameImpl,
    Functor.map_map] at hf hm ⊢
  rw [hf]
  simp only [Functor.map_map]
  exact hm

/-! ## Oracle replies on a completed tape -/

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Running ambient randomness under the completed interpreter preserves its entire tape. -/
private theorem probImpl_completed_run {α : Type} (oa : ProbComp α)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (simulateQ probImpl oa)).run c =
      (fun a => (a, c)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, probImpl]
    change (do
      let answer ← (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t))
      (simulateQ completedSamplerFullImpl (simulateQ probImpl (oa answer))).run c) =
        (fun a => (a, c)) <$>
          ((liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) >>= oa)
    rw [map_bind]
    exact bind_congr fun answer => ih answer c

variable (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)

/-- An adversary's randomness query changes neither protocol state nor the completed tape. -/
theorem recordedGame_unif_run (n : ℕ)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.OUnif n))).run z =
      (fun a => (a, z)) <$> (unifSpec.query n : ProbComp _) := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl (simulateQ probImpl
      ((oracleUnif _ _ _ _ n).run z.1))).run z.2 = _
  rw [probImpl_completed_run, oracleUnif_run_eq]
  simp only [Functor.map_map]
  rfl

/-- Recorded-game challenges and corruptions use the actual bookkeeping operations and
leave the completed primitive chain unchanged. -/
theorem recordedGame_bookkeeping_run (t : BookkeepingQuery)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b t.index).run z =
      (fun w => (w.1, (w.2, z.2))) <$>
        (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t.index).run
          z.1 := by
  cases t with
  | challenge e =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleChall b _ _ _ _ e).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl
  | corruptA =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleCorruptA vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl
  | corruptB =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleCorruptB vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl

/-! ## Ordinary and leaking sends -/

/-- A's ordinary send discards the coins in the sampled send result. -/
theorem recordedGame_sendA_run
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run z =
      (fun w => let out := ordinarySendReply .A z.1 w.1; (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2 := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      (ordinarySendReply .A z.1 <$> sampledSend ecEk ecCt z.1.stA)).run z.2 = _
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

/-- The version of `recordedGame_sendA_run` for B. -/
theorem recordedGame_sendB_run
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run z =
      (fun w => let out := ordinarySendReply .B z.1 w.1; (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2 := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      (ordinarySendReply .B z.1 <$> sampledSend ecEk ecCt z.1.stB)).run z.2 = _
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

/-- A's leaking send applies `leakingSendReply` if the exposure test passes. -/
theorem recordedGame_leakA_map
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =
      if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z) else
        (fun w => let reply := leakingSendReply .A z.1 w.1; (reply.1, (reply.2, w.2))) <$>
          (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2 := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z.1)
       else leakingSendReply .A z.1 <$> sampledSend ecEk ecCt z.1.stA)).run z.2 = _
  split <;> simp [simulateQ_pure, simulateQ_map, StateT.run_map, Functor.map_map]

/-- A's leaking send checks for a challenge conflict before sampling. -/
theorem recordedGame_leakA_run
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA }, result.2))) := by
  rw [recordedGame_leakA_map]
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false, map_eq_bind_pure_comp]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> rfl

/-- B's leaking send applies `leakingSendReply` if the exposure test passes. -/
theorem recordedGame_leakB_map
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =
      if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z) else
        (fun w => let reply := leakingSendReply .B z.1 w.1; (reply.1, (reply.2, w.2))) <$>
          (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2 := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z.1)
       else leakingSendReply .B z.1 <$> sampledSend ecEk ecCt z.1.stB)).run z.2 = _
  split <;> simp [simulateQ_pure, simulateQ_map, StateT.run_map, Functor.map_map]

/-- B's leaking send checks for a challenge conflict before sampling. -/
theorem recordedGame_leakB_run
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB }, result.2))) := by
  rw [recordedGame_leakB_map]
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false, map_eq_bind_pure_comp]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> rfl

end oppRkemCKA.rleakSampler
