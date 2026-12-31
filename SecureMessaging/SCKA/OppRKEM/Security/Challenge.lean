/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Queries
public import ToVCVio.OracleComp.SimSemantics.StateT.Stop

/-!
# Challenges and exposures on a recorded tape

A mode assigns each epoch a challenge bit. On an eligible challenge at epoch `e`,
`recordedModeImpl` returns the recorded key if `mode e = false` and a uniform key
if `mode e = true`.

* With a constant mode and at most `q` sends, replaying a sampled `q`-round tape has
  the distribution of the fixed-bit game (`recordedTapeRun_eq_actual`).
* On any tape, each query preserves disjointness of the exposed and challenged epochs
  (`recordedGame_epochStep`, `EpochStep.disjoint`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Use the mode at the challenged epoch and the real handler for all other queries. -/
def challengeBit (mode : ℕ → Bool) :
    (sckaSecuritySpec Unit Unit Unit Unit Unit).Domain → Bool
  | .inl (.inl (.inr e)) => mode e
  | _ => false

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- The recorded game with an independently specified real/random mode at each epoch. -/
@[simps -isSimp]
def recordedModeImpl (mode : ℕ → Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  .mk fun query => recordedGameImpl leak hDet ecEk ecCt (challengeBit mode query) query

/-- A constant mode recovers the corresponding fixed-bit recorded game. -/
theorem recordedModeImpl_const (b : Bool) :
    recordedModeImpl leak hDet ecEk ecCt (fun _ => b) =
      recordedGameImpl leak hDet ecEk ecCt b := by
  apply QueryImpl.ext
  intro query
  funext z
  change (recordedGameImpl leak hDet ecEk ecCt
    (challengeBit (fun _ => b) query) query).run z =
      (recordedGameImpl leak hDet ecEk ecCt b query).run z
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · rw [recordedGame_unif_run, recordedGame_unif_run]
    · cases u; rw [recordedGame_sendA_run, recordedGame_sendA_run]
    · cases u; rw [recordedGame_sendB_run, recordedGame_sendB_run]
    · rfl
    · rfl
  · cases u; rw [recordedGame_leakA_run, recordedGame_leakA_run]
  · cases u; rw [recordedGame_leakB_run, recordedGame_leakB_run]
  · rfl
  · cases u; rfl
  · cases u; rfl

/-- Stopping a mode-dependent query suppresses its response precisely at target exposure. -/
theorem stoppedModeQuery_eq
    (mode : ℕ → Bool) (t : ℕ) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    ((stopOnState (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed)) query).run).run z =
      stopGameOutput t <$> (recordedGameImpl leak hDet ecEk ecCt
        (challengeBit mode query) query).run z := by
  simp only [stopOnState, StateT.run, OptionT.run, decide_eq_true_eq,
    map_eq_bind_pure_comp]
  rfl

/-- Before exposure, masking preserves the acceptance probability under every challenge mode. -/
theorem maskedModeStoppedRun_probability
    (mode : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed)) adv (maskGame t fill z))}[x = true] =
      Pr{let x ← (stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
        (fun z => decide (t ∈ z.1.exposed)) adv z)}[x = true] := by
  apply prEvent_optionRun_eq_of_state_map
    (stopOnState (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => decide (t ∈ z.1.exposed))) _ (maskGame t fill)
    (fun z => z.2.2.1.length = z.2.1.remaining) _ _ adv z hlen
  · intro query z hz w hw _
    rw [stoppedModeQuery_eq, support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact recordedGame_preserves_length leak hDet ecEk ecCt _ query z hz v hv
  · intro query z hz
    rw [stoppedModeQuery_eq, stoppedModeQuery_eq]
    exact recordedGame_query_stopped_mask leak hDet ecEk ecCt _ ht fill query z hz

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialize protocol and sampler from a tape, using its length as the primitive budget. -/
def recordedTapeState (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (initGameState (initialState .A (tape.par, tape.initial))
    (initialState .B (tape.par, tape.initial)), completedFromTape tape tape.rounds.length)

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialized tape states always satisfy the suffix-length invariant. -/
theorem recordedTapeState_length
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    (recordedTapeState (Sym := Sym) tape).2.2.1.length =
      (recordedTapeState (Sym := Sym) tape).2.1.remaining := rfl

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialization and target masking commute, including the bootstrap secret key. -/
theorem recordedTapeState_mask (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    recordedTapeState (Sym := Sym) (maskTape t fill tape) =
      maskGame t fill (recordedTapeState tape) := by
  simp only [recordedTapeState, maskTape, maskRoundsFrom_length]
  rw [initGameState_mask]
  exact congrArg (fun c => (maskProtocol t fill.secret
    (initGameState (initialState .A (tape.par, tape.initial))
      (initialState .B (tape.par, tape.initial))), c))
    (completedFromTape_mask t fill tape tape.rounds.length)

/-- Observe a complete initialized tape under an epoch-dependent challenge mode. -/
def recordedTapeRun
    (mode : ℕ → Bool) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  (simulateQ (recordedModeImpl leak hDet ecEk ecCt mode) adv).run' (recordedTapeState tape)

/-- Observe an initialized tape, suppressing the first response exposing the target epoch. -/
def recordedStoppedTapeRun
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  stoppedRun (recordedModeImpl leak hDet ecEk ecCt mode)
    (fun z => decide (t ∈ z.1.exposed)) adv (recordedTapeState tape)

/-- Masking preserves the stopped observation of every initialized tape and challenge mode. -/
theorem recordedStoppedTapeRun_mask
    (mode : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    Pr{let x ← (recordedStoppedTapeRun leak hDet ecEk ecCt mode t adv
      (maskTape t fill tape))}[x = true] =
      Pr{let x ← recordedStoppedTapeRun leak hDet ecEk ecCt mode t adv tape}[x = true] := by
  unfold recordedStoppedTapeRun
  rw [recordedTapeState_mask]
  exact maskedModeStoppedRun_probability leak hDet ecEk ecCt mode ht fill adv _ rfl

/-- The tape observer with a constant mode has the actual game's fixed-bit distribution. -/
theorem recordedTapeRun_eq_actual
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    chainTapeRleak leak .A q >>= recordedTapeRun leak hDet ecEk ecCt (fun _ => b) adv =ᵈ
      indExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  refine EvalDistEq.trans ?_ (recordedSecurityExp_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)
  unfold recordedSecurityExp
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun tape ht => ?_
  simp only [recordedTapeRun, recordedModeImpl_const, recordedTapeState,
    chainTapeRleak_length leak .A q tape ht, initialState, EvalDistEq.refl]

end rleakSampler

/-! ## Exposed and challenged epochs -/

namespace rleakSampler

/-- A bookkeeping step grows both sets without creating a new exposed challenge. -/
structure EpochStep (before after : Finset ℕ × Finset ℕ) : Prop where
  /-- Exposure is permanent. -/
  exposed_mono : before.1 ⊆ after.1
  /-- Accepted challenges are permanent. -/
  challenged_mono : before.2 ⊆ after.2
  /-- Any overlap already existed before the query. -/
  overlap_subset : after.1 ∩ after.2 ⊆ before.1 ∩ before.2

/-- An unchanged pair of bookkeeping sets satisfies the transition relation. -/
theorem EpochStep.refl (sets : Finset ℕ × Finset ℕ) : EpochStep sets sets :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Adding exposures disjoint from accepted challenges creates no overlap. -/
theorem EpochStep.expose (E C X : Finset ℕ) (h : X ∩ C = ∅) :
    EpochStep (E, C) (E ∪ X, C) := by
  refine ⟨Finset.subset_union_left, Finset.Subset.refl _, ?_⟩
  intro e he
  rcases Finset.mem_inter.mp he with ⟨he, hc⟩
  rcases Finset.mem_union.mp he with he | hx
  · exact Finset.mem_inter.mpr ⟨he, hc⟩
  · have hf := Finset.mem_inter.mpr ⟨hx, hc⟩
    rw [h] at hf
    exact (Finset.notMem_empty e hf).elim

/-- Challenging an unexposed epoch creates no overlap. -/
theorem EpochStep.challenge (E C : Finset ℕ) (e : ℕ) (h : e ∉ E) :
    EpochStep (E, C) (E, insert e C) := by
  refine ⟨Finset.Subset.refl _, Finset.subset_insert _ _, ?_⟩
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx, hc⟩
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact (h hx).elim
  · exact Finset.mem_inter.mpr ⟨hx, hc⟩

/-- A bookkeeping step preserves disjoint exposed and challenged sets. -/
theorem EpochStep.disjoint {before after : Finset ℕ × Finset ℕ}
    (h : EpochStep before after) (hd : Disjoint before.1 before.2) :
    Disjoint after.1 after.2 := by
  rw [Finset.disjoint_iff_inter_eq_empty] at hd ⊢
  exact Finset.Subset.antisymm (hd ▸ h.overlap_subset) (Finset.empty_subset _)

/-- The exposed and challenged sets of the protocol security game. -/
def epochSets (s : ProtocolGameState Par EK DK CT K Sym) : Finset ℕ × Finset ℕ :=
  (s.exposed, s.challenged)

/-- Ordinary sends leave both bookkeeping sets unchanged. -/
theorem ordinarySendReply_epochSets [DecidableEq K] (role : Role)
    (s : ProtocolGameState Par EK DK CT K Sym)
    (out : SendOutput Par EK DK CT K Sym RKey REnc) :
    epochSets (ordinarySendReply role s out).2 = epochSets s := by
  rcases out with _ | ⟨key, msg, epoch, st, coins⟩
  · rfl
  · cases role <;> cases key <;> rfl

/-- Recorded receives leave both bookkeeping sets unchanged, even when delivery is refused. -/
theorem recordedReceiveStep_epochSets [DecidableEq K] [DecidableEq Sym] (role : Role)
    (T : Transcript EK DK CT K) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (n : ℕ) (s : ProtocolGameState Par EK DK CT K Sym) :
    epochSets (recordedReceiveStep role T ecEk ecCt n s).2 = epochSets s := by
  cases role <;> simp only [recordedReceiveStep]
  all_goals
    split
    · rfl
    · split
      · rfl
      · rename_i key epoch st _
        cases key <;> rfl

/-- Every supported recorded-game response respects the exposure/challenge transition,
including refused leaking sends and challenges. -/
theorem recordedGame_epochStep {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (w : (securitySpec leak Sym).Range query ×
      CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((recordedGameImpl leak hDet ecEk ecCt b query).run z)) :
    EpochStep (epochSets z.1) (epochSets w.2.1) := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · rw [recordedGame_unif_run, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact .refl _
    · cases u
      rw [recordedGame_sendA_run, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      rw [ordinarySendReply_epochSets]
      exact .refl _
    · cases u
      rw [recordedGame_sendB_run, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      rw [ordinarySendReply_epochSets]
      exact .refl _
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      rw [recordedReceiveStep_epochSets]
      exact .refl _
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      rw [recordedReceiveStep_epochSets]
      exact .refl _
  · cases u
    rw [recordedGame_leakA_run] at hw
    split_ifs at hw with hc
    · obtain rfl := (mem_support_pure_iff _ _).mp hw
      exact .refl _
    · rw [mem_support_bind_iff] at hw
      obtain ⟨⟨out, c⟩, _, hw⟩ := hw
      rcases out with _ | ⟨key, msg, epoch, st, coins⟩
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        exact .refl _
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        cases key <;> exact EpochStep.expose _ _ _ (not_not.mp hc)
  · cases u
    rw [recordedGame_leakB_run] at hw
    split_ifs at hw with hc
    · obtain rfl := (mem_support_pure_iff _ _).mp hw
      exact .refl _
    · rw [mem_support_bind_iff] at hw
      obtain ⟨⟨out, c⟩, _, hw⟩ := hw
      rcases out with _ | ⟨key, msg, epoch, st, coins⟩
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        exact .refl _
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        cases key <;> exact EpochStep.expose _ _ _ (not_not.mp hc)
  · have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b (.challenge e) z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleChall_support b z.1 e (answer, state) hs with ⟨h, _⟩ | ⟨h, _, hs⟩
    · cases h
      exact .refl _
    · dsimp only at hs ⊢
      rw [hs]
      exact EpochStep.challenge _ _ e (fun he => h (Or.inl he))
  · cases u
    have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptA z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleCorruptA_support vuln z.1 (answer, state) hs with h | ⟨hc, h⟩
    · cases h
      exact .refl _
    · cases h
      exact EpochStep.expose _ _ _ hc
  · cases u
    have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptB z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleCorruptB_support vuln z.1 (answer, state) hs with h | ⟨hc, h⟩
    · cases h
      exact .refl _
    · cases h
      exact EpochStep.expose _ _ _ hc

end rleakSampler

end oppRkemCKA
