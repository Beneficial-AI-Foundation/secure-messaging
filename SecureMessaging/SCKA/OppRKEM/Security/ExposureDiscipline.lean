/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.ChallengeModes

/-!
# Exposure and challenge discipline on arbitrary tapes

Every recorded-game query only adds exposed or challenged epochs and never creates a new
overlap between these sets. These facts do not require an honest tape, key agreement, or a
query bound. They therefore also apply after primitive distributions have been replaced in
the security hybrids.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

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

variable {Par EK DK CT K Sym RKey REnc : Type}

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

end oppRkemCKA.rleakSampler
