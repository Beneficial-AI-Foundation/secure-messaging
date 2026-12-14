/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Reductions

/-!
# Reductions for Braid with an authenticator that ignores epoch keys

An authenticator is *key-independent* if its update ignores the epoch key
(`RatchetedAuthenticator.KeyIndependent`). The epoch key of `e` then enters the game only through
the answer to a challenge at `e`, so the ideal hybrids `H_{e-1}` and `H_e` (`Auth.Ideal`) are two
game hops apart: IND-CPA replaces the encapsulated secret by a uniform one, and the KDF hop
replaces the derived key by a uniform epoch key.

For an SCKA adversary `adv` and `q ≥ 0`, the reductions `unkeyedKemReduction` and
`unkeyedKdfReduction` draw a challenge epoch `e` uniformly from `{1, …, q}`, simulate `e` from a
public key and a ciphertext, and answer an eligible challenge at `e` with the key they embed.

**Main result** (`hybrid_gap_eq_unkeyedReductions`). Let `p_i := Pr[H_i = true]`, and let `Δ_KEM`
and `Δ_KDF` be the acceptance probabilities of the two reductions in the real experiment minus
those in the random experiment. If the stream decoders are sound and `auth` is key-independent,
then, under either exposure policy,

`p_0 - p_q = q · (Δ_KEM + Δ_KDF)`.
-/

@[expose] public section

open OracleSpec OracleComp

/-- The update of `auth` ignores the epoch key. -/
def RatchetedAuthenticator.KeyIndependent {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac) : Prop :=
  ∀ a t k k', auth.update a t k = auth.update a t k'

namespace Braid.Auth.Proof

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)

section Reductions

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (adv : SecurityAdversary P AuthState) (q : ℕ)

/-- Simulation of epoch `e` on the public key `pk` and the ciphertext `c`, stopped at the first
exposure of `e`. The key `w` is the update key of `e` and answers an eligible challenge at `e`. -/
def unkeyedGame (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (c : P.C) (w : P.EpochKey) :
    ProbComp Bool :=
  simRun auth sampleInitKey adv e d ik pk (P.inc.splitC c).1 (P.inc.splitC c).2 w w

/-- The IND-CPA adversary against `P.kem` for a key-independent authenticator. It embeds its public
key and ciphertext at a sampled epoch `e` and the key derived from its challenge key. -/
-- ANCHOR: BraidAuth_unkeyedKemReduction
def unkeyedKemReduction : P.kem.IND_CPA_Adversary where
  State := Context P InitKey × P.PK
  preChallenge pk := do
    let ctx ← sampleContext sampleInitKey q
    pure (ctx, pk)
  postChallenge st c k :=
    unkeyedGame auth sampleInitKey adv st.1.e st.1.d st.1.ik st.2 c (P.kdfOK k st.1.e)
-- ANCHOR_END: BraidAuth_unkeyedKemReduction

/-- The KDF adversary for a key-independent authenticator. It chooses a sampled epoch `e` as its
label and embeds its challenge key at `e`. -/
-- ANCHOR: BraidAuth_unkeyedKdfReduction
def unkeyedKdfReduction : Braid.KDFContextAdversary P.EpochKey where
  State := Context P InitKey × P.PK × P.C
  context := do
    let ctx ← sampleContext sampleInitKey q
    let (pk, _) ← P.kem.keygen
    let (c, _) ← P.kem.encaps pk
    pure (ctx.e, (ctx, pk, c))
  guess st y := unkeyedGame auth sampleInitKey adv st.1.e st.1.d st.1.ik st.2.1 st.2.2 y
-- ANCHOR_END: BraidAuth_unkeyedKdfReduction

/-- For a key-independent authenticator, `simRun` is independent of the update key. -/
private theorem simRun_update_irrel (hKey : auth.KeyIndependent) (e : ℕ) (d : Dummies P)
    (ik : InitKey) (pk : P.PK) (ct1 : P.inc.C₁) (ct2 : P.inc.C₂) (kStar kUpd kUpd' : P.EpochKey) :
    simRun auth sampleInitKey adv e d ik pk ct1 ct2 kStar kUpd =
      simRun auth sampleInitKey adv e d ik pk ct1 ct2 kStar kUpd' := by
  unfold simRun
  rw [show (fun a => auth.update a e kUpd) = fun a => auth.update a e kUpd' from
    funext fun a => hKey a e kUpd kUpd']

variable [SampleableType P.K]

/-- The game `U_e(src)`: `unkeyedGame` at `e` on a fresh key pair and encapsulation, with the
embedded key drawn from `src`. -/
private def unkeyedEmbedded (src : KeySource) (e : ℕ) (d : Dummies P) (ik : InitKey) :
    ProbComp Bool := do
  let (pk, _) ← P.kem.keygen
  let (c, k) ← P.kem.encaps pk
  let w ← src.sampleKey (P := P) k e
  unkeyedGame auth sampleInitKey adv e d ik pk c w

/-- For `e > 0` and a key-independent authenticator, the stopped hybrid `S_e^x` accepts as often
as `U_e(encaps)` in version `real` and `U_e(unif)` in version `random`. -/
private theorem stoppedHybrid_eq_unkeyedEmbedded (hSound : P.DecodersSound)
    (hKey : auth.KeyIndependent) {e : ℕ} (he : 0 < e) (x : Bool) (d : Dummies P) (ik : InitKey) :
    Pr{let y ← stoppedHybridExp auth sampleInitKey adv (if x then e else e - 1) e ik}[y = true] =
      Pr{let y ← (unkeyedEmbedded auth sampleInitKey adv (if x then .unif else .encaps) e d
        ik)}[y = true] := by
  rw [stoppedHybrid_eq_simRun auth sampleInitKey hSound adv he x d ik]
  have h := sampleMaterial_bind_challenge (fun pk ct1 ct2 k => do
    let kStar ← if x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure (P.kdfOK k e)
    simRun auth sampleInitKey adv e d ik pk ct1 ct2 kStar (P.kdfOK k e))
  simp only [KEMMaterial.epochKey] at h ⊢
  rw [h]
  cases x
  · simp [unkeyedEmbedded, unkeyedGame, KeySource.sampleKey]
  · simp only [↓reduceIte, unkeyedEmbedded, unkeyedGame, KeySource.sampleKey]
    refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ⟨pk, _⟩ _ => ?_
    refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ⟨c, k⟩ _ => ?_
    refine OracleComp.prEvent_bind_congr_of_support' _ _ fun u _ => ?_
    rw [simRun_update_irrel auth sampleInitKey adv hKey]

/-- The acceptance probability of `unkeyedKemReduction` is that of `U_e(encaps)` in the real
experiment and of `U_e(randKem)` in the random experiment, for a sampled context. -/
private theorem unkeyedKemReduction_prEvent_toReal (b : Bool) :
    (Pr{let y ← (P.kem.IND_CPA_Experiment ProbCompRuntime.probComp
      (unkeyedKemReduction auth sampleInitKey adv q) b)}[y = true]).toReal =
    contextProb sampleInitKey q
      (unkeyedEmbedded auth sampleInitKey adv (if b then .encaps else .randKem)) := by
  unfold contextProb
  congr 1
  rw [← KEMScheme.indCPAExpProb_prEvent_true_eq]
  simp only [KEMScheme.indCPAExpProb, KEMScheme.indCPAPrefix, unkeyedKemReduction, bind_assoc,
    pure_bind]
  rw [(OracleComp.EvalDistEq.bind_bind_swap P.kem.keygen (sampleContext sampleInitKey q)
    _).prEvent_eq]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ctx _ => ?_
  cases b
  · simp [unkeyedEmbedded, KeySource.sampleKey, bind_map_left]
  · simpa [unkeyedEmbedded, KeySource.sampleKey] using
      prEvent_material_bind_unused ($ᵗ P.K) fun pk c k =>
        unkeyedGame auth sampleInitKey adv ctx.e ctx.d ctx.ik pk c (P.kdfOK k ctx.e)

/-- The acceptance probability of `unkeyedKdfReduction` is that of `U_e(randKem)` in the real
experiment and of `U_e(unif)` in the random experiment, for a sampled context. -/
private theorem unkeyedKdfReduction_prEvent_toReal (derived : Bool) :
    (Pr{let y ← (Braid.kdfContextExp P.kdfOK (unkeyedKdfReduction auth sampleInitKey adv q)
      derived)}[y = true]).toReal =
    contextProb sampleInitKey q
      (unkeyedEmbedded auth sampleInitKey adv (if derived then .randKem else .unif)) := by
  unfold contextProb
  congr 1
  simp only [Braid.kdfContextExp, Braid.kdfExp, unkeyedKdfReduction, PRGScheme.prgRealExperiment,
    PRGScheme.prgIdealExperiment, bind_assoc, pure_bind]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ctx _ => ?_
  cases derived <;> simp [unkeyedEmbedded, KeySource.sampleKey, bind_map_left]

/-- If the stream decoders are sound and `auth` is key-independent, the ideal hybrids
`H_i := idealExp (hybridMode i) adv` satisfy
`Pr[H_0 = true] - Pr[H_q = true] = q · (Δ_KEM + Δ_KDF)`. Each `Δ` is a reduction's acceptance
probability in the real experiment minus that in the random experiment. -/
theorem hybrid_gap_eq_unkeyedReductions (hSound : P.DecodersSound) (hKey : auth.KeyIndependent) :
    let p (i : ℕ) :=
      (Pr{let x ← idealExp auth sampleInitKey (SCKAScheme.hybridMode i) adv}[x = true]).toReal
    let Δ (exp : Bool → ProbComp Bool) :=
      (Pr{let x ← exp true}[x = true]).toReal - (Pr{let x ← exp false}[x = true]).toReal
    let Δ_KEM := Δ (P.kem.IND_CPA_Experiment ProbCompRuntime.probComp
      (unkeyedKemReduction auth sampleInitKey adv q))
    let Δ_KDF := Δ (Braid.kdfContextExp P.kdfOK (unkeyedKdfReduction auth sampleInitKey adv q))
    p 0 - p q = q * (Δ_KEM + Δ_KDF) := by
  intro p Δ Δ_KEM Δ_KDF
  have hstep (i : ℕ) : p i - p (i + 1) =
      gameProb sampleInitKey (unkeyedEmbedded auth sampleInitKey adv .encaps) (i + 1) -
        gameProb sampleInitKey (unkeyedEmbedded auth sampleInitKey adv .unif) (i + 1) := by
    have h := idealExp_sub_eq_stopped auth sampleInitKey adv i
    have h0 := gameProb_congr sampleInitKey
      (fun e (_ : Dummies P) ik => stoppedHybridExp auth sampleInitKey adv i e ik)
      (unkeyedEmbedded auth sampleInitKey adv .encaps) (i + 1) fun ik d => by
        simpa using stoppedHybrid_eq_unkeyedEmbedded auth sampleInitKey adv hSound hKey
          (Nat.succ_pos i) false d ik
    have h1 := gameProb_congr sampleInitKey
      (fun e (_ : Dummies P) ik => stoppedHybridExp auth sampleInitKey adv (i + 1) e ik)
      (unkeyedEmbedded auth sampleInitKey adv .unif) (i + 1) fun ik d => by
        simpa using stoppedHybrid_eq_unkeyedEmbedded auth sampleInitKey adv hSound hKey
          (Nat.succ_pos i) true d ik
    rw [← h0, ← h1]
    exact h
  rw [← Finset.sum_range_sub' p q]
  simp only [hstep, Finset.sum_sub_distrib, sum_gameProb_eq sampleInitKey q]
  dsimp only [Δ_KEM, Δ_KDF, Δ]
  rw [unkeyedKemReduction_prEvent_toReal, unkeyedKemReduction_prEvent_toReal,
    unkeyedKdfReduction_prEvent_toReal, unkeyedKdfReduction_prEvent_toReal]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

end Reductions

end Braid.Auth.Proof
