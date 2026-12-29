/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Reductions

/-!
# Reductions for Braid with an authenticator that ignores epoch keys

An authenticator is *key-independent* if its update ignores the epoch key
(`RatchetedAuthenticator.KeyIndependent`). The epoch key of `e` then enters the game only through
the answer to a challenge at `e`, and the ideal hybrids `H_{e-1}` and `H_e` (`Security.Ideal`) are
two game hops apart.

**Games.** Fix a *challenge epoch* `e > 0`. The *pinned-key game* `pinnedKeyGame` runs the honest
game on KEM samples of `e` drawn in advance, answers an eligible challenge at `e` with a given key
`y`, and returns `false` at the first exposure of `e`. The game `G_e(src)` (`unkeyedHybrid`) draws
the KEM samples and then `y` from `src`:

```text
G_e(encaps)   y := kdfOK k e, for the encapsulated secret k of the samples
G_e(randKem)  y := kdfOK r e, for an independent uniform secret r
G_e(unif)     y uniform

H_{e-1} stopped at e  =  G_e(encaps)  ─KEM─  G_e(randKem)  ─KDF─  G_e(unif)  =  H_e stopped at e
```

**Reductions.** Both draw `e` uniformly from `{1, …, q}`.

- `unkeyedKemReduction` simulates `e` from its public key and ciphertext, without the KEM secrets
  (`Reduction.Simulation`), and answers the challenge at `e` with the key derived from its
  challenge key. Its two experiments are `G_e(encaps)` and `G_e(randKem)`, if the stream decoders
  are sound and `auth` is key-independent.
- `unkeyedKdfReduction` is a PRF adversary against `P.kdfOK`, keyed by the KEM key. It draws the
  KEM samples itself, makes one query, at `e`, and runs the pinned-key game with the answer as the
  challenge key at `e`. Its two experiments are `G_e(randKem)` and `G_e(unif)`.

**Main result** (`hybrid_gap_eq_unkeyedReductions`). Let `p_i := Pr[H_i = true]`, and let `Δ_KEM`
and `Δ_KDF` be the acceptance probabilities of the two reductions in the real experiment minus
those in the ideal experiment. If the stream decoders are sound and `auth` is key-independent,
then, under either exposure policy,

`p_0 - p_q = q · (Δ_KEM + Δ_KDF)`.
-/

@[expose] public section

open OracleSpec OracleComp

/-- The update of `auth` ignores the epoch key. -/
def RatchetedAuthenticator.KeyIndependent {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac) : Prop :=
  ∀ a t k k', auth.update a t k = auth.update a t k'

namespace Braid.Security

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)

section Reductions

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (adv : SecurityAdversary P AuthState) (q : ℕ)

/-! ### Games at the challenge epoch -/

/-- The *pinned-key game* at `e`: the honest game of the KEM samples `kemMat` of `e`, stopped at the
first exposure of `e`, in which an eligible challenge at `e` returns `y`. -/
def pinnedKeyGame (e : ℕ) (ik : InitKey) (kemMat : KEMMaterial P) (y : P.EpochKey) :
    ProbComp Bool :=
  stoppedGame auth (securityImpl (honestSchemeOf auth sampleInitKey e kemMat)
    (SCKAScheme.pinnedChallenge e y)) e adv ik

/-- Simulation of epoch `e` on the public key `pk` and the ciphertext `c`, stopped at the first
exposure of `e`. The key `w` is the update key of `e` and answers an eligible challenge at `e`. -/
def unkeyedGame (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (c : P.C) (w : P.EpochKey) :
    ProbComp Bool :=
  simRun auth sampleInitKey adv e d ik pk (P.inc.splitC c).1 (P.inc.splitC c).2 w w

/-! ### The two reductions -/

/-- The IND-CPA adversary against `P.kem` for a key-independent authenticator. It embeds its public
key and ciphertext at a sampled epoch `e` and the key derived from its challenge key. -/
-- ANCHOR: Braid_unkeyedKemReduction
def unkeyedKemReduction : P.kem.IND_CPA_Adversary where
  State := Context P InitKey × P.PK
  preChallenge pk := do
    let ctx ← sampleContext sampleInitKey q
    pure (ctx, pk)
  postChallenge st c k :=
    unkeyedGame auth sampleInitKey adv st.1.e st.1.d st.1.ik st.2 c (P.kdfOK k st.1.e)
-- ANCHOR_END: Braid_unkeyedKemReduction

/-- The one-query PRF adversary against `P.kdfOK` for a key-independent authenticator. It draws
an epoch `e` and the KEM samples of `e`, queries its function oracle at `e`, and runs the
pinned-key game at `e` on the answer. -/
-- ANCHOR: Braid_unkeyedKdfReduction
def unkeyedKdfReduction : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  PRFScheme.oneQuery
    (do
      let e ← ToVCVio.epochChoice q
      let ik ← sampleInitKey
      let kemMat ← sampleMaterial
      pure (e, (e, ik, kemMat)))
    fun st y => pinnedKeyGame auth sampleInitKey adv st.1 st.2.1 st.2.2 y
-- ANCHOR_END: Braid_unkeyedKdfReduction

/-- For a key-independent authenticator, `simRun` is independent of the update key. -/
private theorem simRun_update_irrel (hKey : auth.KeyIndependent) (e : ℕ) (d : Dummies P)
    (ik : InitKey) (pk : P.PK) (ct1 : P.inc.C₁) (ct2 : P.inc.C₂) (kStar kUpd kUpd' : P.EpochKey) :
    simRun auth sampleInitKey adv e d ik pk ct1 ct2 kStar kUpd =
      simRun auth sampleInitKey adv e d ik pk ct1 ct2 kStar kUpd' := by
  unfold simRun
  rw [show (fun a => auth.update a e kUpd) = fun a => auth.update a e kUpd' from
    funext fun a => hKey a e kUpd kUpd']

/-- *Simulation.* If the stream decoders are sound and `auth` is key-independent, simulating `e`
from the public values of possible KEM samples `kemMat`, with the key `w`, accepts as often as the
pinned-key game of `kemMat` on `w`. -/
theorem prEvent_simRun_eq_pinnedKeyGame (hSound : P.DecodersSound) (hKey : auth.KeyIndependent)
    (e : ℕ) (d : Dummies P) (ik : InitKey) (kemMat : KEMMaterial P)
    (hm : kemMat ∈ support sampleMaterial) (w : P.EpochKey) :
    Pr{let y ← (simRun auth sampleInitKey adv e d ik kemMat.pk kemMat.ct1 kemMat.ct2 w
      w)}[y = true] =
    Pr{let y ← pinnedKeyGame auth sampleInitKey adv e ik kemMat w}[y = true] := by
  rw [simRun_update_irrel auth sampleInitKey adv hKey e d ik _ _ _ w w (kemMat.epochKey e)]
  exact prEvent_stoppedRun_sim_eq_honest_pinned auth sampleInitKey hSound e d kemMat hm w adv ik

variable [SampleableType P.K]

/-- The game `G_e(src)`: the pinned-key game at `e` on fresh KEM samples of `e`, with the
challenge key drawn from `src`. -/
def unkeyedHybrid (src : KeySource) (e : ℕ) (ik : InitKey) : ProbComp Bool := do
  let kemMat ← sampleMaterial
  let y ← src.sampleKey (P := P) kemMat.key e
  pinnedKeyGame auth sampleInitKey adv e ik kemMat y

/-- The simulated version of `G_e(src)`: `unkeyedGame` at `e` on a fresh key pair and
encapsulation, with the embedded key drawn from `src`. -/
private def unkeyedEmbedded (src : KeySource) (e : ℕ) (d : Dummies P) (ik : InitKey) :
    ProbComp Bool := do
  let (pk, _) ← P.kem.keygen
  let (c, k) ← P.kem.encaps pk
  let w ← src.sampleKey (P := P) k e
  unkeyedGame auth sampleInitKey adv e d ik pk c w

/-! ### The hybrids at the challenge epoch -/

/-- *Endpoints.* For `e > 0` and sound stream decoders, the stopped hybrid `S_e^x` accepts as
often as `G_e(encaps)` in version `real` and `G_e(unif)` in version `random`. -/
theorem stoppedHybrid_eq_unkeyedHybrid (hSound : P.DecodersSound) {e : ℕ} (he : 0 < e)
    (x : Bool) (ik : InitKey) :
    Pr{let y ← stoppedHybridExp auth sampleInitKey adv (if x then e else e - 1) e ik}[y = true] =
      Pr{let y ← (unkeyedHybrid auth sampleInitKey adv (if x then .unif else .encaps) e
        ik)}[y = true] := by
  rw [stoppedHybridExp, show SCKAScheme.hybridMode (if x then e else e - 1) =
      SCKAScheme.adjacentMode e x from rfl,
    ← stoppedRun_material_deferred auth sampleInitKey hSound e (mem_secretSpan_self e) _ adv ik]
  unfold unkeyedHybrid
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun kemMat hm => ?_
  rw [stoppedGame_pinned_eq_pinnedChallenge auth sampleInitKey hSound adv he x ik kemMat hm]
  cases x <;> simp only [Bool.false_eq_true, ↓reduceIte, KEMMaterial.epochKey, pure_bind,
      KeySource.sampleKey, pinnedKeyGame, map_bind]

/-- If the stream decoders are sound and `auth` is key-independent, the simulated version of
`G_e(src)` accepts as often as `G_e(src)`. -/
private theorem prEvent_unkeyedEmbedded_eq_unkeyedHybrid (hSound : P.DecodersSound)
    (hKey : auth.KeyIndependent) (src : KeySource) (e : ℕ) (d : Dummies P) (ik : InitKey) :
    Pr{let y ← unkeyedEmbedded auth sampleInitKey adv src e d ik}[y = true] =
      Pr{let y ← unkeyedHybrid auth sampleInitKey adv src e ik}[y = true] := by
  have h := sampleMaterial_bind_challenge (fun pk ct1 ct2 k => do
    let w ← src.sampleKey (P := P) k e
    simRun auth sampleInitKey adv e d ik pk ct1 ct2 w w)
  simp only [unkeyedEmbedded, unkeyedGame, unkeyedHybrid]
  rw [← h]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun kemMat hm => ?_
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun w _ => ?_
  exact prEvent_simRun_eq_pinnedKeyGame auth sampleInitKey adv hSound hKey e d ik kemMat hm w

/-! ### The experiments of the reductions -/

/-- *KEM hop.* If the stream decoders are sound and `auth` is key-independent, the acceptance
probability of `unkeyedKemReduction` is that of `G_e(encaps)` in the real experiment and of
`G_e(randKem)` in the random experiment, for `e` uniform in `{1, …, q}`. -/
theorem unkeyedKemReduction_prEvent_toReal (hSound : P.DecodersSound)
    (hKey : auth.KeyIndependent) (b : Bool) :
    (Pr{let y ← (P.kem.IND_CPA_Experiment ProbCompRuntime.probComp
      (unkeyedKemReduction auth sampleInitKey adv q) b)}[y = true]).toReal =
    contextProb sampleInitKey q (fun e (_ : Dummies P) ik =>
      unkeyedHybrid auth sampleInitKey adv (if b then .encaps else .randKem) e ik) := by
  unfold contextProb
  congr 1
  rw [← KEMScheme.indCPAExpProb_prEvent_true_eq]
  simp only [KEMScheme.indCPAExpProb, KEMScheme.indCPAPrefix, unkeyedKemReduction, bind_assoc,
    pure_bind]
  rw [(OracleComp.EvalDistEq.bind_bind_swap P.kem.keygen (sampleContext sampleInitKey q)
    _).prEvent_eq]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ctx _ => ?_
  rw [← prEvent_unkeyedEmbedded_eq_unkeyedHybrid auth sampleInitKey adv hSound hKey _ ctx.e ctx.d
    ctx.ik]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, unkeyedEmbedded, KeySource.sampleKey,
      bind_map_left]
  · simpa only [↓reduceIte, map_bind, unkeyedEmbedded, KeySource.sampleKey, pure_bind] using
      prEvent_material_bind_unused ($ᵗ P.K) fun pk c k =>
        unkeyedGame auth sampleInitKey adv ctx.e ctx.d ctx.ik pk c (P.kdfOK k ctx.e)

/-- *KDF hop.* The acceptance probability of `unkeyedKdfReduction` is that of `G_e(randKem)` in
the real PRF experiment and of `G_e(unif)` in the ideal one, for `e` uniform in `{1, …, q}`. -/
theorem unkeyedKdfReduction_prEvent_toReal (real : Bool) :
    (Pr{let y ← (PRFScheme.prfExperiment P.kdfPRF
      (unkeyedKdfReduction auth sampleInitKey adv q) real)}[y = true]).toReal =
    contextProb sampleInitKey q (fun e (_ : Dummies P) ik =>
      unkeyedHybrid auth sampleInitKey adv (if real then .randKem else .unif) e ik) := by
  unfold contextProb
  congr 1
  simp only [unkeyedKdfReduction, PRFScheme.prEvent_prfExperiment_oneQuery, Parameters.kdfPRF,
    sampleContext, bind_assoc, pure_bind]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun e _ => ?_
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ik _ => ?_
  rw [(OracleComp.EvalDistEq.bind_const (sampleDummies (P := P)) _).prEvent_eq]
  cases real <;> simp only [Bool.false_eq_true, ↓reduceIte, map_bind, unkeyedHybrid,
      KeySource.sampleKey, bind_map_left]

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
    let Δ_KDF := Δ (PRFScheme.prfExperiment P.kdfPRF
      (unkeyedKdfReduction auth sampleInitKey adv q))
    p 0 - p q = q * (Δ_KEM + Δ_KDF) := by
  intro p Δ Δ_KEM Δ_KDF
  have hstep (i : ℕ) : p i - p (i + 1) =
      gameProb sampleInitKey (fun e (_ : Dummies P) ik =>
          unkeyedHybrid auth sampleInitKey adv .encaps e ik) (i + 1) -
        gameProb sampleInitKey (fun e (_ : Dummies P) ik =>
          unkeyedHybrid auth sampleInitKey adv .unif e ik) (i + 1) := by
    have h := idealExp_sub_eq_stopped auth sampleInitKey adv i
    have h0 := gameProb_congr sampleInitKey
      (fun e (_ : Dummies P) ik => stoppedHybridExp auth sampleInitKey adv i e ik)
      (fun e (_ : Dummies P) ik => unkeyedHybrid auth sampleInitKey adv .encaps e ik) (i + 1)
      fun ik _ => by
        simpa only [Bool.false_eq_true, ↓reduceIte, Nat.succ_eq_add_one, add_tsub_cancel_right]
          using stoppedHybrid_eq_unkeyedHybrid auth sampleInitKey adv hSound
          (Nat.succ_pos i) false ik
    have h1 := gameProb_congr sampleInitKey
      (fun e (_ : Dummies P) ik => stoppedHybridExp auth sampleInitKey adv (i + 1) e ik)
      (fun e (_ : Dummies P) ik => unkeyedHybrid auth sampleInitKey adv .unif e ik) (i + 1)
      fun ik _ => by
        simpa only [↓reduceIte,
            Nat.succ_eq_add_one] using stoppedHybrid_eq_unkeyedHybrid auth sampleInitKey adv hSound
          (Nat.succ_pos i) true ik
    rw [← h0, ← h1]
    exact h
  rw [← Finset.sum_range_sub' p q]
  simp only [hstep, Finset.sum_sub_distrib, sum_gameProb_eq sampleInitKey q]
  dsimp only [Δ_KEM, Δ_KDF, Δ]
  rw [unkeyedKemReduction_prEvent_toReal auth sampleInitKey adv q hSound hKey,
    unkeyedKemReduction_prEvent_toReal auth sampleInitKey adv q hSound hKey,
    unkeyedKdfReduction_prEvent_toReal, unkeyedKdfReduction_prEvent_toReal]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

end Reductions

end Braid.Security
