/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Reduction.Deferral
public import SecureMessaging.SCKA.SPQR.Security.Reduction.AuthOracle
public import ToVCVio.CryptoFoundations.KeyEncapMech.Advantage
public import ToVCVio.OracleComp.Constructions.EpochChoice
public import ToVCVio.CryptoFoundations.PRF

/-!
# The three reductions of the SPQR security proof

For an SCKA adversary `adv` against SPQR and a number `q` of epochs, this module constructs the
adversaries `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` of the security theorem (`kemReduction`,
`kdfReduction`, `authReduction`). It relates their experiments to the ideal hybrids `H_i` of
`Security.Ideal`, whose challenges return uniform keys at the epochs `1, …, i`.

**Reductions.** Each adversary draws an epoch `e` uniformly from `{1, …, q}`. It runs `adv` in a
variant of `H_{e-1}` or of `H_e` in which the challenge of its experiment is embedded in one
epoch `t`:

- `𝓑_KEM` uses the public key and the ciphertext of its challenge as those of `t ∈ {e - 1, e}`,
  and derives the epoch key of `t` from its challenge key;
- `𝓑_KDF` is a PRF adversary against `P.kdfOK`, keyed by the KEM key: it makes one query, at
  `t ∈ {e - 1, e}`, and uses the answer as the epoch key of `t`;
- `𝓑_Auth` answers the challenge at `e` with its challenge key, and runs the authenticator
  operations on the state of `e` through its key-hiding oracles.

The epoch `t` is run without its KEM secrets, by the simulated instance of `Reduction.Relation`.

**Main result** (`hybrid_gap_eq_reductions`). Let `p_i := Pr[H_i = true]`. If the stream decoders
are sound, then

```text
p_0 - p_q = q · (4 Δ_KEM + 4 Δ_KDF + Δ_Auth),
```

where each `Δ` is the probability that the adversary outputs `true` in the branch `true` of its
experiment minus that in the branch `false`. `SPQR.Security` combines this identity with the
bound of `Security.Ideal`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace SPQR

open Chunked
open RatchetedAuthenticator (hiddenAuth)

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)

/-! ### Contexts, steps, and averages -/

/-- A *context* of the reductions, drawn by `sampleContext`. -/
structure Context (P : SPQR.Parameters ProbComp) (InitKey : Type) where
  /-- The challenge epoch. -/
  e : ℕ
  /-- The initial key. -/
  ik : InitKey
  /-- The dummy secrets. -/
  d : Dummies P

/-- The context sampler. The challenge epoch is uniform in `{1, …, q}`, and is `1` if `q = 0`. -/
def sampleContext (q : ℕ) : ProbComp (Context P InitKey) := do
  let e ← ToVCVio.epochChoice q
  let ik ← sampleInitKey
  let d ← sampleDummies
  pure ⟨e, ik, d⟩

/-- The probability that `game e d ik` returns `true` at a fixed epoch `e`, for
`ik ← sampleInitKey` and `d ← sampleDummies`. -/
private noncomputable def gameProb (game : ℕ → Dummies P → InitKey → ProbComp Bool) (e : ℕ) : ℝ :=
  (Pr{let x ← (do
    let ik ← sampleInitKey
    let d ← sampleDummies
    game e d ik)}[x = true]).toReal

/-- The probability that `game e d ik` returns `true` for a context
`(e, ik, d) ← sampleContext q`. -/
private noncomputable def contextProb (q : ℕ) (game : ℕ → Dummies P → InitKey → ProbComp Bool) :
    ℝ :=
  (Pr{let y ← (do
    let ctx ← sampleContext sampleInitKey q
    game ctx.e ctx.d ctx.ik)}[y = true]).toReal

/-- The average over the four pairs `(x, prev)` of the probability, for a sampled context, that
`game x prev` returns `true` if `x = false` and `false` if `x = true`. -/
private noncomputable def stepAverage (q : ℕ)
    (game : Bool → Bool → ℕ → Dummies P → InitKey → ProbComp Bool) : ℝ :=
  4⁻¹ * ∑ prev : Bool, (contextProb sampleInitKey q (game false prev) +
    (1 - contextProb sampleInitKey q (game true prev)))

/-- If two differences of acceptance probabilities are equal for every initial key and all dummy
secrets, then the corresponding differences of `gameProb` are equal. -/
private theorem gameProb_sub_eq_of_forall (G₁ G₂ G₃ G₄ : ℕ → Dummies P → InitKey → ProbComp Bool)
    (e : ℕ) (h : ∀ ik d, (Pr{let x ← G₁ e d ik}[x = true]).toReal -
      (Pr{let x ← G₂ e d ik}[x = true]).toReal =
      (Pr{let x ← G₃ e d ik}[x = true]).toReal - (Pr{let x ← G₄ e d ik}[x = true]).toReal) :
    gameProb sampleInitKey G₁ e - gameProb sampleInitKey G₂ e =
      gameProb sampleInitKey G₃ e - gameProb sampleInitKey G₄ e := by
  unfold gameProb
  exact toReal_prEvent_bind_sub_eq_of_forall sampleInitKey _ _ _ _ (· = true) fun ik _ =>
    toReal_prEvent_bind_sub_eq_of_forall sampleDummies _ _ _ _ (· = true) fun d _ => h ik d

/-- If two games accept equally often for every initial key and all dummy secrets, then their
values of `gameProb` are equal. -/
private theorem gameProb_congr (G₁ G₂ : ℕ → Dummies P → InitKey → ProbComp Bool) (e : ℕ)
    (h : ∀ ik d, Pr{let x ← G₁ e d ik}[x = true] = Pr{let x ← G₂ e d ik}[x = true]) :
    gameProb sampleInitKey G₁ e = gameProb sampleInitKey G₂ e := by
  unfold gameProb
  congr 1
  exact OracleComp.prEvent_bind_congr_of_support' _ _ fun ik _ =>
    OracleComp.prEvent_bind_congr_of_support' _ _ fun d _ => h ik d

/-- The sum of `gameProb game e` over the epochs `e = 1, …, q` is `q · contextProb q game`: a
context draws its epoch uniformly from these epochs. -/
private theorem sum_gameProb_eq (q : ℕ) (game : ℕ → Dummies P → InitKey → ProbComp Bool) :
    ∑ i ∈ Finset.range q, gameProb sampleInitKey game (i + 1) =
      (q : ℝ) * contextProb sampleInitKey q game := by
  by_cases hq : q = 0
  · subst q; simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_mul]
  have h : contextProb sampleInitKey q game =
      (q : ℝ)⁻¹ * ∑ i : Fin q, gameProb sampleInitKey game (i.val + 1) := by
    simp only [contextProb, sampleContext, bind_assoc, pure_bind]
    exact ToVCVio.toReal_prEvent_epochChoice_bind q hq _ (· = true)
  rw [h, ← Fin.sum_univ_eq_sum_range (fun i => gameProb sampleInitKey game (i + 1)) q,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hq), one_mul]

/-- Negating the output of `g` complements its acceptance probability. -/
private theorem toReal_prEvent_not_map (g : ProbComp Bool) :
    (Pr{let y ← (! ·) <$> g}[y = true]).toReal = 1 - (Pr{let y ← g}[y = true]).toReal := by
  rw [ToVCVio.prEvent_true_not_map g,
    ENNReal.toReal_sub_of_le (prEvent_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- A *step* of the reductions, drawn by `sampleStep`. -/
structure Step (P : SPQR.Parameters ProbComp) (InitKey : Type) where
  /-- The version of the challenge at `ctx.e`: `false` for `real`, `true` for `random`. -/
  x : Bool
  /-- The embedding position: `true` for the epoch `ctx.e - 1`, `false` for `ctx.e`. -/
  prev : Bool
  /-- The sampled context. -/
  ctx : Context P InitKey

/-- The epoch at which the step `s` embeds its key. -/
def Step.epoch (s : Step P InitKey) : ℕ := if s.prev then s.ctx.e - 1 else s.ctx.e

/-- The step sampler: a uniform pair `(x, prev)` and a sampled context. -/
def sampleStep (q : ℕ) : ProbComp (Step P InitKey) := do
  let xp ← ($ᵗ (Bool × Bool) : ProbComp (Bool × Bool))
  let ctx ← sampleContext sampleInitKey q
  pure ⟨xp.1, xp.2, ctx⟩

/-- The acceptance probability of `f s` for `s ← sampleStep q` is the average, over the four pairs
`(x, prev)`, of that of `f ⟨x, prev, ctx⟩` for a sampled context `ctx`. -/
private theorem prEvent_sampleStep_bind_toReal (q : ℕ) (f : Step P InitKey → ProbComp Bool) :
    (Pr{let y ← (do let s ← sampleStep sampleInitKey q; f s)}[y = true]).toReal =
      4⁻¹ * ∑ x : Bool, ∑ prev : Bool, (Pr{let y ← (do
        let ctx ← sampleContext sampleInitKey q
        f ⟨x, prev, ctx⟩)}[y = true]).toReal := by
  simp only [sampleStep, bind_assoc, pure_bind]
  rw [prEvent_uniform_bind_toReal, Fintype.sum_prod_type]
  norm_num [Fintype.card_prod, Fintype.card_bool]

/-- If `g ⟨x, prev, ctx⟩` accepts as often as `game x prev` on `ctx`, the output of `g s` for
`s ← sampleStep q`, negated when `s.x = true`, is `true` with probability `stepAverage q game`. -/
private theorem prEvent_eq_stepAverage (q : ℕ) (g : Step P InitKey → ProbComp Bool)
    (game : Bool → Bool → ℕ → Dummies P → InitKey → ProbComp Bool)
    (h : ∀ x prev (ctx : Context P InitKey), Pr{let y ← g ⟨x, prev, ctx⟩}[y = true] =
      Pr{let y ← game x prev ctx.e ctx.d ctx.ik}[y = true]) :
    (Pr{let y ← (do
      let s ← sampleStep sampleInitKey q
      if s.x then (! ·) <$> g s else g s)}[y = true]).toReal =
    stepAverage sampleInitKey q game := by
  have hctx (x prev : Bool) : (Pr{let y ← (do
      let ctx ← sampleContext sampleInitKey q
      g ⟨x, prev, ctx⟩)}[y = true]).toReal = contextProb sampleInitKey q (game x prev) := by
    unfold contextProb
    congr 1
    exact OracleComp.prEvent_bind_congr_of_support' _ _ fun ctx _ => h x prev ctx
  rw [prEvent_sampleStep_bind_toReal, Finset.sum_comm, stepAverage]
  congr 1
  refine Finset.sum_congr rfl fun prev _ => ?_
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← map_bind, toReal_prEvent_not_map,
    hctx, add_comm]

/-- Drawing a sample that the game `G` does not use, after the key generation and the
encapsulation, preserves the acceptance probability. -/
private theorem prEvent_material_bind_unused {β : Type} (s : ProbComp β)
    (G : P.PK → P.C → P.K → ProbComp Bool) :
    Pr{let y ← (do
      let (pk, _) ← P.det.toKEM.keygen
      let (c, k) ← P.det.toKEM.encaps pk
      let _ ← s
      G pk c k)}[y = true] =
    Pr{let y ← (do
      let (pk, _) ← P.det.toKEM.keygen
      let (c, k) ← P.det.toKEM.encaps pk
      G pk c k)}[y = true] := by
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ⟨pk, _⟩ _ => ?_
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun ⟨c, k⟩ _ => ?_
  exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq _

/-! ### Step games and embedded-key games

A step game runs `adv` in `H_{e-1}` (version `real`) or in `H_e` (version `random`), stopped at
`e`, where one epoch `t ∈ {e - 1, e}` has a given public key, ciphertext, and epoch key. The
simulated instance of `Reduction.Relation` runs the epoch `t`.
-/

/-- The authenticator `auth` with its update at `e - 1` replaced by `hiddenState auth e ik κ`:
for `e ≥ 2` this update is keyed by `κ`, and for `e = 1` no reachable state performs it. -/
abbrev hybridAuth (e : ℕ) (ik : InitKey) (κ : P.EpochKey) :=
  authAt auth (e - 1) (hiddenState auth e ik κ)

section Games

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (adv : SecurityAdversary P AuthState)

/-- The simulated game at the epoch `e`: the stopped game of the simulated instance of `e` on
`pk`, `ct1`, `ct2`, with the update key `kUpd` and the challenge key `kStar`. -/
def simRun (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂)
    (kStar kUpd : P.EpochKey) : ProbComp Bool :=
  stoppedGame auth
    (securityImpl (simSchemeOf auth sampleInitKey e d pk ct1 ct2 (fun a => auth.update a e kUpd))
      (SCKAScheme.pinnedChallenge e kStar)) e adv ik

/-- The simulated game at the epoch `e` with oracle access to the key-hiding oracles: `simRun` over
`withHidden auth h e`, with every use of `h` a query (`securityImplQ`) and the challenge key
`kStar`. -/
def simRunQ (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂)
    (kStar : P.EpochKey) : HideComp P AuthState Bool :=
  stoppedRun (securityImplQ auth e (fun s => idealOps (simOps pk ct1 ct2 d e) s)
      (SCKAScheme.pinnedChallenge e kStar)) (SCKAScheme.isExposed e) adv (initState auth ik)

/-- Answered by the hidden authenticator `h`, `simRunQ` is `simRun` over `withHidden auth h e`. The
update key of `simRun` plays no role there, since the update at `e` is the update oracle. -/
theorem simulateQ_simRunQ
    (h : RatchetedAuthenticator.HiddenAuth AuthState P.det.PKheader (P.det.C₁ × P.det.C₂)
      P.Mac) (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂)
    (kStar : P.EpochKey) :
    simulateQ h.queryImpl (simRunQ auth adv e d ik pk ct1 ct2 kStar) =
      simRun (withHidden auth h e) sampleInitKey adv e d ik pk ct1 ct2 kStar kStar := by
  unfold simRunQ simRun stoppedGame simSchemeOf
  rw [simulateQ_stoppedRun, mapStateTBase_securityImplQ auth e h sampleInitKey,
    authAt_withHidden_update]
  rfl

/-- The simulated game at the preceding epoch, in version `x`: the game of the simulated instance
of `e - 1` on `pk`, `ct1`, `ct2`, stopped at `e`, with the update key `k`. -/
def prevGame (x : Bool) (e : ℕ) (d : Dummies P) (ik : InitKey) (pk : P.PK) (ct1 : P.det.C₁)
    (ct2 : P.det.C₂) (k : P.EpochKey) : ProbComp Bool :=
  if e = 1 then pure false else
  stoppedGame auth
    (securityImpl
      (simSchemeOf auth sampleInitKey (e - 1) d pk ct1 ct2 (fun a => auth.update a (e - 1) k))
      (SCKAScheme.challOf (SCKAScheme.adjacentMode e x))) e adv ik

/-- The step game of `s`, which embeds the epoch key `w` at `s.epoch` on `pk` and `c`. -/
def stepGame (s : Step P InitKey) (pk : P.PK) (c : P.C) (w : P.EpochKey) : ProbComp Bool :=
  if s.prev then
    prevGame auth sampleInitKey adv s.x s.ctx.e s.ctx.d s.ctx.ik pk (P.det.splitC c).1
      (P.det.splitC c).2 w
  else do
    let kStar ← if s.x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure w
    let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
    simRun (hybridAuth auth s.ctx.e s.ctx.ik κ) sampleInitKey adv s.ctx.e s.ctx.d s.ctx.ik pk
      (P.det.splitC c).1 (P.det.splitC c).2 kStar w

/-- The output of the step game of `s`, negated in version `random` (`s.x = true`). -/
def stepOutput (s : Step P InitKey) (pk : P.PK) (c : P.C) (w : P.EpochKey) : ProbComp Bool :=
  if s.x then (! ·) <$> stepGame auth sampleInitKey adv s pk c w
  else stepGame auth sampleInitKey adv s pk c w

end Games

/-- The source of the epoch key that `embeddedGame` embeds at an epoch `t`. -/
private inductive KeySource where
  /-- The key `P.kdfOK k t` derived from the encapsulated KEM key `k`. -/
  | encaps
  /-- The key `P.kdfOK r t` derived from an independent uniform KEM key `r`. -/
  | randKem
  /-- A uniform epoch key. -/
  | unif

/-- The epoch key that the source `src` embeds at epoch `t`, for the encapsulated key `k`. -/
private def KeySource.sampleKey [SampleableType P.K] [SampleableType P.EpochKey]
    (src : KeySource) (k : P.K) (t : ℕ) : ProbComp P.EpochKey :=
  match src with
  | .encaps => pure (P.kdfOK k t)
  | .randKem => (P.kdfOK · t) <$> ($ᵗ P.K : ProbComp P.K)
  | .unif => ($ᵗ P.EpochKey : ProbComp P.EpochKey)

section HybridGap

variable (hSound : P.DecodersSound)
  [DecidableEq P.EpochKey] [SampleableType P.EpochKey] [SampleableType P.K]
  (adv : SecurityAdversary P AuthState)

/-- The embedded-key game `E_e(src, x, t)`, with `t = e - 1` if `prev` and `t = e` otherwise. -/
private def embeddedGame (src : KeySource) (x prev : Bool) (e : ℕ) (d : Dummies P)
    (ik : InitKey) : ProbComp Bool := do
  let (pk, _) ← P.det.toKEM.keygen
  let (c, k) ← P.det.toKEM.encaps pk
  let w ← src.sampleKey (P := P) k (if prev then e - 1 else e)
  stepGame auth sampleInitKey adv ⟨x, prev, ⟨e, ik, d⟩⟩ pk c w

include hSound

omit [SampleableType P.K] in
/-- For a possible `kemMat`, the stopped pinned game of version `x` accepts as often as `simRun`
with update key `kemMat.epochKey e` and challenge key that key (`real`) or uniform (`random`). -/
private theorem stoppedGame_pinned_eq_simRun {e : ℕ} (he : 0 < e) (x : Bool) (d : Dummies P)
    (ik : InitKey) (kemMat : KEMMaterial P) (hm : kemMat ∈ support sampleMaterial) :
    Pr{let y ← stoppedGame auth (pinnedImpl auth sampleInitKey e (some kemMat.kg) (some kemMat.enc)
        (SCKAScheme.adjacentMode e x)) e adv ik}[y = true] =
      Pr{let y ← (do
          let kStar ← if x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure (kemMat.epochKey e)
          simRun auth sampleInitKey adv e d ik kemMat.pk kemMat.ct1 kemMat.ct2 kStar
            (kemMat.epochKey e))}[y = true] := by
  cases x
  · -- Under the pinned invariant, every key recorded at `e` is `kemMat.epochKey e`.
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, simRun]
    rw [prEvent_stoppedRun_sim_eq_honest_pinned auth sampleInitKey hSound e d kemMat hm
      (kemMat.epochKey e) adv ik]
    refine prEvent_stoppedRun_eq_of_query_eq _ _ _
      (PinnedInv auth (some kemMat.kg.1) (some kemMat.enc.1) e)
      (honestImpl_preservesInv auth sampleInitKey hSound e kemMat hm _
        (SCKAScheme.pinnedChallenge_recordsChallenges e _))
      (fun t s hs => (SCKAScheme.securityImplAt_pinnedChallenge_eq_recorded e (kemMat.epochKey e)
        (honestSchemeOf auth sampleInitKey e kemMat) (vuln P AuthState) (vuln P AuthState)
        t s (fun k hk => hk.elim
          (fun h => PinnedInv.keys_eq auth hs true h)
          (fun h => PinnedInv.keys_eq auth hs false h))).symm)
      adv _ (pinnedInv_initState auth _ _ e ik)
  · -- A uniform key drawn in advance for the challenge at `e` is used at most once.
    simp only [↓reduceIte, simRun]
    change Pr{let y ← stoppedGame auth (SCKAScheme.modeImpl
      (honestSchemeOf auth sampleInitKey e kemMat) (vuln P AuthState) (vuln P AuthState)
      (SCKAScheme.adjacentMode e true)) e adv ik}[y = true] = _
    rw [← SCKAScheme.stoppedRun_pinnedChallenge_sample_eq e
      (honestSchemeOf auth sampleInitKey e kemMat)
      (vuln P AuthState) (vuln P AuthState) he adv (initState auth ik)]
    exact OracleComp.prEvent_bind_congr_of_support' _ _ fun k _ =>
      (prEvent_stoppedRun_sim_eq_honest_pinned auth sampleInitKey hSound e d kemMat hm k adv
        ik).symm

/-- For `0 < e`, the stopped hybrid `S_e^x` over `hybridAuth auth e ik κ`, for a uniform `κ`,
accepts as often as the embedded-key game `E_e(encaps, x, e)`. -/
private theorem stoppedHybrid_hybridAuth_eq_embedded {e : ℕ} (he : 0 < e) (x : Bool)
    (d : Dummies P) (ik : InitKey) :
    Pr{let y ← (do
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      stoppedHybridExp (hybridAuth auth e ik κ) sampleInitKey adv
        (if x then e else e - 1) e ik)}[y = true] =
    Pr{let y ← embeddedGame auth sampleInitKey adv .encaps x false e d ik}[y = true] := by
  calc _ = Pr{let y ← (do
        let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
        let kemMat ← sampleMaterial
        let kStar ← if x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure (kemMat.epochKey e)
        simRun (hybridAuth auth e ik κ) sampleInitKey adv e d ik kemMat.pk kemMat.ct1
          kemMat.ct2 kStar (kemMat.epochKey e))}[y = true] := by
        -- Draw the KEM material of `e` in advance, then simulate `e` from its public values.
        refine OracleComp.prEvent_bind_congr_of_support' _ _ fun κ _ => ?_
        rw [stoppedHybridExp, show SCKAScheme.hybridMode (if x then e else e - 1) =
            SCKAScheme.adjacentMode e x from rfl,
          ← stoppedRun_material_deferred (hybridAuth auth e ik κ) sampleInitKey hSound e
            (Or.inl rfl) _ adv ik]
        exact OracleComp.prEvent_bind_congr_of_support' _ _ fun kemMat hm =>
          stoppedGame_pinned_eq_simRun (hybridAuth auth e ik κ) sampleInitKey hSound adv he x d
            ik kemMat hm
    _ = Pr{let y ← (do
        let kemMat ← sampleMaterial
        let kStar ← if x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure (kemMat.epochKey e)
        let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
        simRun (hybridAuth auth e ik κ) sampleInitKey adv e d ik kemMat.pk kemMat.ct1
          kemMat.ct2 kStar (kemMat.epochKey e))}[y = true] := by
        rw [(OracleComp.EvalDistEq.bind_bind_swap _ _ _).prEvent_eq]
        refine OracleComp.prEvent_bind_congr_of_support' _ _ fun kemMat _ => ?_
        cases x
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        · simp only [↓reduceIte]
          exact (OracleComp.EvalDistEq.bind_bind_swap _ _ _).prEvent_eq _
    _ = _ := by
        -- The public values and the key of the material are a fresh key pair and encapsulation.
        have h := sampleMaterial_bind_challenge (fun pk ct1 ct2 k => do
          let kStar ← if x then ($ᵗ P.EpochKey : ProbComp P.EpochKey) else pure (P.kdfOK k e)
          let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
          simRun (hybridAuth auth e ik κ) sampleInitKey adv e d ik pk ct1 ct2 kStar (P.kdfOK k e))
        simp only [embeddedGame, KeySource.sampleKey, stepGame, Bool.false_eq_true, ↓reduceIte,
          pure_bind, KEMMaterial.epochKey] at h ⊢
        rw [h]

omit [SampleableType P.K] in
/-- For `e ≥ 2`, the stopped hybrid `S_e^x` over `auth` accepts as often as `prevGame x` on a
sampled KEM material of `e - 1`, with the update at `e - 1` keyed by its epoch key. -/
private theorem stoppedHybrid_eq_prevGame {e : ℕ} (he : 2 ≤ e) (x : Bool) (d : Dummies P)
    (ik : InitKey) :
    Pr{let y ← stoppedHybridExp auth sampleInitKey adv (if x then e else e - 1) e ik}[y = true] =
      Pr{let y ← (do
          let kemMat ← sampleMaterial
          prevGame auth sampleInitKey adv x e d ik kemMat.pk kemMat.ct1 kemMat.ct2
            (kemMat.epochKey (e - 1)))}[y = true] := by
  have he1 : e ≠ 1 := by omega
  have hsucc : e - 1 + 1 = e := by omega
  have hmode : SCKAScheme.adjacentMode e x (e - 1) = true := by
    simp only [SCKAScheme.adjacentMode_apply, tsub_pos_iff_lt, tsub_lt_self_iff, Order.lt_one_iff,
        and_true, Bool.decide_and, Bool.decide_or, Bool.decide_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true]; omega
  -- Draw the KEM material of `e - 1` in advance, then simulate `e - 1` from its public values.
  rw [stoppedHybridExp, show SCKAScheme.hybridMode (if x then e else e - 1) =
      SCKAScheme.adjacentMode e x from rfl,
    ← stoppedRun_material_deferred auth sampleInitKey hSound (e - 1) (e' := e)
      (Or.inr hsucc.symm) _ adv ik]
  refine OracleComp.prEvent_bind_congr_of_support' _ _ fun kemMat hm => ?_
  have hsim := prEvent_stoppedRun_sim_eq_honest_challOf auth sampleInitKey hSound (e - 1) d
    kemMat hm (SCKAScheme.adjacentMode e x) hmode adv ik
  simp only [hsucc] at hsim
  simp only [prevGame, he1, ↓reduceIte]
  exact hsim.symm

omit hSound [SampleableType P.K] in
/-- For `e ≥ 2`, the preceding-epoch game over `hybridAuth auth e ik κ` is, for every update key
`k`, the preceding-epoch game over `auth` with the update at `e - 1` keyed by `κ`. -/
private theorem prevGame_hybridAuth {e : ℕ} (he : 2 ≤ e) (x : Bool) (d : Dummies P)
    (ik : InitKey) (κ k : P.EpochKey) (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂) :
    prevGame (hybridAuth auth e ik κ) sampleInitKey adv x e d ik pk ct1 ct2 k =
      prevGame auth sampleInitKey adv x e d ik pk ct1 ct2 κ := by
  have he1 : e ≠ 1 := by omega
  have hH : hiddenState auth e ik κ = fun a => auth.update a (e - 1) κ :=
    funext fun a => by simp only [hiddenState, he1, ↓reduceIte]
  have hupd : (fun a => (hybridAuth auth e ik κ).update a (e - 1) k) =
      hiddenState auth e ik κ := funext fun a => by simp only [hybridAuth, authAt_update_self]
  have hscheme : simSchemeOf (hybridAuth auth e ik κ) sampleInitKey (e - 1) d pk ct1 ct2
      (fun a => (hybridAuth auth e ik κ).update a (e - 1) k) =
      simSchemeOf auth sampleInitKey (e - 1) d pk ct1 ct2 (fun a => auth.update a (e - 1) κ) := by
    rw [hupd]; funext s; simp only [simSchemeOf, hybridAuth, authAt_authAt, hH]
  simp only [prevGame, he1, ↓reduceIte, hscheme]
  rfl

/-- For `e = i + 1` and uniform `κ`, `S_e^x` over `auth` and over `hybridAuth auth e ik κ` have the
same difference in acceptance probability as `E_e(encaps, x, e - 1)` and `E_e(unif, x, e - 1)`. -/
private theorem stoppedHybrid_sub_hybridAuth_eq (i : ℕ) (x : Bool) (d : Dummies P)
    (ik : InitKey) :
    (Pr{let y ← (stoppedHybridExp auth sampleInitKey adv (if x then i + 1 else i) (i + 1)
      ik)}[y = true]).toReal -
    (Pr{let y ← (do
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      stoppedHybridExp (hybridAuth auth (i + 1) ik κ) sampleInitKey adv
        (if x then i + 1 else i) (i + 1) ik)}[y = true]).toReal =
    (Pr{let y ←
      embeddedGame auth sampleInitKey adv .encaps x true (i + 1) d ik}[y = true]).toReal -
    (Pr{let y ←
      embeddedGame auth sampleInitKey adv .unif x true (i + 1) d ik}[y = true]).toReal := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hA (κ : P.EpochKey) := prEvent_stoppedRun_idealImpl_authAt_zero auth sampleInitKey
      hSound (hiddenState auth 1 ik κ)
      (SCKAScheme.hybridMode (if x then 1 else 0)) (SCKAScheme.isExposed 1) adv ik
    have hκ : Pr{let y ← (do
        let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
        stoppedHybridExp (hybridAuth auth (0 + 1) ik κ) sampleInitKey adv
          (if x then 0 + 1 else 0) (0 + 1) ik)}[y = true] =
        Pr{let y ← (stoppedHybridExp auth sampleInitKey adv (if x then 0 + 1 else 0) (0 + 1)
          ik)}[y = true] := by
      rw [← (OracleComp.EvalDistEq.bind_const ($ᵗ P.EpochKey : ProbComp P.EpochKey)
        (stoppedHybridExp auth sampleInitKey adv (if x then 0 + 1 else 0) (0 + 1) ik)).prEvent_eq]
      exact OracleComp.prEvent_bind_congr_of_support' _ _ fun κ _ => hA κ
    have hz (src : KeySource) :
        Pr{let y ← embeddedGame auth sampleInitKey adv src x true (0 + 1) d ik}[y = true] = 0 := by
      refine (OracleComp.prEvent_eq_zero_iff _ _).2 fun y hy => ?_
      simp only [embeddedGame, stepGame, prevGame, show 0 + 1 = 1 from rfl, ↓reduceIte,
        mem_support_bind_iff, mem_support_pure_iff] at hy
      rcases hy with ⟨_, -, _, -, _, -, rfl⟩
      exact Bool.false_ne_true
    rw [hκ, hz .encaps, hz .unif]
    ring
  · have he : 2 ≤ i + 1 := by omega
    -- Over `auth`, the update at `e - 1` is keyed by the encapsulated key of the material.
    have h1 : Pr{let y ← (stoppedHybridExp auth sampleInitKey adv (if x then i + 1 else i) (i + 1)
        ik)}[y = true] =
        Pr{let y ← embeddedGame auth sampleInitKey adv .encaps x true (i + 1) d ik}[y = true] := by
      have h := stoppedHybrid_eq_prevGame auth sampleInitKey hSound adv he x d ik
      have hmat := sampleMaterial_bind_challenge (fun pk ct1 ct2 k =>
        prevGame auth sampleInitKey adv x (i + 1) d ik pk ct1 ct2 (P.kdfOK k i))
      simp only [Nat.add_sub_cancel, KEMMaterial.epochKey] at h
      simp only [embeddedGame, KeySource.sampleKey, stepGame, ↓reduceIte, pure_bind,
        Nat.add_sub_cancel]
      rw [h, hmat]
    -- Over `hybridAuth`, it is keyed by the uniform key `κ`.
    have h2 : Pr{let y ← (do
        let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
        stoppedHybridExp (hybridAuth auth (i + 1) ik κ) sampleInitKey adv
          (if x then i + 1 else i) (i + 1) ik)}[y = true] =
      Pr{let y ← embeddedGame auth sampleInitKey adv .unif x true (i + 1) d ik}[y = true] := by
      calc _ = Pr{let y ← (do
            let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
            let kemMat ← sampleMaterial
            prevGame auth sampleInitKey adv x (i + 1) d ik kemMat.pk kemMat.ct1
              kemMat.ct2 κ)}[y = true] :=
            OracleComp.prEvent_bind_congr_of_support' _ _ fun κ _ => by
              have h := stoppedHybrid_eq_prevGame (hybridAuth auth (i + 1) ik κ) sampleInitKey
                hSound adv he x d ik
              simp only [prevGame_hybridAuth auth sampleInitKey adv he] at h
              simpa only [map_bind, add_tsub_cancel_right] using h
        _ = Pr{let y ← (do
            let kemMat ← sampleMaterial
            let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
            prevGame auth sampleInitKey adv x (i + 1) d ik kemMat.pk kemMat.ct1
              kemMat.ct2 κ)}[y = true] :=
            (OracleComp.EvalDistEq.bind_bind_swap _ _ _).prEvent_eq _
        _ = _ := by
            have h := sampleMaterial_bind_challenge (fun pk ct1 ct2 (_ : P.K) => do
              let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
              prevGame auth sampleInitKey adv x (i + 1) d ik pk ct1 ct2 κ)
            simp only [embeddedGame, KeySource.sampleKey, stepGame, ↓reduceIte] at h ⊢
            rw [h]
    rw [h1, h2]

/-- The difference between the adjacent ideal hybrids `H_i` and `H_e`, for `e = i + 1`, as a signed
sum of three differences between embedded-key games at `e`. -/
private theorem idealExp_gap_eq (i : ℕ) :
    let e := i + 1
    let p (j : ℕ) :=
      (Pr{let x ← idealExp auth sampleInitKey (SCKAScheme.hybridMode j) adv}[x = true]).toReal
    let accept (src : KeySource) (x prev : Bool) :=
      gameProb sampleInitKey (embeddedGame auth sampleInitKey adv src x prev) e
    p i - p e = (accept .encaps false true - accept .unif false true) +
      (accept .encaps false false - accept .encaps true false) -
      (accept .encaps true true - accept .unif true true) := by
  intro e p accept
  let stopped (j e : ℕ) (_ : Dummies P) (ik : InitKey) :=
    stoppedHybridExp auth sampleInitKey adv j e ik
  let hidden (j e : ℕ) (_ : Dummies P) (ik : InitKey) : ProbComp Bool := do
    let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
    stoppedHybridExp (hybridAuth auth e ik κ) sampleInitKey adv j e ik
  have hstop : p i - p e =
      gameProb sampleInitKey (stopped i) e - gameProb sampleInitKey (stopped e) e := by
    dsimp only [p, e, idealExp, gameProb, stopped]
    refine toReal_prEvent_bind_sub_eq_of_forall sampleInitKey _ _ _ _ (· = true) fun ik _ => ?_
    rw [(OracleComp.EvalDistEq.bind_const sampleDummies
        (stoppedHybridExp auth sampleInitKey adv i (i + 1) ik)).prEvent_eq,
      (OracleComp.EvalDistEq.bind_const sampleDummies
        (stoppedHybridExp auth sampleInitKey adv (i + 1) (i + 1) ik)).prEvent_eq]
    have hgap := SCKAScheme.hybridImpl_signed_gap_stop_eq (idealSchemeOf auth sampleInitKey)
      (vuln P AuthState) (vuln P AuthState) i adv (initState auth ik)
      (by simp only [initState, SCKAScheme.initGameState, disjoint_self, Finset.bot_eq_empty])
    simpa only [neg_sub, stoppedHybridExp] using congrArg Neg.neg hgap
  have hprev (x : Bool) :
      gameProb sampleInitKey (stopped (if x then e else i)) e -
        gameProb sampleInitKey (hidden (if x then e else i)) e =
      accept .encaps x true - accept .unif x true :=
    gameProb_sub_eq_of_forall sampleInitKey _ _ _ _ e fun ik d =>
      stoppedHybrid_sub_hybridAuth_eq auth sampleInitKey hSound adv i x d ik
  have hchal (x : Bool) :
      gameProb sampleInitKey (hidden (if x then e else i)) e = accept .encaps x false :=
    gameProb_congr sampleInitKey _ _ e fun ik d => by
      dsimp only [hidden, e]
      have h := stoppedHybrid_hybridAuth_eq_embedded auth sampleInitKey hSound adv (Nat.succ_pos i)
        x d ik
      cases x <;> simpa only [Bool.false_eq_true, ↓reduceIte, map_bind, Nat.succ_eq_add_one,
          add_tsub_cancel_right] using h
  have hr0 := hchal false
  have hr1 := hchal true
  have hp0 := hprev false
  have hp1 := hprev true
  simp only [Bool.false_eq_true, ↓reduceIte] at hr0 hr1 hp0 hp1
  linarith

end HybridGap

/-! ### The three reductions -/

section Reductions

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (adv : SecurityAdversary P AuthState) (q : ℕ)

/-- The IND-CPA adversary `𝓑_KEM` against `P.det.toKEM`. On a public key `pk`, it draws a step
`s ← sampleStep q`. On a challenge `(c, k)`, it returns `stepOutput s pk c (P.kdfOK k s.epoch)`. -/
-- ANCHOR: kemReduction
def kemReduction : P.det.toKEM.IND_CPA_Adversary where
  State := Step P InitKey × P.PK
  preChallenge pk := do
    let s ← sampleStep sampleInitKey q
    pure (s, pk)
  postChallenge st c k := stepOutput auth sampleInitKey adv st.1 st.2 c (P.kdfOK k st.1.epoch)
-- ANCHOR_END: kemReduction

/-- The one-query PRF adversary `𝓑_KDF` against `P.kdfOK`. It draws a step `s ← sampleStep q`,
a key pair `(pk, _)`, and an encapsulation `(c, _)` under `pk`, and queries its function oracle at
`s.epoch`. On the answer `y`, it returns `stepOutput s pk c y`. -/
-- ANCHOR: kdfReduction
def kdfReduction : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  PRFScheme.oneQuery
    (do
      let s ← sampleStep sampleInitKey q
      let (pk, _) ← P.det.toKEM.keygen
      let (c, _) ← P.det.toKEM.encaps pk
      pure (s.epoch, (s, pk, c)))
    fun st y => stepOutput auth sampleInitKey adv st.1 st.2.1 st.2.2 y
-- ANCHOR_END: kdfReduction

/-- The key-hiding adversary `𝓑_Auth` against `auth`. It draws a context `(e, ik, d)`, a key pair
`(pk, _)`, and an encapsulation `(c, _)`, and chooses the epoch `e - 1`. On a challenge key `y`, it
runs `simRunQ` at `e` with challenge key `y`, querying the key-hiding oracles wherever the
simulated game uses the authenticator state of `e`. -/
-- ANCHOR: authReduction
def authReduction : RatchetedAuthenticator.AuthHideAdversary P.EpochKey AuthState P.det.PKheader
    (P.det.C₁ × P.det.C₂) P.Mac where
  State := Context P InitKey × P.PK × P.C
  context := do
    let ctx ← sampleContext sampleInitKey q
    let (pk, _) ← P.det.toKEM.keygen
    let (c, _) ← P.det.toKEM.encaps pk
    pure (ctx.e - 1, (ctx, pk, c))
  guess st y :=
    simRunQ auth adv st.1.e st.1.d st.1.ik st.2.1 (P.det.splitC st.2.2).1 (P.det.splitC st.2.2).2 y
-- ANCHOR_END: authReduction

section Expectations

variable [SampleableType P.K]

/-- The step game of `s` on a fresh key pair and encapsulation `(c, k)`, embedding the epoch key
`P.kdfOK k s.epoch` if `b = true`, and that of a uniform KEM key if `b = false`. -/
private def kemStep (b : Bool) (s : Step P InitKey) : ProbComp Bool := do
  let (pk, _) ← P.det.toKEM.keygen
  let (c, k) ← P.det.toKEM.encaps pk
  let r ← ($ᵗ P.K : ProbComp P.K)
  stepGame auth sampleInitKey adv s pk c (P.kdfOK (if b then k else r) s.epoch)

/-- In the IND-CPA experiment with bit `b`, `kemReduction` outputs `true` with probability
`stepAverage q` of the embedded-key games of source `encaps` if `b = true`, else `randKem`. -/
private theorem kemReduction_prEvent_toReal (b : Bool) :
    (Pr{let y ← (P.det.toKEM.IND_CPA_Experiment ProbCompRuntime.probComp
      (kemReduction auth sampleInitKey adv q) b)}[y = true]).toReal =
    stepAverage sampleInitKey q
      (embeddedGame auth sampleInitKey adv (if b then .encaps else .randKem)) := by
  have hexp : Pr{let y ← (P.det.toKEM.IND_CPA_Experiment ProbCompRuntime.probComp
      (kemReduction auth sampleInitKey adv q) b)}[y = true] =
      Pr{let y ← (do
        let s ← sampleStep sampleInitKey q
        if s.x then (! ·) <$> kemStep auth sampleInitKey adv b s
        else kemStep auth sampleInitKey adv b s)}[y = true] := by
    rw [← KEMScheme.indCPAExpProb_prEvent_true_eq]
    simp only [KEMScheme.indCPAExpProb, KEMScheme.indCPAPrefix, kemReduction, bind_assoc,
      pure_bind]
    rw [(OracleComp.EvalDistEq.bind_bind_swap P.det.toKEM.keygen (sampleStep sampleInitKey q)
      _).prEvent_eq]
    refine OracleComp.prEvent_bind_congr_of_support' _ _ fun s _ => ?_
    cases hx : s.x <;> simp only [stepOutput, hx, Bool.false_eq_true, ↓reduceIte, map_bind, kemStep,
        Functor.map_map, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [hexp]
  apply prEvent_eq_stepAverage
  intro x prev ctx
  cases b
  · simp only [kemStep, Bool.false_eq_true, ↓reduceIte, Step.epoch, map_bind, embeddedGame,
      KeySource.sampleKey, bind_map_left]
  · exact prEvent_material_bind_unused ($ᵗ P.K) fun pk c k =>
      stepGame auth sampleInitKey adv ⟨x, prev, ctx⟩ pk c
        (P.kdfOK k (Step.epoch ⟨x, prev, ctx⟩))

/-- In the PRF experiment for `P.kdfOK`, `kdfReduction` outputs `true` with probability
`stepAverage q` of the embedded-key games of source `randKem` if `real = true`, else `unif`. -/
private theorem kdfReduction_prEvent_toReal (real : Bool) :
    (Pr{let y ← (PRFScheme.prfExperiment P.kdfPRF
      (kdfReduction auth sampleInitKey adv q) real)}[y = true]).toReal =
    stepAverage sampleInitKey q
      (embeddedGame auth sampleInitKey adv (if real then .randKem else .unif)) := by
  let G : Step P InitKey → ProbComp Bool := fun s => do
    let (pk, _) ← P.det.toKEM.keygen
    let (c, _) ← P.det.toKEM.encaps pk
    if real then do
      let k ← ($ᵗ P.K : ProbComp P.K)
      stepGame auth sampleInitKey adv s pk c (P.kdfOK k s.epoch)
    else do
      let u ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      stepGame auth sampleInitKey adv s pk c u
  have hexp : Pr{let y ← (PRFScheme.prfExperiment P.kdfPRF
      (kdfReduction auth sampleInitKey adv q) real)}[y = true] =
      Pr{let y ← (do
        let s ← sampleStep sampleInitKey q
        if s.x then (! ·) <$> G s else G s)}[y = true] := by
    simp only [kdfReduction, PRFScheme.prEvent_prfExperiment_oneQuery, Parameters.kdfPRF,
      bind_assoc, pure_bind]
    refine OracleComp.prEvent_bind_congr_of_support' _ _ fun s _ => ?_
    cases real <;> cases hx : s.x <;> simp only [Bool.false_eq_true, ↓reduceIte, stepOutput, hx,
        map_bind, G, Functor.map_map, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [hexp]
  apply prEvent_eq_stepAverage
  intro x prev ctx
  cases real <;> simp only [Bool.false_eq_true, ↓reduceIte, map_bind, embeddedGame,
      KeySource.sampleKey, G, Step.epoch, bind_map_left]

omit [SampleableType P.K] in
/-- `simRun` over `withHidden auth (hiddenAuth auth (e - 1) ik' κ u) e` from `ik` accepts as
often as over `hybridAuth auth e ik₀ κ` with update key `u` from `ik₀ := if e = 1 then ik' else ik`.
-/
private theorem prEvent_authGuess_eq {e : ℕ} (he : 0 < e) (d : Dummies P) (ik ik' : InitKey)
    (pk : P.PK) (c : P.C) (u y κ : P.EpochKey) :
    Pr{let x ← (simRun (withHidden auth (hiddenAuth auth (e - 1) ik' κ u) e)
      sampleInitKey adv e d ik pk (P.det.splitC c).1 (P.det.splitC c).2 y y)}[x = true] =
    Pr{let x ← (simRun (hybridAuth auth e (if e = 1 then ik' else ik) κ) sampleInitKey adv e d
      (if e = 1 then ik' else ik) pk (P.det.splitC c).1 (P.det.splitC c).2 y u)}[x = true] := by
  by_cases he1 : e = 1
  · subst he1
    exact prEvent_stoppedRun_withHidden auth (simOps pk (P.det.splitC c).1 (P.det.splitC c).2 d 1)
      sampleInitKey adv he ik' κ u y ik ik' (by simp only [hiddenMap, ↓reduceIte, hiddenState])
  · have hH : hiddenState auth e ik' κ = hiddenState auth e ik κ :=
      funext fun a => by simp only [hiddenState, he1, ↓reduceIte]
    simp only [he1, ↓reduceIte]
    unfold simRun simSchemeOf hybridAuth
    rw [← hH]
    exact prEvent_stoppedRun_withHidden auth (simOps pk (P.det.splitC c).1 (P.det.splitC c).2 d e)
      sampleInitKey adv he ik' κ u y ik ik (by simp only [hiddenMap, Ne.symm he1, ↓reduceIte,
          id_eq])

omit [DecidableEq P.EpochKey] [SampleableType P.K] in
/-- Two games that accept equally often for all values of the draws of the key-hiding experiment
of `authReduction` accept equally often over these draws. -/
private theorem prEvent_authShape_congr
    (X Y : InitKey → Dummies P → P.PK → P.C → InitKey → P.EpochKey → P.EpochKey → P.EpochKey →
      ProbComp Bool)
    (h : ∀ ik d pk c ik' u u' κ, Pr{let x ← X ik d pk c ik' u u' κ}[x = true] =
      Pr{let x ← Y ik d pk c ik' u u' κ}[x = true]) :
    Pr{let x ← (do
      let ik ← sampleInitKey; let d ← sampleDummies
      let (pk, _) ← P.det.toKEM.keygen; let (c, _) ← P.det.toKEM.encaps pk
      let ik' ← sampleInitKey
      let u ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let u' ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      X ik d pk c ik' u u' κ)}[x = true] =
    Pr{let x ← (do
      let ik ← sampleInitKey; let d ← sampleDummies
      let (pk, _) ← P.det.toKEM.keygen; let (c, _) ← P.det.toKEM.encaps pk
      let ik' ← sampleInitKey
      let u ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let u' ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      Y ik d pk c ik' u u' κ)}[x = true] := by
  apply OracleComp.prEvent_bind_congr_of_support'; rintro ik -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro d -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨pk, _⟩ -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨c, _⟩ -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro ik' -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro u -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro u' -
  apply OracleComp.prEvent_bind_congr_of_support'; rintro κ -
  exact h ik d pk c ik' u u' κ

omit [DecidableEq P.EpochKey] [SampleableType P.K] in
/-- For independent initial keys `ik, ik' ← sampleInitKey`, a game run on `ik'` if `e = 1` and
on `ik` otherwise accepts as often as the game run on `ik`. -/
private theorem prEvent_initKey_select (e : ℕ)
    (F : InitKey → Dummies P → P.PK → P.C → P.EpochKey → P.EpochKey → P.EpochKey →
      ProbComp Bool) :
    Pr{let x ← (do
      let ik ← sampleInitKey; let d ← sampleDummies
      let (pk, _) ← P.det.toKEM.keygen; let (c, _) ← P.det.toKEM.encaps pk
      let ik' ← sampleInitKey
      let u ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let u' ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      F (if e = 1 then ik' else ik) d pk c u u' κ)}[x = true] =
    Pr{let x ← (do
      let ik ← sampleInitKey; let d ← sampleDummies
      let (pk, _) ← P.det.toKEM.keygen; let (c, _) ← P.det.toKEM.encaps pk
      let u ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let u' ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      let κ ← ($ᵗ P.EpochKey : ProbComp P.EpochKey)
      F ik d pk c u u' κ)}[x = true] := by
  by_cases he1 : e = 1
  · simp only [he1, ↓reduceIte]
    rw [(OracleComp.EvalDistEq.bind_const _ _).prEvent_eq,
      (OracleComp.EvalDistEq.bind_bind_swap sampleInitKey sampleDummies _).prEvent_eq]
    apply OracleComp.prEvent_bind_congr_of_support'; rintro d -
    rw [(OracleComp.EvalDistEq.bind_bind_swap sampleInitKey P.det.toKEM.keygen _).prEvent_eq]
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨pk, _⟩ -
    dsimp only
    rw [(OracleComp.EvalDistEq.bind_bind_swap sampleInitKey (P.det.toKEM.encaps pk) _).prEvent_eq]
  · simp only [he1, ↓reduceIte]
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ik -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro d -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨pk, _⟩ -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨c, _⟩ -
    exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq _

/-- In the key-hiding experiment, `authReduction` outputs `true` with the probability that
`E_e(unif, x, e)` accepts on a sampled context, with `x = real` iff the experiment is real. -/
private theorem authReduction_prEvent_toReal (real : Bool) :
    (Pr{let y ← (auth.authHideExp sampleInitKey (authReduction auth sampleInitKey adv q)
      real)}[y = true]).toReal =
    contextProb sampleInitKey q (embeddedGame auth sampleInitKey adv .unif (!real) false) := by
  unfold contextProb
  congr 1
  unfold RatchetedAuthenticator.authHideExp RatchetedAuthenticator.authHideExpWithInitKey
  rw [(OracleComp.EvalDistEq.bind_bind_swap sampleInitKey
    (authReduction auth sampleInitKey adv q).context _).prEvent_eq]
  simp only [authReduction, sampleContext, bind_assoc, pure_bind,
    RatchetedAuthenticator.authHideImpl_eq_queryImpl, simulateQ_simRunQ auth sampleInitKey adv]
  apply OracleComp.prEvent_bind_congr_of_support'; rintro e he
  have he0 := ToVCVio.pos_of_mem_support_epochChoice he
  refine (prEvent_authShape_congr sampleInitKey
    (fun ik d pk c ik' u u' κ =>
      simRun (withHidden auth (hiddenAuth auth (e - 1) ik' κ u) e) sampleInitKey
        adv e d ik pk (P.det.splitC c).1 (P.det.splitC c).2 (if real then u else u')
        (if real then u else u'))
    (fun ik d pk c ik' u u' κ =>
      simRun (hybridAuth auth e (if e = 1 then ik' else ik) κ) sampleInitKey adv e d
        (if e = 1 then ik' else ik) pk (P.det.splitC c).1 (P.det.splitC c).2
        (if real then u else u') u)
    fun ik d pk c ik' u u' κ =>
      prEvent_authGuess_eq auth sampleInitKey adv he0 d ik ik' pk c u _ κ).trans ?_
  refine (prEvent_initKey_select sampleInitKey e (fun ik d pk c u u' κ =>
    simRun (hybridAuth auth e ik κ) sampleInitKey adv e d ik pk (P.det.splitC c).1
      (P.det.splitC c).2 (if real then u else u') u)).trans ?_
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, embeddedGame, KeySource.sampleKey,
      stepGame, Bool.not_false]
  · simp only [↓reduceIte, Bool.not_true, embeddedGame, KeySource.sampleKey, stepGame,
      Bool.false_eq_true, pure_bind]
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ik -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro d -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨pk, _⟩ -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro ⟨c, _⟩ -
    apply OracleComp.prEvent_bind_congr_of_support'; rintro u -
    exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq _

end Expectations

end Reductions

/-! ### The gap between the first and the last hybrid -/

section TotalGap

variable [DecidableEq P.EpochKey] [SampleableType P.EpochKey] [SampleableType P.K]

/-- If the stream decoders are sound, the ideal hybrids `H_i := idealExp (hybridMode i) adv` satisfy
`Pr[H_0 = true] - Pr[H_q = true] = q · (4 Δ_KEM + 4 Δ_KDF + Δ_Auth)`. Each `Δ` is the probability
that its adversary outputs `true` in the branch `true` of its experiment minus that in `false`. -/
theorem hybrid_gap_eq_reductions
    (hSound : P.DecodersSound)
    (adv : SecurityAdversary P AuthState) (q : ℕ) :
    let p (i : ℕ) :=
      (Pr{let x ← idealExp auth sampleInitKey (SCKAScheme.hybridMode i) adv}[x = true]).toReal
    let Δ (exp : Bool → ProbComp Bool) :=
      (Pr{let x ← exp true}[x = true]).toReal - (Pr{let x ← exp false}[x = true]).toReal
    let Δ_KEM := Δ (P.det.toKEM.IND_CPA_Experiment ProbCompRuntime.probComp
      (kemReduction auth sampleInitKey adv q))
    let Δ_KDF := Δ (PRFScheme.prfExperiment P.kdfPRF
      (kdfReduction auth sampleInitKey adv q))
    let Δ_Auth := Δ (auth.authHideExp sampleInitKey (authReduction auth sampleInitKey adv q))
    p 0 - p q = q * (4 * Δ_KEM + 4 * Δ_KDF + Δ_Auth) := by
  intro p Δ Δ_KEM Δ_KDF Δ_Auth
  rw [← Finset.sum_range_sub' p q]
  dsimp only [p, Δ_KEM, Δ_KDF, Δ_Auth, Δ]
  simp only [idealExp_gap_eq auth sampleInitKey hSound adv,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_gameProb_eq sampleInitKey q]
  rw [kemReduction_prEvent_toReal, kemReduction_prEvent_toReal, kdfReduction_prEvent_toReal,
    kdfReduction_prEvent_toReal, authReduction_prEvent_toReal, authReduction_prEvent_toReal]
  simp only [stepAverage, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    Bool.not_false]
  ring

end TotalGap

end SPQR
