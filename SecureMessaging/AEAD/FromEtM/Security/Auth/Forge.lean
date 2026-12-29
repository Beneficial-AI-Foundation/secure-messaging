/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.AEAD.FromEtM.Security.Auth.Defs
public import ToVCVio.ProgramLogic.Relational.IdenticalUntilBad
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# Encrypt-then-MAC — auth hop: forge-probability bound

The `game2' = game2` discard step and the chain bounding the instrumented bad-flag probability
by the forge reduction (`measureTVDist_authInst_le_probForge`,
`probForge_authInst_le_forgeReduction`, `forgeReduction_isQueryBoundP`).
-/

@[expose] public section

namespace EtM

open OracleSpec OracleComp ENNReal PRFScheme AEADScheme

variable {K_e K_m M AD C_e T : Type}
  [DecidableEq AD] [DecidableEq C_e] [DecidableEq T]
  [Inhabited C_e] [Inhabited T]
  [LenSampleable C_e] [SampleableType T]

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Step C of the auth hop: `game2'` (verify queries the RO then rejects unconditionally)
has the same output distribution as `game2` (rejects directly). The discarded verify RO query
reveals nothing, so removing it preserves the distribution
(`OracleComp.evalDistEq_simulateQ_run'_discardRO`, the RO-mediated discarded-query brick), lifted
through the skeleton. -/
theorem game2'_eq_game2
    (se : DetSymmEncAlg M K_e C_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) :
    Pr{let x ← game2' se adv}[x = true] = Pr{let x ← game2 se adv}[x = true] := by
  -- Fold the skeleton tail `let (b', _) ← run; return b'` to `run'`.
  -- Both games: `se.keygen` then the per-key skeleton run; descend through keygen.
  unfold game2' game2 etmGameSkeleton
  simp only [bind_pure_comp, ← StateT.run'_eq]
  refine prEvent_bind_congr se.keygen _ _ (· = true) (· = true) (fun ke => ?_)
  -- Per key, the two query implementations differ only in `decImpl`'s `verifyTag`: `game2'`
  -- makes a discarded random-oracle query at `(ad, c)` before rejecting, while `game2`
  -- rejects directly. Discarded-query removal gives equality in distribution.
  refine (OracleComp.evalDistEq_simulateQ_run'_discardRO
    (D := AD × C_e) (R := T) _ _ ?h₁ ?hstep adv none ∅).prEvent_eq (· = true)
  case h₁ =>
    -- `game2`'s query implementation respects the RO: the only cache access is
    -- `computeTag = randomOracle` inside `encrypt`; `verifyTag = pure false` and the uniform
    -- handler do not access the cache.
    -- Exhibit the body `B` that recomputes each oracle's response/state as an `OracleComp` over
    -- `unifSpec + ((AD × C_e) →ₒ T)` (uniform sampling for unif, an RO query for the challenge
    -- tag, pure transitions everywhere else).
    refine ⟨fun t s => ?_, fun t s qc => ?_⟩
    · -- The body `B t s`.
      rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
      · -- unif: forward a uniform sample, state unchanged.
        exact (do
          let u ← liftM ((unifSpec + ((AD × C_e) →ₒ T)).query (Sum.inl n))
          pure (u, s))
      · -- encrypt: if challenge set return none; else encrypt + RO-tag, set challenge.
        exact (match s with
          | some _ => pure (none, s)
          | none => do
            let t' ← liftM ((unifSpec + ((AD × C_e) →ₒ T)).query
              (Sum.inr (ad, se.encrypt ke m)))
            pure (some (se.encrypt ke m, t'), some (ad, (se.encrypt ke m, t'))))
      · -- decrypt: reject unconditionally (`verifyTag = pure false`), state unchanged.
        exact pure (none, s)
    · -- The body matches the first query implementation's handler run, reshaped.
      rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
      · -- unif: both sides forward a uniform sample, cache + challenge unchanged.
        simp only [QueryImpl.add_apply_inl, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, simulateQ_pure, StateT.run_pure]
        rw [show (PRFScheme.prfIdealQueryImpl (D := AD × C_e) (R := T) (Sum.inl n)).run qc =
              (fun u => (u, qc)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) :
                ProbComp ((unifSpec + ((AD × C_e) →ₒ T)).Range (Sum.inl n))) from by
            simp only [add_apply_inl, PRFScheme.prfIdealQueryImpl, OracleSpec.romImpl,
              unifFwdImpl, QueryImpl.ofLift_eq_id', QueryImpl.add_apply_inl,
              QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
              StateT.run_monadLift, monadLift_self, bind_pure_comp]]
        unfold gameUnifImpl
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          bind_pure_comp, Functor.map_map]
        erw [OracleComp.liftM_run_StateT]
        simp only [bind_pure_comp]
        rfl
      · -- encrypt: case on whether the challenge is already set.
        cases s <;>
          simp only [add_apply_inl, add_apply_inr, StateT.run_pure, liftM_pure,
              QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind, StateT.run_get,
              pure_bind, Prod.mk.eta, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, bind_pure_comp,
              QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, StateT.run_monadLift,
              monadLift_self, StateT.run_map, StateT.run_set, map_pure, Functor.map_map,
              prfIdealQueryImpl, simulateQ_map, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, map_bind, id_map, simulateQ_pure]
      · -- decrypt: reject unconditionally; case on the challenge guard, both reject identically.
        by_cases hg : s = some (ad, (c, tg)) <;>
          simp only [add_apply_inr, StateT.run_pure, liftM_pure, QueryImpl.withCaching_apply,
              uniformSampleImpl_apply, StateT.run_bind, StateT.run_get, pure_bind, Prod.mk.eta,
              beq_iff_eq, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, QueryImpl.add_apply_inr,
              hg, prfIdealQueryImpl, simulateQ_pure, map_pure, StateT.run_map, StateT.run_set]
  case hstep =>
    -- Per-query disjunction over the adversary spec sum `(unif + encrypt) + decrypt`.
    intro t s qc
    rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
    · -- uniform-sampling oracle: identical handlers (left disjunct)
      left; rfl
    · -- encryption oracle: identical handlers (`computeTag`/`encryptMsg` unchanged)
      left
      cases s <;>
        simp only [add_apply_inl, add_apply_inr, StateT.run_pure, liftM_pure,
            QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind, StateT.run_get,
            pure_bind, Prod.mk.eta, beq_iff_eq, map_bind, StateT.run_map, liftM_map, bind_map_left,
            Bool.false_eq_true, ↓reduceIte, bind_pure_comp, QueryImpl.add_apply_inl,
            QueryImpl.add_apply_inr, StateT.run_monadLift, monadLift_self, StateT.run_set, map_pure,
            Functor.map_map]
    · -- decryption oracle: `verifyTag` differs. On the challenge guard both reject without a
      -- query (left disjunct); otherwise `game2'` prepends a discarded RO query at `(ad, c)`
      -- (right disjunct).
      by_cases hg : s = some (ad, (c, tg))
      · left
        simp only [add_apply_inr, StateT.run_pure, liftM_pure, QueryImpl.withCaching_apply,
            uniformSampleImpl_apply, StateT.run_bind, StateT.run_get, pure_bind, Prod.mk.eta,
            beq_iff_eq, map_bind, StateT.run_map, liftM_map, bind_map_left, Bool.false_eq_true,
            ↓reduceIte, bind_pure_comp, QueryImpl.add_apply_inr, hg]
      · right
        refine ⟨(ad, c), ?_⟩
        simp only [add_apply_inr, StateT.run_pure, liftM_pure, QueryImpl.withCaching_apply,
            uniformSampleImpl_apply, StateT.run_bind, StateT.run_get, pure_bind, Prod.mk.eta,
            beq_iff_eq, map_bind, StateT.run_map, liftM_map, bind_map_left, Bool.false_eq_true,
            ↓reduceIte, bind_pure_comp, QueryImpl.add_apply_inr, hg, StateT.run_monadLift,
            monadLift_self, StateT.run_set, map_pure, Functor.map_map]

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Dropping the write-only `forged` flag from `authInstImpl` yields the
uninstrumented fixed-key auth handler, independently of the initial flag. -/
lemma simulateQ_authInstImpl_run'_eq_authPlainImpl
    (se : DetSymmEncAlg M K_e C_e) (b : Bool) (ke : K_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T))
    (s : EtmGameState AD C_e T) (forged : Bool) :
    (simulateQ (authInstImpl se b ke) adv).run' (s, forged) =
      (simulateQ (authPlainImpl se b ke) adv).run' s := by
  refine run'_simulateQ_eq_of_query_map_eq _ _ Prod.fst ?_ adv (s, forged)
  intro t state
  obtain ⟨⟨ch, qc⟩, flag⟩ := state
  rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
  · simp only [add_apply_inl, authInstImpl, authUnifImpl, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply,
      StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
      authPlainImpl, gameUnifImpl, StateT.run_pure, liftM_pure, QueryImpl.withCaching_apply,
      uniformSampleImpl_apply, StateT.run_bind, StateT.run_get, pure_bind, Prod.mk.eta, beq_iff_eq,
      map_bind]
  · cases ch <;>
      simp only [add_apply_inl, add_apply_inr, authInstImpl, authEncImpl,
          QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind, StateT.run_get,
          pure_bind, bind_pure_comp, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
          StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set, map_pure,
          Functor.map_map, Prod.map, id_eq, authPlainImpl, StateT.run_pure, liftM_pure, Prod.mk.eta,
          beq_iff_eq, map_bind]
  · cases ch with
    | none =>
      cases b <;>
        simp only [add_apply_inr, authInstImpl, authDecImpl, Prod.mk.eta, beq_iff_eq,
            QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind, StateT.run_get,
            pure_bind, Bool.false_eq_true, ↓reduceIte, ite_self, bind_pure_comp,
            QueryImpl.add_apply_inr, reduceCtorEq, StateT.run_monadLift, monadLift_self,
            StateT.run_map, StateT.run_set, map_pure, Functor.map_map, Prod.map, id_eq,
            authPlainImpl, StateT.run_pure, liftM_pure, map_bind, liftM_map, ← apply_ite,
            bind_map_left]
    | some val =>
      by_cases hguard : val = (ad, (c, tg))
      all_goals
        cases b <;>
          simp only [add_apply_inr, authInstImpl, authDecImpl, Prod.mk.eta, beq_iff_eq,
              QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind, StateT.run_get,
              pure_bind, Bool.false_eq_true, ↓reduceIte, ite_self, bind_pure_comp,
              QueryImpl.add_apply_inr, hguard, StateT.run_pure, map_pure, Prod.map, id_eq,
              authPlainImpl, liftM_pure, map_bind, StateT.run_map, liftM_map, ← apply_ite,
              bind_map_left, Option.some.injEq, StateT.run_monadLift, monadLift_self,
              StateT.run_set, Functor.map_map]

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Per-key identical-until-bad bound (auth hop, brick 3): the flag-instrumented `b = true`
and `b = false` simulations agree on every non-forged transition (they differ only in the
verify return when `ok = true`, which also sets the monotone `forged` flag), so the per-key TV
distance between them is at most the forge probability of the `b = true` simulation
(the generic `measureTVDist_simulateQ_le_prEvent_output_bad_base` at `spec₂ := unifSpec`). -/
theorem measureTVDist_authInst_le_probForge
    (se : DetSymmEncAlg M K_e C_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) (ke : K_e) :
    measureTVDist ((simulateQ (authInstImpl se true ke) adv).run' ((none, ∅), false))
        ((simulateQ (authInstImpl se false ke) adv).run' ((none, ∅), false)) ≤
      (Pr{let z ← ((simulateQ (authInstImpl se true ke) adv).run
        ((none, ∅), false))}[z.2.2 = true]).toReal := by
  -- Bad-flag monotonicity: the flag is only ever replaced by `forged` or `forged || ok`,
  -- so once `true` it stays `true`, for both `b = true` and `b = false`.
  have hmono : ∀ (b : Bool) (t : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)
      (p : EtmGameState AD C_e T × Bool), p.2 = true →
      ∀ z ∈ support ((authInstImpl se b ke t).run p), z.2.2 = true := by
    intro b t p hp z hz
    obtain ⟨⟨ch, qc⟩, fl⟩ := p
    simp only at hp; subst hp
    -- In every branch the output state's flag is `true` (threaded `forged`, or `forged || ok`
    -- with `forged = true`), so the support membership pins `z` to a tuple with `z.2.2 = true`.
    rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
    · -- uniform-sampling oracle: state (hence flag) threaded unchanged
      simp only [add_apply_inl, authInstImpl, authUnifImpl, QueryImpl.ofLift_eq_id',
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        StateT.run_monadLift, monadLift_self, bind_pure_comp, support_map, support_liftM,
        OracleQuery.input_query, OracleQuery.cont_query, Set.range_id, Set.image_univ] at hz
      obtain ⟨a, rfl⟩ := hz; rfl
    · -- encryption oracle: flag written back unchanged (`forged = true`)
      simp only [authInstImpl, authEncImpl, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr] at hz
      cases ch with
      | none =>
        simp only [add_apply_inl, add_apply_inr, QueryImpl.withCaching_apply, StateT.run_bind,
          StateT.run_get, pure_bind, bind_pure_comp, StateT.run_monadLift, monadLift_self,
          StateT.run_map, StateT.run_set, map_pure, Functor.map_map, support_map] at hz
        obtain ⟨a, _, rfl⟩ := hz; rfl
      | some val =>
        simp only [add_apply_inl, add_apply_inr, QueryImpl.withCaching_apply, StateT.run_bind,
          StateT.run_get, pure_bind, bind_pure_comp, StateT.run_pure, support_pure] at hz
        obtain rfl := hz; rfl
    · -- decryption oracle: flag becomes `forged || ok = true`
      simp only [authInstImpl, authDecImpl, QueryImpl.add_apply_inr] at hz
      cases ch with
      | none =>
        simp only [add_apply_inr, beq_iff_eq, QueryImpl.withCaching_apply, StateT.run_bind,
          StateT.run_get, pure_bind, ← apply_ite, bind_pure_comp, reduceCtorEq, ↓reduceIte,
          Bool.true_or, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
          map_pure, Functor.map_map, support_map] at hz
        obtain ⟨a, _, rfl⟩ := hz; rfl
      | some val =>
        by_cases hguard : val = (ad, (c, tg))
        · simp only [add_apply_inr, beq_iff_eq, QueryImpl.withCaching_apply, StateT.run_bind,
            StateT.run_get, pure_bind, hguard, ↓reduceIte, StateT.run_pure, support_pure] at hz
          obtain rfl := hz; rfl
        · simp only [add_apply_inr, beq_iff_eq, QueryImpl.withCaching_apply, StateT.run_bind,
            StateT.run_get, pure_bind, ← apply_ite, bind_pure_comp, Option.some.injEq, hguard,
            ↓reduceIte, Bool.true_or, StateT.run_monadLift, monadLift_self, StateT.run_map,
            StateT.run_set, map_pure, Functor.map_map, support_map] at hz
          obtain ⟨a, _, rfl⟩ := hz; rfl
  -- Agreement off the bad step: the `b = true`/`b = false` impls differ only in the
  -- decrypt return on `ok = true`, which also sets the flag to `true`. So for outputs with
  -- flag `false` the two impls have equal probability (unif/encrypt: `b` unused; decrypt:
  -- the `ok = true` branch yields flag `true`, excluded; the `ok = false` branch returns
  -- `none` regardless of `b`).
  have hagree : ∀ (t : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)
      (s : EtmGameState AD C_e T) (u : (aeadOneTimeCCASpec AD M (C_e × T)).Range t)
      (s' : EtmGameState AD C_e T),
      Pr{let x ← (authInstImpl se true ke t).run (s, false)}[x = (u, (s', false))] =
        Pr{let x ← (authInstImpl se false ke t).run (s, false)}[x = (u, (s', false))] := by
    intro t s u s'
    rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
    · -- uniform-sampling oracle: `b` unused, impls identical at this index
      simp only [add_apply_inl, authInstImpl, QueryImpl.add_apply_inl]
    · -- encryption oracle: `b` unused, impls identical at this index
      simp only [add_apply_inl, add_apply_inr, authInstImpl, QueryImpl.add_apply_inl,
          QueryImpl.add_apply_inr]
    · -- decryption oracle
      obtain ⟨ch, qc⟩ := s
      simp only [authInstImpl, QueryImpl.add_apply_inr, authDecImpl]
      by_cases hg : ch = some (ad, (c, tg))
      · -- challenge-guard rejects: `pure none`, `b` unused
        simp only [add_apply_inr, beq_iff_eq, QueryImpl.withCaching_apply, uniformSampleImpl_apply,
            StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte, hg, StateT.run_pure, map_pure,
            Prod.mk.injEq, and_true, Bool.false_eq_true, ite_self, bind_pure_comp]
      · -- verify: equal probability per random-oracle sample
        simp only [add_apply_inr, beq_iff_eq, QueryImpl.withCaching_apply, StateT.run_bind,
          StateT.run_get, pure_bind, ↓reduceIte, hg, Bool.false_or, StateT.run_monadLift,
          monadLift_self, bind_pure_comp, StateT.run_set, bind_map_left, Bool.false_eq_true,
          ite_self, StateT.run_map, map_pure, Functor.map_map]
        refine congrArg prEvent ?_
        refine (map_bind (m := ProbComp) _ _ _).trans
          ((bind_congr fun p => ?_).trans (map_eq_bind_pure_comp ProbComp _ _).symm)
        obtain ⟨t', qc'⟩ := p
        -- `tg = t'` (forged): both outputs have flag `true` ≠ target flag `false` → both 0;
        -- `tg ≠ t'` (reject): output `none` regardless of `b`.
        by_cases hok : tg = t' <;>
          simp only [Prod.ext_iff, hok, ↓reduceIte, BEq.rfl, StateT.run_pure, map_pure,
            Bool.true_eq_false, and_false, beq_eq_false_iff_ne, ne_eq, Function.comp_apply,
            not_true_eq_false, not_false_eq_true, and_true]
  exact OracleComp.ProgramLogic.Relational.measureTVDist_simulateQ_le_prEvent_output_bad_base
    (authInstImpl se true ke) (authInstImpl se false ke) adv (none, ∅)
    hagree (hmono true) (hmono false)

/-- Coupling invariant between the instrumented-game state `s₁` and the forge state `s₂`. -/
private def authForgeRel
    (s₁ : EtmGameState AD C_e T × Bool)
    (s₂ : EtmGameState AD C_e T × OracleComp.ForgeState (AD × C_e) T) : Prop :=
  -- challenge agrees
  s₁.1.1 = s₂.1.1 ∧
  -- RO cache agrees (game's TagCache = forge's RO cache)
  s₁.1.2 = s₂.2.1 ∧
  -- eval'd points ⊆ {challenge point} (with matching RO value)
  (∀ p ∈ s₂.2.2.1, ∃ ad c t, s₂.1.1 = some (ad, (c, t)) ∧ p = (ad, c) ∧
      s₂.2.1 (ad, c) = some t) ∧
  -- game bad flag ⟹ forge forged flag
  (s₁.2 = true → s₂.2.2.2 = true)

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Running `forgeReduction se adv ke` under `forgeImpl` sets the `forged` flag with the same
probability as running `adv` under `forgeJointImpl se ke`. -/
private lemma probForge_forgeReduction_eq_forgeJointImpl
    (se : DetSymmEncAlg M K_e C_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) (ke : K_e) :
    Pr{let z ← ((simulateQ OracleComp.forgeImpl (forgeReduction se adv ke)).run
        (∅, ∅, false))}[z.2.2.2 = true] =
      Pr{let z ← (simulateQ (forgeJointImpl se ke) adv).run
            ((none, ∅), (∅, ∅, false))}[z.2.2.2.2 = true] := by
  unfold forgeReduction etmGameSkeleton
  simp only [pure_bind, simulateQ_map, StateT.run_map, prEvent_map,
    Function.const, StateT.run_pure,
    bind_pure_comp]
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  -- The flattened collapsed handler equals the hand-written joint handler
  -- `forgeJointImpl`.
  rw [show (OracleComp.forgeImpl.mapStateTBase _).flattenStateT
        = forgeJointImpl se ke from ?hflat,
    prEvent_map]
  case hflat =>
    refine QueryImpl.ext fun t => ?_
    rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
    · -- unif oracle: both handlers forward `query n` to the same lifted uniform sample
      have hufwd : simulateQ OracleComp.forgeImpl
          (liftM (OracleSpec.query n) :
            OracleComp (OracleComp.forgeSpec (AD × C_e) T) (unifSpec.Range n))
          = OracleComp.forgeUnifImpl n := by
        have hq : (liftM (OracleSpec.query n) :
              OracleComp (OracleComp.forgeSpec (AD × C_e) T) (unifSpec.Range n))
            = (OracleSpec.query (spec := OracleComp.forgeSpec (AD × C_e) T)
                (Sum.inl (Sum.inl n))) := rfl
        rw [hq]
        simp only [forgeImpl, add_apply_inl, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, QueryImpl.add_apply_inl, id_map]
      ext ⟨eg, fs⟩ : 2
      simp only [QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        forgeJointImpl,
        StateT.run_monadLift, StateT.run_mk,
        bind_pure_comp,
        monadLift_self]
      rw [simulateQ_map]
      erw [hufwd]
      simp only [OracleComp.forgeUnifImpl, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_map, Functor.map_map]
      erw [OracleComp.liftM_run_StateT]
      simp only [Functor.map_map, bind_pure_comp]
    · -- encrypt oracle: forwards the tag query to the shared eval RO, records challenge
      have hefwd : ∀ q : AD × C_e, simulateQ OracleComp.forgeImpl
          (liftM (OracleSpec.query (spec := OracleComp.forgeSpec (AD × C_e) T)
              (Sum.inl (Sum.inr q))) :
            OracleComp (OracleComp.forgeSpec (AD × C_e) T) T)
          = OracleComp.evalRO q := by
        intro q
        simp only [forgeImpl, simulateQ_query, OracleQuery.input_query, add_apply_inl,
            add_apply_inr, OracleQuery.cont_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
            id_map]
      ext ⟨⟨ch, qc⟩, fs⟩ : 2
      rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
      cases ch <;>
        simp only [add_apply_inl, add_apply_inr, liftM_pure, StateT.run_monadLift, monadLift_self,
            bind_pure_comp, liftM_map, bind_map_left, pure_bind, Prod.mk.eta, beq_iff_eq,
            QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
            StateT.run_map, StateT.run_set, map_pure, Functor.map_map, simulateQ_map, hefwd, evalRO,
            QueryImpl.withCaching_apply, uniformSampleImpl_apply, QueryImpl.mk_apply, map_bind,
            forgeJointImpl, QueryImpl.ofLift_eq_id', decide_not, StateT.run_pure, simulateQ_pure]
    · -- decrypt oracle: forwards the verify query to the shared verify RO
      have hvfwd : ∀ p : (AD × C_e) × T, simulateQ OracleComp.forgeImpl
          (liftM (OracleSpec.query (spec := OracleComp.forgeSpec (AD × C_e) T)
              (Sum.inr p)) :
            OracleComp (OracleComp.forgeSpec (AD × C_e) T) Bool)
          = OracleComp.verifyAgainstRO p := by
        intro p
        simp only [forgeImpl, simulateQ_query, OracleQuery.input_query, add_apply_inr,
            OracleQuery.cont_query, QueryImpl.add_apply_inr, id_map]
      ext ⟨⟨ch, qc⟩, fs⟩ : 2
      rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
      by_cases heq : ch = some (ad, (c, tg))
      · simp only [add_apply_inr, liftM_pure, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          liftM_map, bind_map_left, pure_bind, Prod.mk.eta, beq_iff_eq, QueryImpl.add_apply_inr,
          heq, StateT.run_bind, StateT.run_get, ↓reduceIte, StateT.run_pure, simulateQ_pure,
          map_pure, forgeJointImpl, QueryImpl.ofLift_eq_id', QueryImpl.withCaching_apply,
          uniformSampleImpl_apply, decide_not]
      · simp only [add_apply_inr, liftM_pure, Prod.mk.eta, StateT.run_monadLift,
          monadLift_self, bind_pure_comp, liftM_map, bind_map_left, pure_bind,
          beq_iff_eq, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, heq,
          ↓reduceIte, StateT.run_set, simulateQ_bind, hvfwd, OracleComp.verifyAgainstRO,
          QueryImpl.withCaching_apply, decide_not, bind_assoc, map_bind, forgeJointImpl,
          QueryImpl.ofLift_eq_id']
        refine bind_congr fun a => ?_
        by_cases hok : tg = a.1 <;>
          simp only [hok, ↓reduceIte, StateT.run_pure, simulateQ_pure, BEq.rfl, Bool.true_and,
              map_pure]

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Per-query preservation of `authForgeRel` for the encryption oracle. -/
private lemma relTriple_authInstImpl_forgeJointImpl_encrypt
    (se : DetSymmEncAlg M K_e C_e) (ke : K_e) (ad : AD) (m : M)
    (ch₁ : Option (AD × (C_e × T))) (qc₂ : ((AD × C_e) →ₒ T).QueryCache) (fl₁ : Bool)
    (fs₂ : OracleComp.ForgeState (AD × C_e) T)
    (hev : ∀ p ∈ fs₂.2.1, ∃ ad c t, ch₁ = some (ad, (c, t)) ∧ p = (ad, c) ∧
      fs₂.1 (ad, c) = some t)
    (hflagimp : fl₁ = true → fs₂.2.2 = true) :
    ProgramLogic.Relational.RelTriple
      ((authInstImpl se true ke
        (Sum.inl (Sum.inr (ad, m)) : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)).run
        ((ch₁, fs₂.1), fl₁))
      ((forgeJointImpl se ke
        (Sum.inl (Sum.inr (ad, m)) : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)).run
        ((ch₁, qc₂), fs₂))
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ authForgeRel p₁.2 p₂.2) := by
  simp only [authForgeRel, forgeJointImpl, authInstImpl, authEncImpl,
    QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  cases ch₁ with
  | some val =>
      -- Challenge already set: both handlers return `pure none` and keep the state. The
      -- remaining clauses of `authForgeRel` follow from `hev` and `hflagimp`.
      simp only [add_apply_inl, add_apply_inr, QueryImpl.withCaching_apply, StateT.run_bind,
        StateT.run_get, pure_bind, bind_pure_comp, StateT.run_pure, Prod.forall,
        Prod.mk.injEq, true_and, ↓existsAndEq, ProgramLogic.Relational.relTriple_iff_relWP,
        MAlgRelOrdered.relWP_pure, Option.some.injEq]
      refine ⟨fun a b hab => ?_, hflagimp⟩
      obtain ⟨ad', c, t, hsome, hpeq, hcache⟩ := hev (a, b) hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hpeq
      exact ⟨t, by simpa only [Option.some.injEq] using hsome, hcache⟩
  | none =>
      -- old challenge `none` ⇒ the eval'd set is empty (`hev` is vacuous), and both
      -- handlers query the same random oracle on the same cache `fs₂.1`. Couple that
      -- sample diagonally; the successor challenge/cache agree and the only eval'd
      -- point `(ad, c)` matches the new challenge with `ρ(ad,c) = tag`.
      have hevald : fs₂.2.1 = (∅ : Finset (AD × C_e)) := by
        by_contra hne
        obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hne
        obtain ⟨ad', c, t, hcontra, -, -⟩ := hev p hp
        exact absurd hcontra (by simp only [reduceCtorEq, not_false_eq_true])
      simp only [add_apply_inl, add_apply_inr, QueryImpl.withCaching_apply, StateT.run_bind,
        StateT.run_get, pure_bind, bind_pure_comp, StateT.run_monadLift, monadLift_self,
        StateT.run_map, StateT.run_set, map_pure, Functor.map_map, hevald, insert_empty_eq,
        Prod.forall, Prod.mk.injEq, true_and, ↓existsAndEq,
        ProgramLogic.Relational.relTriple_iff_relWP,
        ProgramLogic.Relational.relWP_iff_couplingPost]
      rw [← ProgramLogic.Relational.relWP_iff_couplingPost,
        ← ProgramLogic.Relational.relTriple_iff_relWP]
      -- Couple the shared random-oracle sample diagonally. Case on a cache hit or miss to
      -- make the new cache explicit, with `ρ(ad, se.encrypt ke m) = tag`.
      cases hca : fs₂.1 (ad, se.encrypt ke m) with
      | some u =>
          -- cache hit: the RO returns the cached `u`, cache unchanged; the new eval'd
          -- point `(ad, c)` is consistent because `fs₂.1 (ad, c) = some u`.
          simp only [StateT.run_pure, map_pure]
          refine ProgramLogic.Relational.relTriple_pure_pure
            ⟨rfl, rfl, rfl, ?_, hflagimp⟩
          intro a₁ b hmem
          rw [Finset.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hmem
          exact ⟨u, rfl, hca⟩
      | none =>
          -- cache miss: sample the tag, insert into the cache via `cacheQuery`; couple
          -- the shared uniform sample diagonally. The new cache maps the new eval'd
          -- point `(ad, c)` to the freshly sampled tag (`cacheQuery_self`).
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
            StateT.run_modifyGet, bind_pure_comp,
            Functor.map_map]
          rw [← bind_pure_comp, ← bind_pure_comp]
          refine ProgramLogic.Relational.relTriple_bind
            (ProgramLogic.Relational.relTriple_refl _) ?_
          intro a b hab
          simp only [ProgramLogic.Relational.EqRel] at hab; subst hab
          refine ProgramLogic.Relational.relTriple_pure_pure
            ⟨rfl, rfl, rfl, ?_, hflagimp⟩
          intro a₁ b hmem
          rw [Finset.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨hb1, hb2⟩ := hmem
          subst hb1; subst hb2
          exact ⟨a, rfl, QueryCache.cacheQuery_self fs₂.1 (a₁, se.encrypt ke m) a⟩

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Per-query preservation of `authForgeRel` for the decryption oracle. -/
private lemma relTriple_authInstImpl_forgeJointImpl_decrypt
    (se : DetSymmEncAlg M K_e C_e) (ke : K_e) (ad : AD) (c : C_e) (tg : T)
    (ch₁ : Option (AD × (C_e × T))) (qc₂ : ((AD × C_e) →ₒ T).QueryCache) (fl₁ : Bool)
    (fs₂ : OracleComp.ForgeState (AD × C_e) T)
    (hev : ∀ p ∈ fs₂.2.1, ∃ ad c t, ch₁ = some (ad, (c, t)) ∧ p = (ad, c) ∧
      fs₂.1 (ad, c) = some t)
    (hflagimp : fl₁ = true → fs₂.2.2 = true) :
    ProgramLogic.Relational.RelTriple
      ((authInstImpl se true ke
        (Sum.inr (ad, (c, tg)) : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)).run
        ((ch₁, fs₂.1), fl₁))
      ((forgeJointImpl se ke
        (Sum.inr (ad, (c, tg)) : (aeadOneTimeCCASpec AD M (C_e × T)).Domain)).run
        ((ch₁, qc₂), fs₂))
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ authForgeRel p₁.2 p₂.2) := by
  simp only [authForgeRel]
  simp only [authInstImpl, authDecImpl, forgeJointImpl, QueryImpl.add_apply_inr]
  erw [StateT.run_bind, StateT.run_bind, StateT.run_get, StateT.run_get]
  simp only [pure_bind]
  by_cases hg : ch₁ = some (ad, (c, tg))
  · simp only [hg, beq_self_eq_true, ite_true]
    exact ProgramLogic.Relational.relTriple_pure_pure
      ⟨rfl, rfl, rfl, hg ▸ hev, hflagimp⟩
  · simp only [beq_iff_eq, hg, ite_false]
    set ro := (((AD × C_e) →ₒ T).randomOracle (ad, c)).run fs₂.1
    erw [StateT.run_bind, StateT.run_bind,
      OracleComp.liftM_run_StateT, OracleComp.liftM_run_StateT]
    simp only [bind_assoc, pure_bind, ite_true]
    -- Diagonal coupling of the shared RO query: the resulting cache extends `fs₂.1`
    -- (existing entries persist) and maps the queried point `(ad, c)` to the response.
    have hcouple : ProgramLogic.Relational.RelTriple ro ro
        (fun a b => a = b ∧ fs₂.1 ≤ a.2 ∧ a.2 (ad, c) = some a.1) :=
      ProgramLogic.Relational.relTriple_refl_of_mem_support _ fun p hp =>
        ⟨rfl, QueryImpl.withCaching_cache_le _ _ _ p hp,
          QueryImpl.withCaching_run_caches _ _ _ p hp⟩
    refine ProgramLogic.Relational.relTriple_bind hcouple ?_
    rintro ⟨t', qc'⟩ ⟨resp, cache'⟩ ⟨hEq, hmono, hqcc⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    erw [StateT.run_bind, StateT.run_bind, StateT.run_set, StateT.run_set]
    simp only [pure_bind]
    -- The successor evald-clause: existing eval'd points persist in the grown cache
    -- `qc'` (cache monotonicity), with the challenge slot unchanged at `ch₁`.
    have hevald : ∀ p ∈ fs₂.2.1, ∃ ad_1 c_1 t, ch₁ = some (ad_1, (c_1, t)) ∧
        p = (ad_1, c_1) ∧ qc' (ad_1, c_1) = some t := by
      intro p hp
      obtain ⟨ad_1, c_1, t, hchal, hpeq, hlk⟩ := hev p hp
      exact ⟨ad_1, c_1, t, hchal, hpeq, hmono hlk⟩
    by_cases hok : tg = t'
    · -- `ok = true`: the queried point `(ad, c)` is not evaluated (NRS14 App. A.2) and the
      -- forge sets the `forged` flag. Both outputs equal `se.decrypt ke c`.
      have hnotin : (ad, c) ∉ fs₂.2.1 := by
        intro hin
        obtain ⟨ad_1, c_1, t, hchal, hpeq, hlk⟩ := hev (ad, c) hin
        -- `hpeq : (ad, c) = (ad_1, c_1)` forces `ad_1 = ad` and `c_1 = c`
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hpeq
        -- the queried point is cached with value `t` in `fs₂.1`, hence in `qc'`
        have hqt : qc' (ad, c) = some t := hmono hlk
        -- The two cache lookups give `t = t'`. With `tg = t'` this gives
        -- `ch₁ = some (ad, (c, tg))`, which contradicts `hg`.
        have htt : t = t' := by
          have := hqt.symm.trans hqcc
          rwa [Option.some.injEq] at this
        apply hg
        rw [hchal, htt, hok]
      subst hok
      simp only [ite_true]
      refine ProgramLogic.Relational.relTriple_pure_pure ⟨rfl, rfl, rfl, hevald, ?_⟩
      intro _
      simp only [beq_self_eq_true, hnotin, not_false_eq_true, decide_true,
        Bool.and_true, Bool.or_true]
    · -- `ok = false`: verification fails, both reject (`none`); flags threaded
      -- unchanged.
      simp only [hok, ite_false]
      have hbeq : (tg == t') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, hok, not_false_eq_true]
      simp only [hbeq, Bool.or_false, Bool.false_and]
      refine ProgramLogic.Relational.relTriple_pure_pure ⟨rfl, rfl, rfl, hevald, ?_⟩
      intro hfl
      exact hflagimp hfl

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Let `ke` be an encryption key. Then the probability that `adv` sets the flag of
`authInstImpl se true ke` is at most the probability that `forgeReduction se adv ke` sets the
`forged` flag of the lazy random-oracle forge experiment `forgeImpl` (NRS14 App. A.2). -/
theorem probForge_authInst_le_forgeReduction
    (se : DetSymmEncAlg M K_e C_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) (ke : K_e) :
    (Pr{let z ← ((simulateQ (authInstImpl se true ke) adv).run
        ((none, ∅), false))}[z.2.2 = true]).toReal ≤
      (Pr{let z ← ((simulateQ OracleComp.forgeImpl (forgeReduction se adv ke)).run
            (∅, ∅, false))}[z.2.2.2 = true]).toReal := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)) ?_
  rw [probForge_forgeReduction_eq_forgeJointImpl]
  -- The game's flag (`z.2.2 = true`) implies the forge flag (`z.2.2.2.2 = true`) under
  -- `authForgeRel`, which is preserved per query.
  refine OracleComp.ProgramLogic.Relational.prEvent_le_of_relTriple_simulateQ_run
    (authInstImpl se true ke) (forgeJointImpl se ke) authForgeRel adv ?himpl
    ((none, ∅), false) ((none, ∅), (∅, ∅, false)) ?hs
    (p := fun z => z.2.2 = true)
    (q := fun z => z.2.2.2.2 = true)
    ?himp
  case hs =>
    -- initial states are related: challenges/caches both empty, no eval'd points, flags off
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro p hp; simp only [Finset.notMem_empty] at hp
    · intro h; exact absurd h (by simp only [Bool.false_eq_true, not_false_eq_true])
  case himp =>
    -- The flag implication is the last conjunct of `authForgeRel`. The proof does not use
    -- output equality.
    intro _z₁ _z₂ _heq hR hflag; exact hR.2.2.2 hflag
  case himpl =>
    -- From `authForgeRel`-related states, `authInstImpl se true ke` and `forgeJointImpl se ke`
    -- give equal outputs and `authForgeRel`-related successor states on every query. The
    -- uniform oracle leaves both states unchanged. The encrypt and decrypt cases are the two
    -- helper lemmas above.
    intro t s₁ s₂ hRs
    obtain ⟨⟨ch₁, qc₁⟩, fl₁⟩ := s₁
    obtain ⟨⟨ch₂, qc₂⟩, fs₂⟩ := s₂
    obtain ⟨hch, hqc, hev, hflagimp⟩ := hRs
    simp only at hch hqc
    subst hch; subst hqc
    rcases t with (n | ⟨ad, m⟩) | ⟨ad, c, tg⟩
    · -- unif oracle: both handlers thread state unchanged and sample the same uniform value
      simp only [authForgeRel, forgeJointImpl, authInstImpl, authUnifImpl,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
      refine ProgramLogic.Relational.relTriple_bind
        (ProgramLogic.Relational.relTriple_refl _) ?_
      intro a b hab
      simp only [ProgramLogic.Relational.EqRel] at hab; subst hab
      exact ProgramLogic.Relational.relTriple_pure_pure
        ⟨rfl, rfl, rfl, hev, hflagimp⟩
    · exact relTriple_authInstImpl_forgeJointImpl_encrypt se ke ad m ch₁ qc₂ fl₁ fs₂ hev
        hflagimp
    · exact relTriple_authInstImpl_forgeJointImpl_decrypt se ke ad c tg ch₁ qc₂ fl₁ fs₂ hev
        hflagimp

omit [Inhabited C_e] [Inhabited T] [LenSampleable C_e] in
/-- Query-bound transfer (auth hop adapter): each decrypt query of `adv` becomes exactly one
verify query in `forgeReduction`, so the reduction makes at most `q_d` verify queries whenever
`adv` makes at most `q_d` decrypt queries. -/
theorem forgeReduction_isQueryBoundP
    (se : DetSymmEncAlg M K_e C_e)
    (adv : OneTimeCCAAdversary AD M (C_e × T)) (ke : K_e)
    (q_d : ℕ) (hqd : AEADScheme.decryptQueryBound adv q_d) :
    (forgeReduction se adv ke).IsQueryBoundP
      (OracleComp.isVerifyQuery (D := AD × C_e) (R := T)) q_d := by
  unfold forgeReduction etmGameSkeleton
  simp only [pure_bind, bind_pure_comp, Functor.map_map]
  rw [isQueryBoundP_def, isQueryBound_map_iff, ← isQueryBoundP_def]
  -- Split the adversary spec sum `(unifSpec+encrypt)+decrypt`: only decrypt (`Sum.inr`)
  -- satisfies the bound predicate, so the left (unif/encrypt) handlers issue 0 verify
  -- queries and the decrypt handler issues exactly 1. Each handler is discharged by
  -- per-handler `.run`-unwrapping (StateT `MonadLiftT` fusion of the `ofLift` forwarder),
  -- then `isQueryBoundP_query_iff` (encrypt eval / decrypt verify) and
  -- `IsQueryBoundP.liftComp_subSpec` (cross-spec unif lift). Cf. VCVio `CmaToNma` `hfwd`.
  refine OracleComp.IsQueryBoundP.simulateQ_run_add_inr_of_step (fun t =>
      by simp only [Bool.false_eq_true, not_false_eq_true]) hqd ?hleft ?hdec
    (fun t hnp => absurd (by simp only) hnp) (none, ∅)
  case hleft =>
    intro t s
    rcases t with n | ⟨ad, m⟩
    · -- unif forwarder: one (lifted) unif query, not a verify query
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
      erw [OracleComp.liftM_run_StateT]
      simp only [bind_pure_comp, isQueryBoundP_map_iff]
      -- the lift sends `query n : OracleQuery unifSpec` to `forgeSpec` at
      -- `Sum.inl (Sum.inl n)`,
      -- which never `matches Sum.inr _`, so the forwarder makes no verify queries
      change (liftM (OracleSpec.query
          (Sum.inl (Sum.inl n) : (OracleComp.forgeSpec (AD × C_e) T).Domain) :
            OracleQuery (OracleComp.forgeSpec (AD × C_e) T) _) :
          OracleComp (OracleComp.forgeSpec (AD × C_e) T) _).IsQueryBoundP _ 0
      rw [isQueryBoundP_query_iff]
      simp only [isVerifyQuery, Bool.false_eq_true, lt_self_iff_false, imp_self]
    · -- encrypt forwarder: one eval query `Sum.inl (Sum.inr _)`, not a verify query
      simp only [QueryImpl.add_apply_inr]
      obtain ⟨ch, qc⟩ := s
      cases ch with
      | none =>
          simp only [add_apply_inr, StateT.run_pure, liftM_pure, StateT.run_monadLift,
            monadLift_self, bind_pure_comp, liftM_map, bind_map_left, pure_bind, StateT.run_bind,
            StateT.run_get, StateT.run_map, StateT.run_set, map_pure, Functor.map_map,
            isQueryBoundP_map_iff]
          exact (isQueryBoundP_query_iff
              (p := OracleComp.isVerifyQuery (D := AD × C_e) (R := T))
              (Sum.inl (Sum.inr (ad, se.encrypt ke m))) 0).mpr
            (fun h => absurd h (by simp only [isVerifyQuery, Bool.false_eq_true,
                not_false_eq_true]))
      | some val =>
          simp only [add_apply_inr, StateT.run_pure, liftM_pure, StateT.run_monadLift,
              monadLift_self, bind_pure_comp, liftM_map, bind_map_left, pure_bind, StateT.run_bind,
              StateT.run_get, isQueryBoundP_pure]
  case hdec =>
    -- decrypt forwarder: one verify query `Sum.inr _`
    intro t hp s; obtain ⟨ad, c, tg⟩ := t; obtain ⟨ch, qc⟩ := s
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hg : ch = some (ad, (c, tg))
    · simp only [hg, beq_self_eq_true, ↓reduceIte, StateT.run_pure]
      exact isQueryBoundP_pure OracleComp.isVerifyQuery (none, some (ad, (c, tg)), qc) 1
    · simp only [beq_iff_eq, hg, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind]
      erw [OracleComp.liftM_run_StateT, OracleComp.liftM_run_StateT]
      simp only [bind_assoc, pure_bind]
      refine (isQueryBoundP_bind (m := 0)
        ((isQueryBoundP_query_iff (p := OracleComp.isVerifyQuery)
          (Sum.inr ((ad, c), tg)) 1).mpr (fun _ => Nat.one_pos))
        (fun x _ => ?_)).mono (le_refl 1)
      rcases hb : (x : Bool) with _ | _ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, isQueryBoundP_pure]

end EtM
