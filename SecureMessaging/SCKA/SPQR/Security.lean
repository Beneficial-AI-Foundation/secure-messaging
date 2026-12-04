/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.ErasureCode.SPQRReedSolomon.Correctness
public import SecureMessaging.KEM.IncrementalKEM.FromMLKEM.Equivalence
public import SecureMessaging.SCKA.SPQR.Instances
public import SecureMessaging.SCKA.SPQR.Security.Ideal
public import SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions
public import SecureMessaging.SCKA.Security.AssertionWins
public import ToVCVio.EvalDist.BoolDist

/-!
# SPQR SCKA security

Let `scka := scheme P auth sampleInitKey` be the SPQR protocol with parameters `P` and ratcheted
authenticator `auth`. The SCKA game draws one shared initial key `ik ← sampleInitKey` and passes
it to both party initializers. The adversary guesses whether the challenge oracle answers eligible
queries with recorded epoch keys or with fresh uniform keys.

**Exposure policy (`vuln`, defined in `Security.Basic`).** Corrupting either party exposes the
epoch of its stored authenticator state. If the state also holds a KEM secret for the current
epoch, both the current and next epochs are exposed. A send that reveals key-generation or
first-stage encapsulation coins exposes the same two epochs. The challenge oracle rejects queries
for exposed epochs.

**Bounds.** Assume the four stream decoders are sound. Let `q` bound the total number of ordinary
and leaking sends by both parties on every response path. Under this policy,
`indistinguishability` bounds the adversary's guessing advantage `Adv^guess` by `2q` times the
sum of the KEM IND-CPA and key-derivation advantages, plus `q/2` times the authenticator
key-hiding advantage and `q · ε`, where `ε` is the KEM correctness error. `security` bounds its
advantage `Adv^sec` in the game of [SCKA], where failed assertions also win, by the same
expression with `2q · ε` in place of `q · ε`. `v1Scheme_security` states both bounds for SPQR
v1, with the IND-CPA advantage and the correctness error of ML-KEM-768.

The proof switches from recorded to uniform challenge replies one epoch at a time. When switching
epoch `e`, stopping both games at the first exposure of `e` preserves the difference in their
acceptance probabilities.
-/

@[expose] public section

open OracleSpec OracleComp

namespace SPQR

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-!
## Exposure policy

By definition, the SCKA security game rejects a key challenge for an exposed epoch. It also
rejects a corruption or a leaking send that would expose a previously challenged epoch.

Let `t` be a party's current epoch and `a_t` the authenticator state that it holds at the start of
`t`. SPQR derives the epoch key `k_t` from the shared KEM key and updates `a_t` to
`a_{t+1} = auth.update a_t t k_t` (`CtSender.sendCt1`, `EkSender.recvCt2`). The ciphertext tag for
epoch `t` is computed under `a_{t+1}`. Knowledge of `a_t` lets the adversary check a candidate
epoch key `x` against that tag using `auth.update a_t t x`. A corruption reveals the stored
authenticator state directly. A decapsulation key, a first-stage encapsulation state, or the coins
of a leaking send can reveal `k_t`, which together with `a_t` determines `a_{t+1}`. The policy
exposes `t + 1` in each of these cases, whether or not `a_t` is also revealed.

The policy is `vuln P AuthState` (`Security.Basic`). For a party state `st` and the coins reported
by a leaking send from `st`,

```text
corrupt st     = if st.holdsSecret then {st.epoch, st.epoch + 1} else {st.authEpoch}
rleak st coins = match coins with
                 | .none => ∅
                 | .keygen _ | .encaps1 _ => {st.epoch, st.epoch + 1}
```

Here `st.authEpoch` is `st.epoch + 1` if the authenticator state stored in `st` has already been
updated with the key of `st.epoch`, and `st.epoch` otherwise.
-/

/-!
## Security bound

Assume that the four stream decoders of `P` are sound for their erasure codes. Let `adv` be an
SCKA adversary making at most `q` sends on every response path, counting ordinary and leaking
sends by both parties (`SCKAScheme.SecuritySendQueryBound adv q`).

For the policy `V := vuln P AuthState`, the theorem `indistinguishability` bounds the guessing
advantage of
`adv`. From `adv` and `q` we construct an IND-CPA adversary `𝓑_KEM` against `P.det.toKEM`, a
key-derivation adversary `𝓑_KDF` against `P.kdfOK`, and a key-hiding adversary `𝓑_Auth` against
`auth`. Then

```text
AdvGuess_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + q · ε.
```

In the SCKA game `G_b` (`securityExpFixedBit`), `adv` can ask the challenge oracle for the key of
an epoch `t`. The oracle rejects the query if neither party has recorded a key at `t`, or if `t`
has already been exposed or challenged. Otherwise, it gives `adv` the recorded key when `b = false`
and a fresh uniform epoch key when `b = true`. At the end of the game, `adv` outputs a guess `b'`
for the hidden bit `b`. Its guessing advantage is
`|Pr[b' = b] - 1/2| = |Pr[G_true = true] - Pr[G_false = true]| / 2`.
Each primitive advantage is the absolute difference in acceptance probability between two
experiments.

- In the KEM experiment, `𝓑_KEM` receives a public key, a ciphertext, and either its encapsulated
  key or an independent uniform KEM key (`IND_CPA_Experiment`).
- In the KDF experiment, `𝓑_KDF` chooses a label `t` and receives either `P.kdfOK k t` for a
  uniform KEM key `k`, or an independent uniform epoch key (`Braid.kdfContextExp`).
- The authenticator experiment (`Braid.authHideExp`) draws its initial key from the same
  `sampleInitKey` as the SCKA game. At the epoch `e` chosen by `𝓑_Auth.context`, the oracle
  uses a uniform update key `u`. The experiment gives `𝓑_Auth.guess` the oracle and either
  `u` or an independent uniform epoch key.

The KEM correctness error `ε` is the probability that decapsulation of an honest ciphertext fails
to return its encapsulated key. In [SCKA], failed assertions also count as wins. Their probability
is at most `q · ε` (`correctness_failure_le_security`), so the advantage `Adv^sec` in that game
(`SCKAScheme.sckaSecAdvantage`) satisfies the bound of `indistinguishability` with `2q · ε` in
place of `q · ε` (`security`).

### Proof structure

1. **Switch one challenge epoch at a time** (`Security.Ideal`).
   In the ideal game `I_b`, the party decapsulating a ciphertext uses the key recorded by the
   encapsulator. For each `b`, the change in acceptance probability from `G_b` is at most `q · ε`.
   The ideal hybrid `H_i` answers eligible challenges at epochs `1, …, i` with uniform keys and
   later ones with recorded keys. Let `p_i := Pr[H_i = true]`. The hybrid `H_0` is `I_false`,
   and under the send bound `H_q` accepts as often as `I_true`. Hence
   `AdvGuess_SCKA(scka, adv) ≤ |p_0 - p_q| / 2 + q · ε` (`security_guess_le_hybrid_gap`).

2. **Compare the challenge reply and the authenticator update key** (`Reduction.HybridGame`).
   For `1 ≤ e ≤ q`, the hybrids `H_{e-1}` and `H_e` differ only in their reply to an eligible
   challenge at `e`. If a query exposes `e`, no earlier challenge at `e` was accepted and both
   hybrids reject later challenges at `e`. Stopping there therefore preserves `p_{e-1} - p_e`.

   Let `A_κ` be `auth` with the update at `e - 1` keyed by a uniform epoch key `κ` (`hybridAuth`).
   For `e = 1` no update precedes the challenge epoch, and the stopped hybrids over `A_κ` accept
   as often as those over `auth`. The games `realKey` and `realKeyChal` below accept as often as
   the stopped hybrids `H_{e-1}` and `H_e` over `A_κ` (`stoppedHybrid_hybridAuth_real_eq_realKey`,
   `stoppedHybrid_hybridAuth_random_eq_realKeyChal`).

   Let `k` be the encapsulated key at `e`, `r` an independent uniform KEM key, and `u, u'`
   independent uniform epoch keys. Let `kdf s := P.kdfOK s e`.

   ```text
   game           challenge oracle reply at e   update key at e   hop from previous game
   realKey        kdf k                         kdf k
   randKey        kdf r                         kdf r             KEM
   randEpochKey   u                             u                 KDF
   splitKeys      u'                            u                 Auth
   randKeyChal    u'                            kdf r             KDF
   realKeyChal    u'                            kdf k             KEM
   ```

   For `e ≥ 2` and each challenge version `x` at `e` (`real` for `H_{e-1}`, `random` for `H_e`),
   three games run the stopped hybrid of version `x` with the update at `e - 1` keyed by
   `P.kdfOK k (e - 1)` for the encapsulated key `k` at `e - 1` (`prevReal x`), by
   `P.kdfOK r (e - 1)` for a uniform KEM key `r` (`prevRand x`), or by a uniform epoch key
   (`prevKdf x`). The first accepts as often as the stopped hybrid over `auth`, and the last as
   often as the one over `A_κ`. For `e = 1` the three games return `false`.
   Let `Pr[G]` be the probability that game `G` accepts. Then `idealExp_gap_eq` gives

   ```text
   p_{e-1} - p_e = (Pr[prevReal real] - Pr[prevKdf real]) + (Pr[realKey] - Pr[realKeyChal])
                 - (Pr[prevReal random] - Pr[prevKdf random]).
   ```

3. **Sum the differences over epochs** (`Reduction.Reductions`).
   For `q > 0`, each reduction draws `e` uniformly from `1, …, q`. The KEM and KDF reductions
   each average four hops (two at `e` and one at `e - 1` for each challenge version). The
   authenticator reduction chooses `e` in its context and answers the SCKA challenge at `e`
   with the key from the key-hiding experiment. The real experiment implements `randEpochKey`
   and the ideal experiment implements `splitKeys` (`authReduction_prEvent_toReal`).

   Since `p_e` is subtracted, the KEM and KDF reductions complement the output for `x = random`.
   Acceptance probabilities `a` and `b` then contribute `(1 - a) - (1 - b) = -(a - b)`.
   For each reduction let `Δ` be its real-key acceptance probability minus its random-key
   acceptance probability. Summing gives `p_0 - p_q = q · (4 Δ_KEM + 4 Δ_KDF + Δ_Auth)` for every
   `q` (`hybrid_gap_eq_reductions`). The triangle inequality and the factor of `1/2` for guessing
   advantage give the coefficients `2q`, `2q`, and `q/2`.
-/

/-! ### The security theorem -/

/-- The triangle inequality converts the three reductions' differences in acceptance probability
into their distinguishing advantages. -/
private theorem security_bound_of_gaps {adv q ε p Δ_KEM Δ_KDF Δ_Auth : ℝ} (hq : 0 ≤ q)
    (h : adv ≤ |p| / 2 + q * ε)
    (hp : p = q * (4 * Δ_KEM + 4 * Δ_KDF + Δ_Auth)) :
    adv ≤ 2 * q * |Δ_KEM| + 2 * q * |Δ_KDF| + q / 2 * |Δ_Auth| + q * ε := by
  rw [hp, abs_mul, abs_of_nonneg hq] at h
  have hsum : |4 * Δ_KEM + 4 * Δ_KDF + Δ_Auth| ≤ 4 * |Δ_KEM| + 4 * |Δ_KDF| + |Δ_Auth| := by
    calc
      _ ≤ |4 * Δ_KEM + 4 * Δ_KDF| + |Δ_Auth| := abs_add_le _ _
      _ ≤ (|4 * Δ_KEM| + |4 * Δ_KDF|) + |Δ_Auth| := add_le_add_left (abs_add_le _ _) _
      _ = _ := by norm_num [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsum hq]

/-- **SPQR SCKA indistinguishability.** Let `scka := scheme P auth sampleInitKey` and let
`V := vuln P AuthState` be the exposure policy in the security game. The reductions
`𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` are built from `adv` and `q`. Assuming sound stream decoders, if
`adv` makes at most `q` ordinary or leaking sends of A and B together on every response path
(`SCKAScheme.SecuritySendQueryBound adv q`), then

`AdvGuess_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + q · ε`. -/
-- ANCHOR: indistinguishability
theorem indistinguishability (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaGuessAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * Braid.authHideAdvantage auth sampleInitKey 𝓑_Auth + q * ε
-- ANCHOR_END: indistinguishability
    := by
  dsimp only
  have h := security_guess_le_hybrid_gap auth sampleInitKey hHdrSound hEkSound hCt1Sound
    hCt2Sound adv q hq
  have hgap := hybrid_gap_eq_reductions auth sampleInitKey hHdrSound hEkSound hCt1Sound
    hCt2Sound adv q
  rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _)]
  rw [Braid.kdfAdvantage, Braid.authHideAdvantage, ToVCVio.toReal_boolDist_evalDist,
    ToVCVio.toReal_boolDist_evalDist]
  exact security_bound_of_gaps (Nat.cast_nonneg q) h hgap

/-- **SPQR SCKA security.** Under the hypotheses of `indistinguishability`, the advantage
`Adv^sec` of `adv` in the SCKA game of [SCKA], which also counts a failed correctness assertion as a
win (`SCKAScheme.securityExpWithAssertions`), satisfies the bound of `indistinguishability` with
`2q · ε` in place of `q · ε`: an assertion fails with probability at most `q · ε` for either
challenge bit and every initial key (`correctness_failure_le_security`). -/
-- ANCHOR: security
theorem security (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * Braid.authHideAdvantage auth sampleInitKey 𝓑_Auth + 2 * q * ε
-- ANCHOR_END: security
    := by
  dsimp only
  have hsec := indistinguishability P auth sampleInitKey hHdrSound hEkSound hCt1Sound hCt2Sound
    adv q hq
  dsimp only at hsec
  have hδ : (q : ENNReal) * P.det.toKEM.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme P auth sampleInitKey) adv
    (vuln P AuthState) (vuln P AuthState) hδ fun ik stA hA stB hB b => by
      simp only [scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact correctness_failure_le_security auth sampleInitKey hHdrSound hEkSound hCt1Sound
        hCt2Sound b adv q hq ik
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith

/-! ### SPQR v1 -/

open ErasureCode.SPQRReedSolomon (Chunk GF16 erasureCode_correct) in
/-- **SPQR v1 security.** The bounds of `indistinguishability` and `security` for SPQR v1,
`scheme P auth v1InitKeyGen` with `P := v1Parameters kdfOK …` (that is, `v1Scheme kdfOK … auth`).
The four SPQR Reed-Solomon codes are correct, and the KEM terms are those of ML-KEM-768:
`𝓑_KEM` attacks `MLKEM.mlkem768Scheme` unchanged, and `ε` is its correctness error. -/
-- ANCHOR: SPQR_v1Scheme_security
theorem v1Scheme_security {AuthState EpochKey Mac : Type}
    [SampleableType EpochKey] [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)
    (auth : RatchetedAuthenticator (MLKEM.Bytes 32) EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac) :
    let P := v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
      parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
      parseCt2_serializeCt2
    ∀ (adv : SecurityAdversary P AuthState) (q : ℕ), SCKAScheme.SecuritySendQueryBound adv q →
      let scka := scheme P auth v1InitKeyGen
      let V := vuln P AuthState
      let 𝓑_KEM := kemReduction auth v1InitKeyGen adv q
      let 𝓑_KDF := kdfReduction auth v1InitKeyGen adv q
      let 𝓑_Auth := authReduction auth v1InitKeyGen adv q
      let ε := (MLKEM.mlkem768Scheme.correctnessError ProbCompRuntime.probComp).toReal
      let β := 2 * q * (MLKEM.mlkem768Scheme.IND_CPA_Advantage ProbCompRuntime.probComp
            ⟨𝓑_KEM.State, 𝓑_KEM.preChallenge, 𝓑_KEM.postChallenge⟩).toReal +
          2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
          (q / 2 : ℝ) * Braid.authHideAdvantage auth v1InitKeyGen 𝓑_Auth
      SCKAScheme.sckaGuessAdvantage scka adv V V ≤ β + q * ε ∧
        SCKAScheme.sckaSecAdvantage scka adv V V ≤ β + 2 * q * ε
-- ANCHOR_END: SPQR_v1Scheme_security
    := by
  intro P adv q hq
  have hkem (𝓑 : P.det.toKEM.IND_CPA_Adversary) :
      P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑 =
        MLKEM.mlkem768Scheme.IND_CPA_Advantage ProbCompRuntime.probComp
          ⟨𝓑.State, 𝓑.preChallenge, 𝓑.postChallenge⟩ :=
    MLKEM.mlkemIncrementalDet_IND_CPA_Advantage .MLKEM768
      MLKEM.Concrete.concreteNTTRingOps MLKEM.Concrete.mlkem768Primitives 𝓑
  have hε : P.det.toKEM.correctnessError ProbCompRuntime.probComp =
      MLKEM.mlkem768Scheme.correctnessError ProbCompRuntime.probComp :=
    MLKEM.mlkemIncrementalDet_correctnessError .MLKEM768
      MLKEM.Concrete.concreteNTTRingOps MLKEM.Concrete.mlkem768Primitives
  have hHdr : P.decHdr.Sound P.ecpHdr := ErasureCodePayload.Streaming.setDecoder_sound _
    (erasureCode_correct 3 (by norm_num) (by norm_num))
  have hEk : P.decEk.Sound P.ecpEk := ErasureCodePayload.Streaming.setDecoder_sound _
    (erasureCode_correct 36 (by norm_num) (by norm_num))
  have hCt1 : P.decCt1.Sound P.ecpCt1 := ErasureCodePayload.Streaming.setDecoder_sound _
    (erasureCode_correct 30 (by norm_num) (by norm_num))
  have hCt2 : P.decCt2.Sound P.ecpCt2 := ErasureCodePayload.Streaming.setDecoder_sound _
    (erasureCode_correct 5 (by norm_num) (by norm_num))
  have h1 := indistinguishability P auth v1InitKeyGen hHdr hEk hCt1 hCt2 adv q hq
  have h2 := security P auth v1InitKeyGen hHdr hEk hCt1 hCt2 adv q hq
  dsimp only at h1 h2 ⊢
  rw [hkem, hε] at h1 h2
  exact ⟨h1, h2⟩

end SPQR

/-!
## References

[SCKA] defines the security game with exposure functions and counts failed assertions as wins.

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
