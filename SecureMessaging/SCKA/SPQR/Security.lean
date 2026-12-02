/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Ideal
public import SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions
public import ToVCVio.EvalDist.BoolDist

/-!
# SPQR SCKA security

Let `scka := scheme P auth sampleInitKey` be the SPQR protocol with parameters `P` and ratcheted
authenticator `auth`. The SCKA game draws one shared initial key `ik ← sampleInitKey` and passes
it to both party initializers. The adversary guesses whether the challenge oracle answers eligible
queries with recorded epoch keys or with fresh uniform keys.

**Exposure policy (`vuln`).** Corrupting either party exposes the epoch of its stored authenticator
state. If the state also holds a KEM secret for the current epoch, both the current and next epochs
are exposed (`vuln_corrupt`). A send that reveals key-generation or first-stage encapsulation
coins exposes the same two epochs (`vuln_rleak`). The challenge oracle rejects queries for exposed
epochs.

**Security bound.** Assume the four stream decoders are sound. Let `q` bound the total number
of ordinary and leaking sends by both parties on every response path. Under this policy,
`security` bounds the adversary's guessing advantage by `2q` times the sum of the KEM IND-CPA
and key-derivation advantages, plus `q/2` times the authenticator key-hiding advantage and
`q · ε`, where `ε` is the KEM correctness error.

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

Let `t` be a party's current epoch. SPQR derives the epoch key `k_t` from the shared KEM key and
updates the authenticator state `a_t` to `a_{t+1} = auth.update a_t t k_t` (`CtSender.sendCt1`,
`EkSender.recvCt2`). The ciphertext tag for epoch `t` is computed under `a_{t+1}`. Knowledge
of `a_t` lets the adversary check a candidate epoch key `x` against that tag using
`auth.update a_t t x`. A corruption reveals the stored authenticator state directly. A leaking
send that reveals `k_t` also lets the adversary compute `a_{t+1}` if it already knows `a_t`.
-/

/-- The exposure policy for either SPQR party. The two rules below give the epochs exposed by
revealing a party's state (`vuln_corrupt`) or its send randomness (`vuln_rleak`). -/
-- ANCHOR: SPQR_vuln
def vuln (P : SPQR.Parameters ProbComp) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (Chunked.PartyState P AuthState)
      (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  Chunked.vuln P AuthState
-- ANCHOR_END: SPQR_vuln

/-- Corruption reveals the stored authenticator state. Its epoch is `t := st.epoch` before the
update and `t + 1` after it. If the party also holds a decapsulation key or a first-stage
encapsulation state, the policy exposes both epochs. -/
-- ANCHOR: SPQR_vuln_corrupt
theorem vuln_corrupt (st : Chunked.PartyState P AuthState) :
    (vuln P AuthState).corrupt st =
      if st.holdsSecret then {st.epoch, st.epoch + 1} else {st.authEpoch}
-- ANCHOR_END: SPQR_vuln_corrupt
    := by
  cases hs : st.holdsSecret <;> cases ha : st.authUpdated <;>
    simp [vuln, Chunked.vuln, Chunked.PartyState.authEpoch, hs, ha]

/-- Key-generation coins let the adversary reconstruct the decapsulation key. First-stage
encapsulation coins and the public header let it reconstruct the shared KEM key. A leaking
send exposes the current and next epochs when it reveals either kind of coins. -/
-- ANCHOR: SPQR_vuln_rleak
theorem vuln_rleak (st : Chunked.PartyState P AuthState)
    (coins : Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :
    (vuln P AuthState).rleak st coins = match coins with
      | .none => ∅
      | .keygen _ | .encaps1 _ => {st.epoch, st.epoch + 1}
-- ANCHOR_END: SPQR_vuln_rleak
    := by
  cases coins <;> rfl

/-!
## Security bound

Assume that the four stream decoders of `P` are sound for their erasure codes. Let `adv` be an
SCKA adversary making at most `q` sends on every response path, counting ordinary and leaking
sends by both parties (`SCKAScheme.SecuritySendQueryBound adv q`).

For the policy `V := vuln P AuthState`, the theorem `security` bounds the guessing advantage of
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
is at most `q · ε` (`correctness_failure_le_security`).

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
   At `e = 1` the key-hiding oracle initializes the authenticator with its initial key. At
   `e ≥ 2` the preceding KEM and KDF replacements supply a uniform key for the update at `e - 1`.
   In either case, `realKey` and `realKeyChal` simulate the corresponding stopped hybrids with
   that authenticator (`stoppedHybrid_hybridAuth_real_eq_realKey`,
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

   For each challenge version `x` at `e` (`real` or `random`), the games `prevReal x`,
   `prevRand x`, and `prevKdf x` make the same KEM and KDF replacements in the update at `e - 1`.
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

/-- **SPQR SCKA security.** Let `scka := scheme P auth sampleInitKey` and let
`V := vuln P AuthState` be the exposure policy in the security game. The reductions
`𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` are built from `adv` and `q`. Assuming sound stream decoders, if
`adv` makes at most `q` ordinary or leaking sends of A and B together on every response path
(`SCKAScheme.SecuritySendQueryBound adv q`), then

`AdvGuess_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + q · ε`. -/
-- ANCHOR: security
theorem security (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    [SampleableType P.K] [SampleableType P.EpochKey]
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
-- ANCHOR_END: security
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

end SPQR

/-!
## References

[SCKA] defines the security game with exposure functions and counts failed assertions as wins.

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
