/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.FSAEAD.FromAEADPRG.Security.Authenticity
public import SecureMessaging.FSAEAD.FromAEADPRG.Security.Confidentiality

/-!
# FS-AEAD from AEAD and PRG — security

Theorem 5 of [ACD19]. Let `ae` be a correct AEAD scheme with uniform keys and `prg` a PRG. Then
the FS-AEAD advantage of the scheme from `ae` and `prg`, for an adversary under the query and
index bounds below, is at most the sum of PRG advantages and one-time IND-CCA distinguishing
advantages of reductions built from the adversary.

Let `q, N ∈ ℕ`. The bounds on the adversary are:

- the adversary makes at most `q` calls of `O-Transmit-A` and `O-Chall-A` together
  (`SendQueryBound`),
- every query `(a, (i, e))` of the adversary to `O-Inject-B` has index `i ≤ N`
  (`InjectIndexBound`).

The proof has six steps:

```text
                                 Adv^fs-aead(A)
                                        │
                                        │   Step 0: drop the delivery check, cost 0
                                        │
                                        ▼
                                Adv^fs-aead-nd(A)
                                        │
                                        │   Step 1: split the advantage
                                        │
                  ┌─────────────────────┴─────────────────────┐
                  ▼                                           ▼
        Pr_{fs-aead-nd}[win]                     |Pr_{G_rej}[b = b'] - 1/2|
            authenticity                               confidentiality
                  │                                           │
                  │   Step 2: deliver                         │   Step 2: deliver
                  │   by lookup, cost 0                       │   by lookup, cost 0
                  │                                           │
                  ▼                                           ▼
    Step 3:  H_0 ──▶ … ──▶ H_N                  Step 4:  G_0 ──▶ … ──▶ G_q

    H_{j-1} → H_j:      Adv^prg(P_j)            G_{j-1} → G_j:  Adv^prg(P'_j)
    first win at j:     Adv^aead-dist(E_j)                      + Adv^aead-dist(E'_j)
    first win above N:  0                       end term:       0
                  │                                           │
                  └─────────────────────┬─────────────────────┘
                                        │
                                        ▼   Step 5: add

   Adv^fs-aead(A) ≤ Σ_{j=1..N} (Adv^prg(P_j) + Adv^aead-dist(E_j))
                  + Σ_{j=1..q} (Adv^prg(P'_j) + Adv^aead-dist(E'_j))
```

## Proof steps

Each step has a table of its game hops: the games, the term that the hop adds to the bound, the
lemma, and its file. In Steps 0 to 2, files are relative to
`SecureMessaging/FSAEAD/FromAEADPRG/Security/`. `Shared/` holds what Steps 2 to 4 use: delivery by
lookup, the game states, the chains with uniform steps, and how the AEAD reductions simulate the
FS-AEAD game.

### Step 0: drop the delivery check

| Hop                    | Cost | Lemma                                     | File             |
|------------------------|------|-------------------------------------------|------------------|
| `fs-aead → fs-aead-nd` | 0    | `fromAEADPRG_securityExp_eq_noDeliverWin` | `../Correctness` |

`O-Deliver-B` sets `win` if B rejects an honest ciphertext or returns a wrong index or message
for it. While `win` is false, this does not happen, because `ae` is correct. Once `win` is true,
it stays true. Thus `fs-aead-nd`, the game without this check, has the same experiment.

### Step 1: split the advantage

| Hop                       | Cost  | Lemma                       | File                    |
|---------------------------|-------|-----------------------------|-------------------------|
| `fs-aead-nd → win, G_rej` | split | `advantage_noDeliverWin_le` | `../../Security/Reject` |

The advantage in `fs-aead-nd` is at most the authenticity term `Pr_{fs-aead-nd}[win]` (Step 3)
plus the confidentiality term `|Pr_{G_rej}[b = b'] - 1/2|` (Step 4). In `G_rej`, B rejects every
injection at an index outside `comp`.

### Step 2: deliver by lookup

Both hops replace `O-Deliver-B` with `O-Deliver-B^lk`, once in `G_rej` and once for `Pr[win]` in
`fs-aead-nd`.

| Hop       | Cost | Lemma                               | File            |
|-----------|------|-------------------------------------|-----------------|
| `G_rej`   | 0    | `gameRun_rej_eq_lookup`             | `Shared/Lookup` |
| `Pr[win]` | 0    | `prEvent_gameRun_mon_win_eq_lookup` | `Shared/Lookup` |

`O-Deliver-B^lk` delivers an honest ciphertext by lookup in `trans`, without `Dec`. This does not
change the runs of `G_rej`, or `Pr[win]` in `fs-aead-nd`.

### Step 3: authenticity hybrids `H_0 → … → H_N`

Main lemma: `prEvent_winExp_le` with `L = N`, in `Authenticity`. Here `1 ≤ j ≤ N` and
`1 ≤ p ≤ N`. `W_p` is the event of a first win at `p`. Files are relative to `Authenticity/`, and
an empty cell means `Authenticity.lean`.

| Hop                | Cost                 | Lemma                                   | File      |
|--------------------|----------------------|-----------------------------------------|-----------|
| `fs-aead-nd → H_0` | 0                    | `prEvent_noDeliverWin_win_eq_authExp`   | `Game`    |
| `H_{j-1} → H_j`    | `Adv^prg(P_j)`       | `prgReal_prgRed`                        | `Hybrid`  |
| `W_p` in `H_p`     | `Adv^aead-dist(E_p)` | `distAdvantage_aeadRed`                 | `AeadRed` |
| `W_{>N}` in `H_0`  | 0                    | `prEvent_hybExp_firstWin_above_eq_zero` |           |

A win needs an accepted injection, and `InjectIndexBound` bounds its index by `N`. Thus no first
win is above `N`.

### Step 4: confidentiality hybrids `G_0 → … → G_q`

Main lemma: `abs_prEvent_securityExpRej_sub_le` with `L = q`, in `Confidentiality`. Here
`1 ≤ j ≤ q` and `v < q`. `C_{>q}` is the event of a challenge above `q`. Files are relative to
`Confidentiality/`, and an empty cell means `Confidentiality.lean`.

| Hop                   | Cost                  | Lemma                               | File      |
|-----------------------|-----------------------|-------------------------------------|-----------|
| `G_rej → G_0`         | 0                     | `prEvent_securityExpRej_eq_confHyb` |           |
| `G_{j-1} → G_{j,j-1}` | `Adv^prg(P'_j)`       | `confGap_le_prgAdvantage`           | `Hybrid`  |
| `G_{j,j-1} → G'_j`    | 0                     | `prEvent_confHybKey_eq`             | `Mix`     |
| `G'_j → G_j`          | `Adv^aead-dist(E'_j)` | `confGap_confHybKey_sub_eq`         | `AeadRed` |
| `m = v` in `G_v`      | 0                     | `confGap_confHyb_expo_eq_zero`      | `End`     |
| `m = q` in `G_q`      | `Pr_{G_q}[C_{>q}]/2`  | `abs_confGap_confHyb_expo_le`       | `End`     |
| `C_{>q}` in `G_q`     | 0                     | `prEvent_confHyb_chalAbove_eq_zero` | `End`     |

Let `m` be the smallest position that a corruption reveals, capped at `q` (`expoIdx`). On runs
with `m ≥ j`, the hop `G_{j-1} → G_j` costs at most `Adv^prg(P'_j) + Adv^aead-dist(E'_j)`.

The end terms are `confGap(G_v, m = v)`, the advantage in `G_v` on runs with `m = v`. They are 0
for `v < q`, and the end term for `v = q` is at most `Pr_{G_q}[C_{>q}] / 2`. A sends at most `q`
messages. Thus no challenge is above `q`, and every end term is 0.

### Step 5: add

Lemma: `advantage_fromAEADPRG_le`, in this file. Steps 1, 3 and 4 give the bound.

## The bound

`Adv^aead-dist` is the advantage in the one-time IND-CCA game of `SecureMessaging.AEAD.Defs`,
whose real decryption oracle rejects only the challenge pair (deviation D1). [ACD19] states the
bound `q_total · (ε_aead + ε_prg)`, where `q_total` bounds all oracle queries of A. Here it is
`(N + q) · (ε_prg + ε_aead)` (`advantage_fromAEADPRG_le_of_le`), where `q` bounds only the calls
of `O-Transmit-A` and `O-Chall-A`, and `N` bounds the index of each injected ciphertext. The two
advantages also differ by a factor 2: if `p` is the probability that A wins, the advantage here is
`|p - 1/2|` and in [ACD19] it is `2 · |p - 1/2|`.

The confidentiality argument has one term per position where A sends, as in [ACD19]: `q` terms.
The authenticity argument needs a term for every position where the adversary can inject a
forgery: B can derive a candidate key at any forward index by skipping ahead. Acceptance requires
successful AEAD decryption. These are the `N` terms.

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — Theorem 5.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal AEADScheme

namespace FSAEADScheme

open FromAEADPRG

variable {W Kae Cae AD M : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq Cae]
  [SampleableType W] [SampleableType Kae] [LenSampleable Cae]

/-- **Theorem 5 of [ACD19].** Let `ae` be a correct AEAD scheme (`hae`) whose `keygen` has the
same distribution as a uniform key in `Kae` (`hkg`). Let `prg : W → W × Kae` be a PRG, and let
`q, N ∈ ℕ`. Let `A` be an FS-AEAD adversary that makes at most `q` calls of `O-Transmit-A` and
`O-Chall-A` together (`hq`), and such that every query `(a, (i, e))` of `A` to `O-Inject-B` has
index `i ≤ N` (`hN`). Then
```text
Adv^fs-aead(A) ≤ Σ_{j=1..N} (Adv^prg(P_j) + Adv^aead-dist(E_j))
               + Σ_{j=1..q} (Adv^prg(P'_j) + Adv^aead-dist(E'_j))
```
where `P_j` is `prgRed … N … (j - 1)`, `E_j` is `aeadRed … j`, `P'_j` is `confPrgRed … (j - 1)`
and `E'_j` is `confAeadRed … (j - 1)`. The first sum bounds the authenticity term and the second
the confidentiality term.

The bound grows with `N`, the bound on the injected indices, and `P_j`, `E_j` sample up to `N`
chain steps. The theorem is therefore useful only when `N` is polynomial in the run time of `A`.

The statement holds for every `clen`. The AEAD terms are small only if `ae` is secure in the
AEAD game with this `clen`, whose random challenge for a message of length `ℓ` is
`LenSampleable.unifOfLen (clen ℓ)`. If some ciphertext has length `clen ℓ` and `ae` encrypts
messages of length `ℓ` to ciphertexts of another length, then an adversary tells the real
challenge from the random one by its length alone. -/
-- ANCHOR: advantage_fromAEADPRG_le
theorem advantage_fromAEADPRG_le {ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae}
    (hae : ae.Correct) (hkg : ae.keygen =ᵈ ($ᵗ Kae : ProbComp Kae)) (prg : PRGScheme W (W × Kae))
    (len : M → ℕ) (clen : ℕ → ℕ) {q N : ℕ}
    {adversary : FSAEADAdversary (SendState W) (RecvState W Kae) AD M (ℕ × Cae)}
    (hq : SendQueryBound adversary q) (hN : InjectIndexBound Prod.fst adversary N) :
    advantage (fromAEADPRG ae prg) len adversary ≤
      ∑ n ∈ Finset.range N,
        ((prg.prgAdvantage (prgRed ae prg len N adversary n)).toReal +
          ae.distAdvantage len clen (aeadRed ae prg len adversary (n + 1))) +
      ∑ n ∈ Finset.range q,
        ((prg.prgAdvantage (confPrgRed ae prg len clen adversary n)).toReal +
          ae.distAdvantage len clen (confAeadRed ae prg len clen adversary n))
-- ANCHOR_END: advantage_fromAEADPRG_le
    := by
  have h₃ := prEvent_winExp_le hae hkg prg len len clen N adversary
  have h₄ := abs_prEvent_securityExpRej_sub_le hae hkg prg len clen q adversary
  rw [prEvent_hybExp_firstWin_above_eq_zero ae prg len 0 hN le_rfl 0, ENNReal.toReal_zero,
    add_zero] at h₃
  rw [prEvent_confHyb_chalAbove_eq_zero ae prg len clen hq le_rfl, ENNReal.toReal_zero,
    zero_div, add_zero] at h₄
  have hidx := rcvIndex_fromAEADChain ae fun _ => prg.gen
  rw [← fromAEADPRG_eq_fromAEADChain] at hidx
  rw [advantage, fromAEADPRG_securityExp_eq_noDeliverWin ae prg hae]
  exact (advantage_noDeliverWin_le hidx len adversary).trans
    (add_le_add h₃ h₄)

/-- **Theorem 5 of [ACD19] with uniform bounds.** Let `ae` be a correct AEAD scheme (`hae`) whose
`keygen` has the same distribution as a uniform key in `Kae` (`hkg`). Let `prg : W → W × Kae` be a
PRG, and let `q, N ∈ ℕ`. Let `A` make at most `q` calls of `O-Transmit-A` and `O-Chall-A` together
(`hq`). Let `N` bound the indices that `A` injects: every query `(a, (i, e))` of `A` to
`O-Inject-B` has `i ≤ N` (`hN`). Let `ε_prg` bound the advantage of each PRG reduction (`hprg`,
`hprg'`) and `ε_aead` the advantage of each AEAD reduction (`haead`, `haead'`). Then
```text
Adv^fs-aead(A) ≤ (N + q) · (ε_prg + ε_aead)
```
The `N` terms bound authenticity. B derives the key at an injected index `i` by skipping ahead, so
a forgery can target each position `1, …, N`. The `q` terms bound confidentiality, one per position
where `A` sends. -/
theorem advantage_fromAEADPRG_le_of_le {ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae}
    (hae : ae.Correct) (hkg : ae.keygen =ᵈ ($ᵗ Kae : ProbComp Kae)) (prg : PRGScheme W (W × Kae))
    (len : M → ℕ) (clen : ℕ → ℕ) {q N : ℕ}
    {adversary : FSAEADAdversary (SendState W) (RecvState W Kae) AD M (ℕ × Cae)}
    (hq : SendQueryBound adversary q) (hN : InjectIndexBound Prod.fst adversary N)
    {εprg εaead : ℝ}
    (hprg : ∀ n < N, (prg.prgAdvantage (prgRed ae prg len N adversary n)).toReal ≤ εprg)
    (haead : ∀ n < N, ae.distAdvantage len clen (aeadRed ae prg len adversary (n + 1)) ≤ εaead)
    (hprg' : ∀ n < q, (prg.prgAdvantage (confPrgRed ae prg len clen adversary n)).toReal ≤ εprg)
    (haead' : ∀ n < q,
      ae.distAdvantage len clen (confAeadRed ae prg len clen adversary n) ≤ εaead) :
    advantage (fromAEADPRG ae prg) len adversary ≤ ((N : ℝ) + q) * (εprg + εaead) := by
  refine (advantage_fromAEADPRG_le hae hkg prg len clen hq hN).trans ?_
  calc _ ≤ ∑ _n ∈ Finset.range N, (εprg + εaead) + ∑ _n ∈ Finset.range q, (εprg + εaead) :=
        add_le_add
          (Finset.sum_le_sum fun n hn =>
            add_le_add (hprg n (Finset.mem_range.mp hn)) (haead n (Finset.mem_range.mp hn)))
          (Finset.sum_le_sum fun n hn =>
            add_le_add (hprg' n (Finset.mem_range.mp hn)) (haead' n (Finset.mem_range.mp hn)))
    _ = _ := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range, nsmul_eq_mul,
        nsmul_eq_mul]
      ring

end FSAEADScheme
