/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.FromDDHNonFS.Construction
public import VCVio.OracleComp.EvalDist.Measure

/-!
# RKEM from DDH (non-forward-secure) — Correctness

This file proves that the non-forward-secure Diffie-Hellman RKEM of
`SecureMessaging.RKEM.FromDDHNonFS.Construction` is perfectly correct, i.e. `(0, 0)`-correct in
the sense of [TripleRatchet, Def. 5.3], as claimed by [TripleRatchet, Thm. A.3].

Both halves of Def. 5.3 hold with error exactly zero, unconditionally:

- **Shared keys agree.** With `(ekA, dkA) = (x • gen, x)` and `(êkB, d̂kB) = (y • gen, y)`,
  `REnc-A` outputs `K = x • (y • gen)` and `RDec-B` outputs `K' = y • (x • gen)`; both equal
  `(x * y) • gen`, the paper's `g^{xy}` (`prEvent_keysAgreeA_eq_one`).
- **Updated keys are distributed as fresh ones.** The scheme leaves the keys unchanged
  ([TripleRatchet, Remark 5.2]): the updated pair `(êkA, d̂kA)` produced by a round is `A`'s fresh
  pair itself, and fresh and updated key generation coincide
  (`evalDistEq_updPairA_genPairA`).

The algorithms are the same for `A` and `B`, so the `B`-side experiments are definitionally the
`A`-side ones.

[REFERENCES]

- [TripleRatchet] Dodis, Jost, Katsumata, Prest, Schmidt.
  *Triple Ratchet: A Bandwidth Efficient Hybrid-Secure Signal Protocol.*
  EUROCRYPT 2025, https://eprint.iacr.org/2025/078.pdf
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace ddhRKEM

variable {F : Type} [Field F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G]

/-- In one round of the DH RKEM from `A` towards `B`, the two parties always agree on the shared
key: `x • (y • gen) = y • (x • gen)`, the paper's `g^{xy} = g^{yx}`. -/
theorem prEvent_keysAgreeA_eq_one [DecidableEq G] (gen : G) :
    Pr{let x ← RKEMScheme.keysAgreeA (scheme (F := F) gen)}[x = true] = 1 := by
  unfold RKEMScheme.keysAgreeA
  simp only [scheme, rkeygen, bind_pure_comp, renc, rdec, map_pure, Functor.map_map, smul_smul,
      mul_comm, bind_map_left, decide_true, pure_bind, map_bind, _root_.prEvent_bind_const,
      ↓prEvent_true_eq_one, mul_one]

/-- Both experiments return the public parameter `()` and A's fresh key pair. -/
theorem evalDistEq_updPairA_genPairA (gen : G) :
    (scheme (F := F) gen).updPairA =ᵈ (scheme (F := F) gen).genPairA := by
  simp only [updPairA, genPairA, scheme, renc, rdec, pure_bind, Prod.mk.eta]
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

/-- **Perfect correctness** (Def. 5.3, [TripleRatchet, Thm. A.3]) of the non-forward-secure DH
RKEM: both the shared-key error and the update-key-distribution error are exactly zero. -/
-- ANCHOR: deltaCorrect
theorem deltaCorrect [DecidableEq G] (gen : G) :
    RKEMScheme.deltaCorrect (scheme (F := F) gen) ProbCompRuntime.probComp 0 0
-- ANCHOR_END: deltaCorrect
    := by
  have hcorr : (scheme (F := F) gen).correctnessErrorA ProbCompRuntime.probComp ≤ 0 := by
    unfold RKEMScheme.correctnessErrorA
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton,
      prEvent_keysAgreeA_eq_one, tsub_self]
  have hdist : (scheme (F := F) gen).updateKeyDistErrorA ProbCompRuntime.probComp ≤ 0 := by
    unfold RKEMScheme.updateKeyDistErrorA
    let : MeasurableSpace (Unit × G × F) := ⊤
    rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist,
      (evalDistEq_updPairA_genPairA gen).evalDist_eq, MeasureTheory.Measure.statEDist_self]
  exact ⟨⟨hcorr, hcorr⟩, hdist, hdist⟩

end ddhRKEM
