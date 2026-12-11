/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Defs

/-!
# PRF-PRNG from PRP and PRG

Formalization of the PRF-PRNG construction of:

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.3.2.

The state is a key `s` of a PRP `Π`. An update on input `I` evaluates `Π_s` at `I` and
expands the result with a PRG `G` into the next state `s'` and the output `R`:

```text
s ──▶ ┌─────┐
      │  Π  │ ── Π_s(I) ──▶ ┌─────┐ ──▶ s'
I ──▶ └─────┘               │  G  │
                            └─────┘ ──▶ R
```

[NOTATION]
- `S`: key space of the PRP, key space and state space of the PRF-PRNG.
- `X`: block space of the PRP, input space of the PRF-PRNG, and seed space of the PRG.
- `R`: output space of the PRF-PRNG.
- `Π_s` is `prp.perm s : X → X`. `G` is `prg.gen : X → S × R`.

[ENCODING OF §4.3.2]
- [ACD19, §4.3.2] takes `S = X = {0, 1}ⁿ`, defines only `P-Up(s, I) = G(Π_s(I))`, and
  leaves `P-Init` implicit. The construction keeps `S` and `X` separate. `P-Init` is the
  identity, because the key is the first state.
- [ACD19] names the output space `K`. We write `R`, as in `PRFPRNGScheme`.
- `G` is a deterministic function in VCVio, and `P-Up` is deterministic as in [ACD19].
  The construction does not use `prp.keygen` or `prp.invPerm`.
-/

@[expose] public section

namespace PRFPRNGScheme

variable {S X R : Type}

/-- Let `prp` be a PRP `Π` with key space `S` on the block space `X`, and let `prg` be a PRG
`G : X → S × R`. Then `fromPRPPRG prp prg` is the PRF-PRNG with key and state space `S`,
input space `X` and output space `R`, given by `P-Init(k) = k` and
`(s', R) ← P-Up(s, I) = G(Π_s(I))`. [ACD19, §4.3.2] takes `S = X = {0, 1}ⁿ`, defines only
this `P-Up`, and leaves `P-Init` implicit. -/
-- ANCHOR: fromPRPPRG
def fromPRPPRG (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) :
    PRFPRNGScheme S S X R where
  init k := k
  up s I := prg.gen (prp.perm s I)
-- ANCHOR_END: fromPRPPRG

/-- PRF-PRNG security of `fromPRPPRG` [ACD19, §4.3.2]. The statement is a placeholder. -/
theorem security
    [SampleableType S] [SampleableType X] [SampleableType R]
    [SampleableType (X → R)] [SampleableType (S × R)] [SampleableType (Equiv.Perm X)]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R))
    (adversary : PPPAdversary S X R) (q : ℕ) :
    (sorry : Prop) :=
  sorry

end PRFPRNGScheme
