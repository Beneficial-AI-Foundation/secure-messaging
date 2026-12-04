/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.CiphertextSimulatability

/-!
# A hidden-state dependency in ciphertext simulation

Consider views `(x, secret)` with `x` a uniform bit. The two distributions `(x, x)` and
`(x, !x)` have equal visible marginals. A continuation that reads the retained secret and tests
`x = secret` distinguishes them with probability one. Thus a marginal simulation equality
cannot by itself justify a continuation using the omitted state. This is a counterexample to
that inference, not an attack on either implemented RKEM.
-/

@[expose] public section

namespace RKEMScheme.CiphertextSimulatability.Retention

open OracleComp

/-- A visible bit together with an identical retained secret bit. -/
def real : ProbComp (Bool × Bool) := do
  let x ← $ᵗ Bool
  pure (x, x)

/-- The same visible bit with the opposite retained secret bit. -/
def simulated : ProbComp (Bool × Bool) := do
  let x ← $ᵗ Bool
  pure (x, !x)

/-- Discarding the secret yields identical visible computations. -/
theorem visible_eq : Prod.fst <$> real = Prod.fst <$> simulated := by
  simp [real, simulated]

/-- The continuation checking the visible bit against the retained secret always accepts the
real joint distribution. -/
theorem real_accept : Pr{let y ← (fun x : Bool × Bool => x.1 == x.2) <$> real}[y = true] = 1 := by
  simp [real]

/-- The same continuation always rejects the simulated joint distribution. -/
theorem simulated_reject :
    Pr{let y ← (fun x : Bool × Bool => x.1 == x.2) <$> simulated}[y = false] = 1 := by
  simp [simulated]

end RKEMScheme.CiphertextSimulatability.Retention
