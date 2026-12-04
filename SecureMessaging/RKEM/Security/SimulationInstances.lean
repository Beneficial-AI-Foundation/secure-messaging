/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Simulation
public import SecureMessaging.RKEM.CiphertextSimulatability.Instances

/-!
# Strengthened simulation bounds for the implemented RKEMs

The KEM and non-forward-secure DH constructions satisfy all three simulation conditions with
zero error, using their existing simulators. The ciphertext condition retains the updated
secret key. These statements concern simulation; forward security is a separate assumption.
-/

@[expose] public section

open RKEMScheme

namespace kemRKEM

/-- The existing KEM simulator satisfies the strengthened simulation package with zero error. -/
theorem simulationBounds {K PK SK C : Type} (kem : KEMScheme ProbComp K PK SK C)
    (total : kem.TotalDecaps) (leak : kem.RandLeak) :
    (scheme kem total).SimulationBounds (ratchetSimulator kem total leak) 0 0 0 where
  base := fun advA advB =>
    (keyBaseSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyBaseSimDistA kem total leak) (evalDistEq_keyBaseSimDistB kem total leak)
      advA advB).le
  update := fun advA advB =>
    (keyUpdSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyUpdSimDistA kem total leak) (evalDistEq_keyUpdSimDistB kem total leak)
      advA advB).le
  ciphertext := jointCtxtSimulatable kem total leak

end kemRKEM

namespace ddhRKEM

/-- The existing DH simulator satisfies the strengthened simulation package with zero error.
This does not assert FS-IND-CPA security for the non-forward-secure DH construction. -/
theorem simulationBounds {F G : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] (gen : G) :
    (scheme (F := F) gen).SimulationBounds (ratchetSimulator gen) 0 0 0 where
  base := fun advA advB =>
    (keyBaseSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyBaseSimDistA gen) (evalDistEq_keyBaseSimDistB gen) advA advB).le
  update := fun advA advB =>
    (keyUpdSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyUpdSimDistA gen) (evalDistEq_keyUpdSimDistB gen) advA advB).le
  ciphertext := jointCtxtSimulatable gen

end ddhRKEM
