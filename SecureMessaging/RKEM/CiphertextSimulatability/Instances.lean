/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.RKEM.CiphertextSimulatability
import SecureMessaging.RKEM.FromKEM.RatchetSimulatability
import SecureMessaging.RKEM.FromDDHNonFS.RatchetSimulatability

/-!
# Joint ciphertext simulation for the implemented RKEMs

The existing KEM and non-forward-secure DH simulators preserve the joint distribution even
when the ciphertext-simulation view retains the updated secret key used in the next round.
Both constructions satisfy this stronger simulation condition with zero error.
-/

open OracleComp RKEMScheme ToVCVio

namespace kemRKEM

variable {K PK SK C : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (total : kem.TotalDecaps) (leak : kem.RandLeak)

/-- KEM ciphertext simulation preserves the joint view including the updated secret key. -/
theorem evalDist_ctxtSimJointDistB (par : Unit) :
    𝒟[(scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par true] =
      𝒟[(scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par false] := by
  simp only [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    renc, scheme, rdec, rkeygen, bind_assoc, pure_bind, Bool.true_eq_false, ↓reduceIte]
  refine evalDist_ext fun y => ?_
  refine probOutput_bind_congr fun p _ => ?_
  refine probOutput_bind_congr fun q _ => ?_
  refine (probOutput_bind_congr fun k1 _ => (probOutput_bind_congr fun e _ =>
    probOutput_bind_bind_swap _ _ _ _).trans (probOutput_bind_bind_swap _ _ _ _)).trans ?_
  refine (probOutput_bind_bind_swap _ _ _ _).trans ?_
  refine (probOutput_bind_congr fun k1 _ => probOutput_bind_bind_swap _ _ _ _).symm.trans ?_
  rfl

/-- The version of `evalDist_ctxtSimJointDistB` for A. -/
theorem evalDist_ctxtSimJointDistA (par : Unit) :
    𝒟[(scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par true] =
      𝒟[(scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par false] :=
  evalDist_ctxtSimJointDistB kem total leak par

/-- The KEM construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable :
    (scheme kem total).JointCtxtSimulatable (ratchetSimulator kem total leak) 0 :=
  jointCtxtSimulatable_zero_of_evalDist_eq _ _ (evalDist_ctxtSimJointDistA kem total leak)
    (evalDist_ctxtSimJointDistB kem total leak)

end kemRKEM

namespace ddhRKEM

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]

/-- Non-forward-secure DH ciphertext simulation preserves the joint view including the
updated secret scalar. -/
theorem evalDist_ctxtSimJointDistB (gen : G) (par : Unit) :
    𝒟[(scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par true] =
      𝒟[(scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par false] := by
  simp [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    rkeygenRleak, scheme, rkeygen, renc, rdec, smul_smul, mul_comm]

/-- The version of `evalDist_ctxtSimJointDistB` for A. -/
theorem evalDist_ctxtSimJointDistA (gen : G) (par : Unit) :
    𝒟[(scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par true] =
      𝒟[(scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par false] :=
  evalDist_ctxtSimJointDistB gen par

/-- The non-forward-secure DH construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable (gen : G) :
    (scheme (F := F) gen).JointCtxtSimulatable (ratchetSimulator gen) 0 :=
  jointCtxtSimulatable_zero_of_evalDist_eq _ _ (evalDist_ctxtSimJointDistA gen)
    (evalDist_ctxtSimJointDistB gen)

end ddhRKEM
