/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.CiphertextSimulatability
public import SecureMessaging.RKEM.FromKEM.RatchetSimulatability
public import SecureMessaging.RKEM.FromDDHNonFS.RatchetSimulatability

/-!
# Joint ciphertext simulation for the implemented RKEMs

The existing KEM and non-forward-secure DH simulators preserve the joint distribution even
when the ciphertext-simulation view retains the updated secret key used in the next round.
Both constructions satisfy this stronger simulation condition with zero error.
-/

@[expose] public section

open OracleComp RKEMScheme ToVCVio

namespace kemRKEM

variable {K PK SK C : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (total : kem.TotalDecaps) (leak : kem.RandLeak)

/-- KEM ciphertext simulation preserves the joint view including the updated secret key. -/
theorem evalDistEq_ctxtSimJointDistB (par : Unit) :
    (scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par true =ᵈ
      (scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par false := by
  simp only [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    renc, scheme, rdec, rkeygen, bind_assoc, pure_bind, Bool.true_eq_false, ↓reduceIte]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun k => ?_
  -- Reorder the four draws `g, e, d, h` of the real side into `h, e, g, d`, the simulated order.
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun (e : C × K) =>
    OracleComp.EvalDistEq.bind_bind_swap (total.decapsTotal k.1.2 e.1) kem.keygen _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap (kem.encaps k.1.1) kem.keygen _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap kem.keygen kem.keygen _).trans ?_
  exact EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap kem.keygen (kem.encaps k.1.1) _

/-- The version of `evalDistEq_ctxtSimJointDistB` for A. -/
theorem evalDistEq_ctxtSimJointDistA (par : Unit) :
    (scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par true =ᵈ
      (scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par false :=
  evalDistEq_ctxtSimJointDistB kem total leak par

/-- The KEM construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable :
    (scheme kem total).JointCtxtSimulatable (ratchetSimulator kem total leak) 0 :=
  jointCtxtSimulatable_zero_of_evalDistEq _ _ (evalDistEq_ctxtSimJointDistA kem total leak)
    (evalDistEq_ctxtSimJointDistB kem total leak)

end kemRKEM

namespace ddhRKEM

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]

/-- Non-forward-secure DH ciphertext simulation preserves the joint view including the
updated secret scalar. -/
theorem evalDistEq_ctxtSimJointDistB (gen : G) (par : Unit) :
    (scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par true =ᵈ
      (scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par false := by
  simp [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    rkeygenRleak, scheme, rkeygen, renc, rdec, smul_smul, mul_comm]

/-- The version of `evalDistEq_ctxtSimJointDistB` for A. -/
theorem evalDistEq_ctxtSimJointDistA (gen : G) (par : Unit) :
    (scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par true =ᵈ
      (scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par false :=
  evalDistEq_ctxtSimJointDistB gen par

/-- The non-forward-secure DH construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable (gen : G) :
    (scheme (F := F) gen).JointCtxtSimulatable (ratchetSimulator gen) 0 :=
  jointCtxtSimulatable_zero_of_evalDistEq _ _ (evalDistEq_ctxtSimJointDistA gen)
    (evalDistEq_ctxtSimJointDistB gen)

end ddhRKEM
