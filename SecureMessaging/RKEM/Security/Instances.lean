/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.RandLeak
public import SecureMessaging.RKEM.Security.Simulation
public import SecureMessaging.RKEM.FromKEM.RatchetSimulatability
public import SecureMessaging.RKEM.FromDDHNonFS.RatchetSimulatability

/-!
# Key reconstruction and ratchet simulation for two RKEM constructions

* For the RKEM from a KEM, `kemRKEM.keygenReconstruction` uses the underlying KEM's
  reconstruction function. For the non-forward-secure DH RKEM, the generation coins are
  the scalar `x` of the key pair `(x • gen, x)` (`ddhRKEM.keygenReconstruction`).
* Every distinguisher has zero guessing advantage for base-key, updated-key and joint
  ciphertext simulation with either construction
  (`kemRKEM.simulationBounds`, `ddhRKEM.simulationBounds`).
-/

@[expose] public section

open OracleComp RKEMScheme

/-! ## RKEM from a KEM -/

namespace kemRKEM

/-- If the KEM's coins determine its key pair, they also determine the RKEM's fresh pair. -/
-- ANCHOR: kemKeygenReconstruction
def keygenReconstruction {K PK SK C : Type} (kem : KEMScheme ProbComp K PK SK C)
    (total : KEMScheme.TotalDecaps kem) (leak : kem.RandLeak)
    (keygen : leak.KeygenRand → PK × SK)
    (h : ∀ out, out ∈ support leak.keygenRleak → keygen out.2 = out.1) :
    (randLeak kem total leak).KeygenReconstruction
-- ANCHOR_END: kemKeygenReconstruction
where
  keygenA := fun _ => keygen
  keygenB := fun _ => keygen
  keygenA_eq := fun _ => h
  keygenB_eq := fun _ => h

variable {K PK SK C : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (total : kem.TotalDecaps) (leak : kem.RandLeak)

/-- B's joint ciphertext view has the same distribution in both branches. -/
theorem evalDistEq_ctxtSimJointDistB (par : Unit) :
    (scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par true =ᵈ
      (scheme kem total).ctxtSimJointDistB (ratchetSimulator kem total leak) par false := by
  simp only [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    renc, scheme, rdec, rkeygen, bind_assoc, pure_bind, Bool.true_eq_false, ↓reduceIte]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun k => ?_
  -- Move the updated pair before encapsulation and the fresh pair after it.
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun (e : C × K) =>
    OracleComp.EvalDistEq.bind_bind_swap (total.decapsTotal k.1.2 e.1) kem.keygen _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap (kem.encaps k.1.1) kem.keygen _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap kem.keygen kem.keygen _).trans ?_
  exact EvalDistEq.bind_right _ fun _ =>
    OracleComp.EvalDistEq.bind_bind_swap kem.keygen (kem.encaps k.1.1) _

/-- A's joint ciphertext view has the same distribution in both branches. -/
theorem evalDistEq_ctxtSimJointDistA (par : Unit) :
    (scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par true =ᵈ
      (scheme kem total).ctxtSimJointDistA (ratchetSimulator kem total leak) par false :=
  evalDistEq_ctxtSimJointDistB kem total leak par

/-- The KEM construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable :
    (scheme kem total).JointCtxtSimulatable (ratchetSimulator kem total leak) 0 :=
  jointCtxtSimulatable_zero_of_evalDistEq _ _ (evalDistEq_ctxtSimJointDistA kem total leak)
    (evalDistEq_ctxtSimJointDistB kem total leak)

/-- With total KEM decapsulation, the RKEM simulator achieves all three bounds with
zero error. -/
-- ANCHOR: kemSimulationBounds
theorem simulationBounds {K PK SK C : Type} (kem : KEMScheme ProbComp K PK SK C)
    (total : kem.TotalDecaps) (leak : kem.RandLeak) :
    (scheme kem total).SimulationBounds (ratchetSimulator kem total leak) 0 0 0
-- ANCHOR_END: kemSimulationBounds
where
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

/-! ## Non-forward-secure DH RKEM -/

namespace ddhRKEM

/-- The DH key pair `(x • gen, x)` is determined by the generation coins `x`. -/
-- ANCHOR: ddhKeygenReconstruction
def keygenReconstruction {F G : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] (gen : G) :
    (randLeak (F := F) gen).KeygenReconstruction
-- ANCHOR_END: ddhKeygenReconstruction
    := by
  refine ⟨fun _ (x : F) => (x • gen, x), fun _ (x : F) => (x • gen, x), ?_, ?_⟩
  all_goals
    intro par out hout
    change out ∈ support (do
      let x ← $ᵗ F
      pure ((x • gen, x), x)) at hout
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨x, _, rfl⟩ := hout
    rfl

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]

/-- B's joint ciphertext view has the same distribution in both branches. -/
theorem evalDistEq_ctxtSimJointDistB (gen : G) (par : Unit) :
    (scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par true =ᵈ
      (scheme (F := F) gen).ctxtSimJointDistB (ratchetSimulator gen) par false := by
  simp [RKEMScheme.ctxtSimJointDistB, ratchetSimulator, rsimKey1, rsimCtxt, randLeak,
    rkeygenRleak, scheme, rkeygen, renc, rdec, smul_smul, mul_comm]

/-- A's joint ciphertext view has the same distribution in both branches. -/
theorem evalDistEq_ctxtSimJointDistA (gen : G) (par : Unit) :
    (scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par true =ᵈ
      (scheme (F := F) gen).ctxtSimJointDistA (ratchetSimulator gen) par false :=
  evalDistEq_ctxtSimJointDistB gen par

/-- The non-forward-secure DH construction has perfect joint ciphertext simulatability. -/
theorem jointCtxtSimulatable (gen : G) :
    (scheme (F := F) gen).JointCtxtSimulatable (ratchetSimulator gen) 0 :=
  jointCtxtSimulatable_zero_of_evalDistEq _ _ (evalDistEq_ctxtSimJointDistA gen)
    (evalDistEq_ctxtSimJointDistB gen)

/-- The non-forward-secure DH simulator achieves all three bounds with zero error. -/
-- ANCHOR: ddhSimulationBounds
theorem simulationBounds {F G : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] (gen : G) :
    (scheme (F := F) gen).SimulationBounds (ratchetSimulator gen) 0 0 0
-- ANCHOR_END: ddhSimulationBounds
where
  base := fun advA advB =>
    (keyBaseSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyBaseSimDistA gen) (evalDistEq_keyBaseSimDistB gen) advA advB).le
  update := fun advA advB =>
    (keyUpdSimAdvantage_eq_zero_of_evalDistEq _ _
      (evalDistEq_keyUpdSimDistA gen) (evalDistEq_keyUpdSimDistB gen) advA advB).le
  ciphertext := jointCtxtSimulatable gen

end ddhRKEM
