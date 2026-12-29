/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Correctness.Transfer
public import SecureMessaging.SCKA.SPQR.Correctness

/-!
# Transfer of the SPQR correctness bound

Let `Π := scheme P auth sampleInitKey` with sound stream decoders.
`correctness_error_le_of_budgeted_transfer` gives the bound of `SPQR.correctness_error_le` to every
SCKA scheme `S₁` that meets `SCKAScheme.BudgetedTransferObligations` against `Π` with a send
budget `B`, for every adversary with at most `q < B` send queries. The obligations use the
invariant `True` for `Π`. Thus they do not mention the invariant and the potential of the proof of
`SPQR.correctness_error_le`.

## Proof

`SCKAScheme.BudgetedTransferObligations.mono` weakens the obligations to the invariant of
`SPQR.potentialBound`, and `SCKAScheme.correctness_error_le_of_budgeted_transfer` applies.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace SPQR

/-- Let `Π := scheme P auth sampleInitKey` and let `ε` be the correctness error of `P.det.toKEM`.
Assume that the four stream decoders of `P` are sound, and that `S₁` meets the obligations
`BudgetedTransferObligations` against `Π` with the invariant `True` of `Π`, an invariant `Inv₁` of
`S₁`, the relations `RA`, `RB`, `RM` and the budget `budget`. Let `adv` make at most
`q` send queries, with `q < budget`. Then `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. -/
-- ANCHOR: SPQR_correctness_error_le_of_budgeted_transfer
theorem correctness_error_le_of_budgeted_transfer
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    {IK₁ StA₁ StB₁ Rho₁ Rand₁ : Type}
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ P.EpochKey Rho₁ Rand₁)
    (Inv₁ : SCKAScheme.GameState StA₁ StB₁ P.EpochKey Rho₁ → Prop)
    (RA : StA₁ → Chunked.PartyState P AuthState → Prop)
    (RB : StB₁ → Chunked.PartyState P AuthState → Prop)
    (RM : Rho₁ → Chunked.Message P.Sym → Prop) (budget : ℕ)
    (hob : SCKAScheme.BudgetedTransferObligations S₁ (scheme P auth sampleInitKey)
      (fun _ _ => True) Inv₁ RA RB RM budget)
    (adv : SCKAScheme.SCKACorrectnessAdversary Rho₁) (q : ℕ)
    (hq : SCKAScheme.SendQueryBound adv q) (hqB : q < budget) :
    1 - Pr{let x ← SCKAScheme.correctnessExp S₁ adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: SPQR_correctness_error_le_of_budgeted_transfer
    :=
  SCKAScheme.correctness_error_le_of_budgeted_transfer S₁
    (potentialBound P auth sampleInitKey hHdrSound hEkSound hCt1Sound hCt2Sound) Inv₁ RA RB RM
    budget (hob.mono fun _ _ _ => trivial) adv q hq hqB

end SPQR
