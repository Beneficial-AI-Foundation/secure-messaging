/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.CryptoFoundations.PRPSwitching
public import SecureMessaging.AEAD.FromGCM.Security.PrfHop

/-!
# GCM: PRP/PRF switching

A block cipher is modelled as a pseudorandom permutation (PRP), but the PRF hop assumed it
to be a pseudorandom function. The switching lemma of Bellare and Rogaway [BR] bounds the
difference.

`prfReduction` makes at most `q = n + 2` function-oracle queries, with `n = ⌈L/128⌉`
(`prfReduction_isQueryBoundP`). The adaptive switching bound
`PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_birthday` applies with `N = 2¹²⁸` and gives
`(n + 2)(n + 1) / 2¹²⁹`.

Main results:
- `abs_prfAdvantage_sub_prpAdvantage_le`: the PRF and PRP advantages of `prfReduction` differ
  by at most `(n + 2)(n + 1) / 2¹²⁹`.
- `prfAdvantage_le_prpAdvantage_switching`: the one-sided form used by `Security.lean`.

## References

- [BR] Bellare, Rogaway. *Code-Based Game-Playing Proofs and the Security of Triple Encryption.*
  EUROCRYPT 2006, https://eprint.iacr.org/2004/331.pdf
-/

@[expose] public section

open OracleSpec OracleComp GCM AEADScheme PRPScheme

namespace GCM

/-- PRP/PRF switching [BR] at `prfReduction`. Let `q = ⌈L/128⌉ + 2`. Then the PRF and PRP
advantages of `prfReduction` differ by at most `q(q − 1) / 2¹²⁹`. -/
theorem abs_prfAdvantage_sub_prpAdvantage_le {K : Type}
    (prp : PRPScheme K (BitVec 128)) (iv : BitVec 96) (L : ℕ)
    (adv : OneTimeCCAAdversary SupportedAAD (BitVec L) (BitVec L × BitVec 128)) :
    |(PRFScheme.prfAdvantage prp.toPRFScheme (prfReduction iv L adv)).toReal -
      (PRPScheme.prpAdvantage prp (prfReduction iv L adv)).toReal| ≤
      ((((L + 127) / 128 : ℕ) : ℝ) + 2) * ((((L + 127) / 128 : ℕ) : ℝ) + 1)
        / 2 ^ (129 : ℕ) := by
  have hq : (prfReduction iv L adv).IsQueryBoundP (fun t => t.isRight = true)
      ((L + 127) / 128 + 2) :=
    (isQueryBoundP_congr_pred fun t => by cases t <;> simp only [Bool.false_eq_true,
        Sum.isRight_inl, Sum.isRight_inr]).mp
      (prfReduction_isQueryBoundP iv L adv)
  refine (abs_prfAdvantage_sub_prpAdvantage_le_birthday prp _ _ hq).trans (le_of_eq ?_)
  rw [ToVCVio.natCast_card_bitVec]
  push_cast
  ring

/-- One-sided form of `abs_prfAdvantage_sub_prpAdvantage_le`. -/
-- ANCHOR: prfAdvantage_le_prpAdvantage_switching
theorem prfAdvantage_le_prpAdvantage_switching {K : Type}
    (prp : PRPScheme K (BitVec 128)) (iv : BitVec 96) (L : ℕ)
    (adv : OneTimeCCAAdversary SupportedAAD (BitVec L) (BitVec L × BitVec 128)) :
    (PRFScheme.prfAdvantage prp.toPRFScheme (prfReduction iv L adv)).toReal ≤
      (PRPScheme.prpAdvantage prp (prfReduction iv L adv)).toReal +
      ((((L + 127) / 128 : ℕ) : ℝ) + 2) * ((((L + 127) / 128 : ℕ) : ℝ) + 1)
        / 2 ^ (129 : ℕ)
-- ANCHOR_END: prfAdvantage_le_prpAdvantage_switching
    := by
  have h := (abs_le.mp (abs_prfAdvantage_sub_prpAdvantage_le prp iv L adv)).2
  linarith

end GCM
