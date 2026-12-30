/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant

/-!
# Opp-RKEM initialization invariant

Both initial parties agree with the bootstrap transcript containing B's initial updated pair.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Both initialized parties satisfy the local invariant for the bootstrap transcript. -/
theorem partyInv_initial (role : Role) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    PartyInv (K := K) role ecEk ecCt (Transcript.initial ik.2)
      (initialState role ik) (initialState role.peer ik)
      (fun _ => none) (fun _ => none) 0 := by
  cases role <;> constructor <;> intros
  all_goals
    simp_all only [initialState, initA, initB, ↓reduceIte, Int.reduceNeg, Int.neg_emod_two,
      Int.one_emod_two, Role.resParity, EuclideanDomain.zero_mod, Role.reqParity,
      Std.le_refl, Left.neg_nonpos_iff, zero_le_one, Finset.mem_insert, Finset.mem_singleton,
      neg_eq_zero, one_ne_zero, or_false, zero_eq_neg, or_true, and_self, zero_ne_one,
      Role.peer, reduceCtorEq, Int.reduceAdd, neg_le_self_iff, Transcript.initial,
      Option.isSome_ite, zero_lt_one, EuclideanDomain.mod_eq_zero,
      neg_add_cancel, ite_eq_right_iff, imp_false,
      List.lookup_nil, not_or, Transcript.secret, Option.isSome_none, Bool.false_eq_true,
      Transcript.updatedPair, Option.map_none, right_eq_ite_iff, and_imp,
      Finset.notMem_empty, false_iff, or_self, lt_self_iff_false,
      sub_eq_neg_self, Function.update_apply, Option.ite_none_right_eq_some,
      Option.some.injEq, Transcript.public, sub_self, Option.map_some,
      zero_add, EpochTranscript.key, EpochTranscript.receivedKey, ite_self,
      BufferConsistent, Acknowledgements.sendingHorizon,
      zero_le, Nat.ofNat_nonneg, Option.isSome_some]
  all_goals first | omega | (split_ifs <;> simp_all; omega)

end oppRkemCKA
