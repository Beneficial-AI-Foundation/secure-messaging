/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Construction

/-!
# Lemmas about the Opp-RKEM-CKA construction

* `mem_vuln_iff`: corruption exposes a positive epoch `t` iff the party holds a decapsulation key
  for `t` or the fresh decapsulation key for `t + 1`.
* `Acknowledgements.getElem_eq` and `Role.peer_peer` are `simp` lemmas for `ACK[t]` and
  `Role.peer`.
-/

@[expose] public section

namespace oppRkemCKA

open scoped EpochTable

variable {Par EK DK CT Sym : Type}

/-- Taking the peer twice recovers the original party. -/
@[simp] theorem Role.peer_peer (role : Role) : role.peer.peer = role := by
  cases role <;> rfl

-- ANCHOR: mem_vuln_iff
/-- Corruption exposes a positive epoch `t` iff the party holds a decapsulation key for `t`
or the fresh decapsulation key for `t + 1`. -/
theorem mem_vuln_iff (st : State Par EK DK CT Sym) (t : ℕ) (ht : 0 < t) :
    t ∈ vuln st ↔ st.req.dk[(t : ℤ)].isSome ∨
      (st.req.dk[(t : ℤ) + 1].isSome ∧ ¬st.req.updated[(t : ℤ) + 1])
-- ANCHOR_END: mem_vuln_iff
    := by
  have stored (i : ℤ) : i ∈ (st.req.dk.map Prod.fst).toFinset ↔ (st.req.dk.lookup i).isSome := by
    simp only [List.mem_toFinset, List.mem_map, List.lookup_isSome_iff, beq_iff_eq]
    simp only [eq_comm]
  have pos (i : ℤ) : 0 < i ∧ i.toNat = t ↔ i = (t : ℤ) := by omega
  simp only [vuln, positiveEpochs, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
    sub_eq_iff_eq_add, exists_eq_right, stored]
  simp only [and_assoc, pos, exists_eq_right, EpochTable.getElem_list,
    EpochTable.getElem_finset, decide_eq_true_eq]

/-- `ACK[t]` tests membership of `t` in both sets of acknowledged epochs. -/
@[simp] theorem Acknowledgements.getElem_eq (ACK : Acknowledgements) (t : ℤ) :
    ACK[t] = ⟨decide (t ∈ ACK.ekRec), decide (t ∈ ACK.ctRec)⟩ := rfl

end oppRkemCKA
