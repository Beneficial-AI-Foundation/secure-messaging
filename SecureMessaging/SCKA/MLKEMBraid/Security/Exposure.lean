/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Correctness.Invariant
public import SecureMessaging.SCKA.MLKEMBraid.Construction

/-!
# State and randomness in the exposure policy of Braid

The exposure policy `Braid.vuln` is defined by three predicates on a party state: `holdsSecret`,
`authUpdated` and `samplesRand`. This module proves what each predicate states about a party
state `st` at an epoch `e`, or about the coins of a leaking send from `st`.

**Main results.**

- *KEM secrets* (`State.holdsSecret_eq`). The predicate `st.holdsSecret` is true exactly when
  `st` stores a decapsulation key or a first-stage encapsulation state.
- *Authenticator state* (`LocalPayloadInv.authState_eq`). Let `t := st.authEpoch` be the
  epoch of the next update, either `e` or `e + 1`. Under the local transcript invariant
  `LocalPayloadInv`, the stored authenticator state is the one obtained from the transcript
  through epoch `t - 1`.
- *Send randomness* (`samplesRand_iff_sendRleak`). Every possible leaking send from `st`
  discloses fresh coins exactly when it runs key generation or first-stage encapsulation
  (`st.samplesRand`).
-/

@[expose] public section

open OracleComp

namespace Braid

variable {P : Parameters ProbComp} {InitKey AuthState : Type}

/-- The decapsulation key stored in a party state, if any. -/
def State.sk? : State P AuthState → Option P.SK
  | .keysSampled _ _ sk .. | .headerSent _ _ sk .. | .ct1Received _ _ sk ..
  | .ekSentCt1Received _ _ sk .. => some sk
  | _ => none

/-- The first-stage encapsulation state stored in a party state, if any. -/
def State.encapsSt? : State P AuthState → Option P.inc.St
  | .ct1Sampled _ _ _ es .. | .ekReceivedCt1Sampled _ _ es .. | .ct1Acknowledged _ _ _ es .. =>
    some es
  | _ => none

/-- `holdsSecret` holds iff the party state stores a decapsulation key or a first-stage
encapsulation state. -/
-- ANCHOR: Braid_holdsSecret_eq
theorem State.holdsSecret_eq (st : State P AuthState) :
    st.holdsSecret = (st.sk?.isSome || st.encapsSt?.isSome)
-- ANCHOR_END: Braid_holdsSecret_eq
    := by cases st <;> rfl

/-- The authenticator state stored in a party state. -/
def State.authState : State P AuthState → AuthState
  | .keysUnsampled _ a | .keysSampled _ a .. | .headerSent _ a .. | .ct1Received _ a ..
  | .ekSentCt1Received _ a .. | .noHeaderReceived _ a .. | .headerReceived _ a ..
  | .ct1Sampled _ a .. | .ekReceivedCt1Sampled _ a .. | .ct1Acknowledged _ a ..
  | .ct2Sampled _ a .. => a

/-- The epoch whose update consumes the authenticator state stored in `st`. -/
def State.authEpoch (st : State P AuthState) : ℕ :=
  if st.authUpdated then st.epoch + 1 else st.epoch

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
  (P.inc.C₁ × P.inc.C₂) P.Mac)

/-- Under `LocalPayloadInv`, the stored authenticator state is the transcript authenticator at
`st.authEpoch - 1`. -/
-- ANCHOR: Braid_authState_eq
theorem LocalPayloadInv.authState_eq {ik : InitKey} {T : ℕ → EpochTranscript P}
    {st : State P AuthState} (h : LocalPayloadInv auth ik T st) :
    st.authState = transcriptAuth auth ik T (st.authEpoch - 1)
-- ANCHOR_END: Braid_authState_eq
    := by
  cases st <;> exact h.1

/-- For a possible leaking send from `st`, `samplesRand` holds iff the disclosed randomness is not
`SendRand.none`. -/
-- ANCHOR: Braid_samplesRand_iff_sendRleak
theorem samplesRand_iff_sendRleak {st : State P AuthState}
    (irl : P.kem.IncrementalRandLeak P.inc) {coins : SendRand irl.KeygenRand irl.Encaps1Rand}
    (hc : coins ∈ support (Prod.snd <$> sendRleak P irl auth st)) :
    st.samplesRand = true ↔ coins ≠ .none
-- ANCHOR_END: Braid_samplesRand_iff_sendRleak
    := by
  rw [map_snd_sendRleak] at hc
  cases st <;> simp only [State.samplesRand] at *
  all_goals first
    | rw [mem_support_pure_iff] at hc; subst coins; simp only [Bool.false_eq_true, ne_eq,
        not_true_eq_false]
    | rw [support_map] at hc; obtain ⟨_, _, rfl⟩ := hc; simp only [ne_eq, reduceCtorEq,
        not_false_eq_true]

end Braid
