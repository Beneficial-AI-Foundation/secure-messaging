/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Basic
public import SecureMessaging.SCKA.Security

/-!
# Opp-RKEM security interface

Corruption exposes the positive epochs determined by retained fresh and updated secret keys.
A leaking send exposes its encapsulation epoch and the following receiving epoch whenever it
generates a key pair or encapsulates. Encapsulation coins can determine the updated secret key,
as in RKEM-from-KEM, so the following epoch must also be excluded from challenges.
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp

variable {Par EK DK CT K Sym RKey REnc : Type}

-- ANCHOR: vulnRleak
/-- The positive epochs associated with encapsulation at integer epoch `e`. -/
def roundExposure (e : ℤ) : Finset ℕ :=
  (({e, e + 1} : Finset ℤ).filter fun t => 0 < t).image Int.toNat

/-- Epochs exposed by the returned coins of a send from `st`. Fresh key generation advances
the responder by two; otherwise encapsulation uses its existing responder epoch. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  if coins.keygenRand.isSome then roundExposure (st.res.resEpoch + 2)
  else if coins.encapsRand.isSome then roundExposure st.res.resEpoch else ∅
-- ANCHOR_END: vulnRleak

/-- Corruption and send-randomness exposure for either role. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

/-- The full SCKA oracle interface for Opp-RKEM. -/
abbrev securitySpec {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (Sym : Type) :=
  SCKAScheme.sckaSecuritySpec (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
    (Message Sym) (SendRand leak.KeygenRand leak.EncRand)

/-- An adversary with access to sends, deliveries, challenges, corruptions, and leaking sends. -/
abbrev SecurityAdversary {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (Sym : Type) := OracleComp (securitySpec leak Sym) Bool

/-- Every response path makes at most `q` ordinary and leaking send queries combined. -/
-- ANCHOR: SecuritySendQueryBound
def SecuritySendQueryBound {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (adv : SecurityAdversary leak Sym) (q : ℕ) : Prop :=
  adv.IsQueryBoundP (fun t => SCKAScheme.sckaSecuritySpec.isSendQuery t = true) q
-- ANCHOR_END: SecuritySendQueryBound

/-- Every epoch excluded by a round exposure is positive. -/
theorem roundExposure_pos {e : ℤ} {t : ℕ} (h : t ∈ roundExposure e) : 0 < t := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  have := (Finset.mem_filter.mp hi).2
  omega

/-- Every epoch excluded by send randomness exposure is positive. -/
theorem vulnRleak_pos (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc)
    {t : ℕ} (h : t ∈ vulnRleak st coins) : 0 < t := by
  unfold vulnRleak at h
  split at h
  · exact roundExposure_pos h
  · split at h
    · exact roundExposure_pos h
    · simp at h

/-- A send without new random choices exposes no epochs through its returned coins. -/
@[simp] theorem vulnRleak_none (st : State Par EK DK CT Sym) :
    vulnRleak st ({ keygenRand := none, encapsRand := none } : SendRand RKey REnc) = ∅ := rfl

/-- Forgetting A's returned coins gives its ordinary send. -/
theorem sendArleak_forget (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :
    (do
      let out ← sendArleak rkem ecEk ecCt leak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
      sendA rkem ecEk ecCt st := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def, eraseSendRand] using
    sendArleak_erase rkem ecEk ecCt leak st

/-- Forgetting B's returned coins gives its ordinary send. -/
theorem sendBrleak_forget (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :
    (do
      let out ← sendBrleak rkem ecEk ecCt leak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
      sendB rkem ecEk ecCt st := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def, eraseSendRand] using
    sendBrleak_erase rkem ecEk ecCt leak st

end oppRkemCKA
