/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.CKA.FromKEM.Construction

/-!
# CKA from KEM — Basic Results for Correctness and Security

The randomness-leaking send and send oracles agree with their ordinary
counterparts once the leaked sender randomness is projected away. This file
proves these facts by lifting the `KEMScheme.RandLeak` fields `keygen_fst`
and `encaps_fst` from the two KEM calls to the CKA send algorithm and then to
the game oracles.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme

universe u

namespace kemCKA

/-- Project a randomness-leaking send output to the ordinary send output. -/
def sendWithRandFst {K PK SK C Rand : Type}
    (out? : Option (K × Message C PK × State PK SK × Rand)) :
    Option (K × Message C PK × State PK SK) :=
  out?.map fun | (key, msg, st, _rand) => (key, msg, st)

/-- Project a randomness-leaking send-oracle output to the ordinary send-oracle
output. The oracle layer returns `(message, key, rand)` rather than the
algorithm-level `(key, message, state, rand)`.
-/
def sendOracleWithRandFst {K Rho Rand : Type}
    (out? : Option (Rho × K × Rand)) : Option (Rho × K) :=
  out?.map fun | (rho, key, _rand) => (rho, key)

/-- The randomness-leaking send agrees with the ordinary send after projecting
away the leaked sender randomness. This lifts the `RandLeak` fields
`encaps_fst` and `keygen_fst` to the CKA send algorithm.
-/
theorem send_rleak_fst_eq_send
    {m : Type → Type u} [Monad m] [LawfulMonad m]
    {K PK SK C : Type}
    (kem : KEMScheme m K PK SK C)
    (leak : RandLeak kem)
    (st : State PK SK) :
    sendWithRandFst <$> sendRleak kem leak st = send kem st := by
  cases st with
  | sendReady pk =>
      simp only [send, sendRleak]
      rw [← leak.encaps_fst pk]
      simp only [map_bind, bind_assoc, pure_bind]
      refine bind_congr fun ⟨⟨c, key⟩, rEnc⟩ => ?_
      rw [← leak.keygen_fst]
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun ⟨⟨pk', sk'⟩, rKeygen⟩ => ?_
      simp only [map_pure, sendWithRandFst, Option.map_some]
  | recvReady sk => simp only [sendRleak, map_pure, sendWithRandFst, Option.map_none, send]

/-- When the turn check succeeds and the PCS leakage check allows a randomness-
leak query, the A-side rleak send oracle agrees with the ordinary A-side send
oracle after projecting away sender randomness.

The `allowCorrPCS` hypothesis is necessary because the rleak oracle returns
`none` when randomness leakage is too close to the challenge epoch, while the
ordinary send oracle has no leakage check.
-/
theorem oracleSendA_rleak_fst_eq_oracleSendA
    {K PK SK C : Type}
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : DeterministicDecaps kem)
    (leak : RandLeak kem)
    (gp : CKAScheme.GameParams)
    (s : CKAScheme.GameState (State PK SK) K (Message C PK))
    (hValid : CKAScheme.validStep s.lastAction .sendA = true)
    (hPCS : CKAScheme.allowCorrPCS gp { s with tA := s.tA + 1 } = true) :
    (sendOracleWithRandFst <$>
        (CKAScheme.oracleSendArleak gp (scheme kem hDet leak) ())).run s =
      (CKAScheme.oracleSendA (scheme kem hDet leak) ()).run s := by
  cases hst : s.stA with
  | recvReady sk =>
      simp only [CKAScheme.oracleSendArleak, scheme, sendRleak, bind_pure_comp, QueryImpl.mk_apply,
          map_bind, StateT.run_bind, StateT.run_get, StateT.run_map, sendOracleWithRandFst,
          pure_bind, hValid, ↓reduceIte, hst, liftM_pure, ite_self, StateT.run_pure, map_pure,
          Option.map_none, CKAScheme.oracleSendA, send]
  | sendReady pk =>
      rw [hst] at hPCS
      simp only [CKAScheme.oracleSendArleak, scheme, sendRleak, bind_pure_comp,
        map_bind, StateT.run_bind, StateT.run_get, StateT.run_map,
        sendOracleWithRandFst, pure_bind, hValid, ite_true, hst, hPCS,
        liftM_bind, liftM_map, bind_assoc, bind_map_left, StateT.run_monadLift,
        monadLift_self, StateT.run_set, map_pure, Functor.map_map,
        Option.map_some, CKAScheme.oracleSendA, send]
      rw [← leak.encaps_fst pk, ← leak.keygen_fst]
      simp only [bind_pure_comp, Functor.map_map, bind_map_left]

/-- When the turn check succeeds and the PCS leakage check allows a randomness-
leak query, the B-side rleak send oracle agrees with the ordinary B-side send
oracle after projecting away sender randomness.

The `allowCorrPCS` hypothesis is necessary because the rleak oracle returns
`none` when randomness leakage is too close to the challenge epoch, while the
ordinary send oracle has no leakage check.
-/
theorem oracleSendB_rleak_fst_eq_oracleSendB
    {K PK SK C : Type}
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : DeterministicDecaps kem)
    (leak : RandLeak kem)
    (gp : CKAScheme.GameParams)
    (s : CKAScheme.GameState (State PK SK) K (Message C PK))
    (hValid : CKAScheme.validStep s.lastAction .sendB = true)
    (hPCS : CKAScheme.allowCorrPCS gp { s with tB := s.tB + 1 } = true) :
    (sendOracleWithRandFst <$>
        (CKAScheme.oracleSendBrleak gp (scheme kem hDet leak) ())).run s =
      (CKAScheme.oracleSendB (scheme kem hDet leak) ()).run s := by
  cases hst : s.stB with
  | recvReady sk =>
      simp only [CKAScheme.oracleSendBrleak, scheme, sendRleak, bind_pure_comp, QueryImpl.mk_apply,
          map_bind, StateT.run_bind, StateT.run_get, StateT.run_map, sendOracleWithRandFst,
          pure_bind, hValid, ↓reduceIte, hst, liftM_pure, ite_self, StateT.run_pure, map_pure,
          Option.map_none, CKAScheme.oracleSendB, send]
  | sendReady pk =>
      rw [hst] at hPCS
      simp only [CKAScheme.oracleSendBrleak, scheme, sendRleak, bind_pure_comp,
        map_bind, StateT.run_bind, StateT.run_get, StateT.run_map,
        sendOracleWithRandFst, pure_bind, hValid, ite_true, hst, hPCS,
        liftM_bind, liftM_map, bind_assoc, bind_map_left, StateT.run_monadLift,
        monadLift_self, StateT.run_set, map_pure, Functor.map_map,
        Option.map_some, CKAScheme.oracleSendB, send]
      rw [← leak.encaps_fst pk, ← leak.keygen_fst]
      simp only [bind_pure_comp, Functor.map_map, bind_map_left]

end kemCKA
