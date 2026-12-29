/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Relation
public import SecureMessaging.SCKA.Security.Hybrids

/-!
# Simulating an epoch in the stopped game

This module proves that the simulated game of an epoch, which runs that epoch on the public
KEM values alone, accepts as often as the honest game on the same KEM samples.

Fix a possible outcome of key generation and first-stage encapsulation for epoch `e`
(`sampleMaterial`). The *honest game* uses these samples at `e`. The *simulated game* keeps
the same public key, ciphertext and authenticator update but uses dummy KEM secrets. The hiding
map `hideState` relates the resulting party states and epoch-key tables (`Reduction.Relation`).

Both games run the same adversary from the same initial key and return `false` at the first
exposure of a chosen epoch `e' ∈ P.secretSpan e`: `e`, or under the keyed policy also `e + 1`.

**Main result** (`prEvent_stoppedRun_sim_eq_honest`). Assume sound stream decoders. Suppose
the common challenge oracle commutes with `hideState` and can only change the state by
marking the queried epoch as challenged when it is unexposed (`RecordsChallenges`). Then
for every adversary and initial key,

`Pr[simulated game = true] = Pr[honest game = true]`.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open RatchetedAuthenticator (authAt)
open SCKAScheme (hideKey hideKeys_of_ne hideKeys_self hideKeys_update knownPrefix_update_hideKeys
  hideKeys_beq_hideKey)

namespace Braid.Security

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)
  (e : ℕ) {e' : ℕ} (d : Dummies P) (τ : P.EpochKey)

/-! ### Hiding the game-state updates -/

section Updates

variable [DecidableEq P.EpochKey]

/-- The sender's key table records any key output by the send. -/
private theorem keysAt_sendUpdate_self (s : GameState P AuthState) (party : Bool)
    (r : SendResult P.toParameters AuthState) {t : ℕ} {key : P.EpochKey}
    (hk : r.outputKey = some (t, key)) :
    (sendUpdate s party r).keysAt party t = some key := by
  cases party <;>
    simp only [GameState.keysAt, Bool.false_eq_true, ↓reduceIte, sendUpdate, SCKAScheme.sendBUpdate,
        hk, Function.update_self, SCKAScheme.sendAUpdate]

/-- The version of `keysAt_sendUpdate_self` for a receive. -/
private theorem keysAt_recvUpdate_self (s : GameState P AuthState) (party : Bool) (tsnd : ℕ)
    (r : RecvResult P.toParameters AuthState) (trcv : ℕ) {t : ℕ} {key : P.EpochKey}
    (hk : r.outputKey = some (t, key)) :
    (recvUpdate s party tsnd r trcv).keysAt party t = some key := by
  cases party <;>
    simp only [GameState.keysAt, Bool.false_eq_true, ↓reduceIte, recvUpdate, SCKAScheme.recvBUpdate,
        hk, Function.update_self, SCKAScheme.recvAUpdate]

/-- The send update commutes with hiding if the output key and the peer's recorded key at
`e` agree whenever both are present. -/
private theorem sendUpdate_hideState (s : GameState P AuthState) (party : Bool)
    (r : SendResult P.toParameters AuthState) (k₀ : P.EpochKey)
    (hkeys : ∀ k, s.keysAt (!party) e = some k → k = k₀)
    (hr : ∀ key, r.outputKey = some (e, key) → key = k₀) :
    sendUpdate (hideState e d τ s) party (hideSendRes e d τ r) =
      hideState e d τ (sendUpdate s party r) := by
  rcases hk : r.outputKey with _ | ⟨tI, key⟩
  · cases party <;>
      simp only [sendUpdate, Bool.false_eq_true, ↓reduceIte, SCKAScheme.sendBUpdate, hideSendRes,
          hk, Option.map_none, hideState, SCKAScheme.knownPrefix_hideKeys, SCKAScheme.sendAUpdate]
  · have hkey : tI = e → key = k₀ := fun h => hr key (h ▸ hk)
    have hb := hideKeys_beq_hideKey e τ (s.keysAt (!party)) tI key k₀ hkeys hkey
    cases party
    · simp only [GameState.keysAt, Bool.not_false, ↓reduceIte] at hb
      simp only [sendUpdate, Bool.false_eq_true, ↓reduceIte, SCKAScheme.sendBUpdate, hideSendRes,
          hk, Option.map_some, hideKey, hideState, SCKAScheme.hideKeys_isNone, hb,
          knownPrefix_update_hideKeys e τ s.keyB tI key, hideKeys_update]
    · simp only [GameState.keysAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      simp only [sendUpdate, ↓reduceIte, SCKAScheme.sendAUpdate, hideSendRes, hk, Option.map_some,
          hideKey, hideState, SCKAScheme.hideKeys_isNone, hb,
          knownPrefix_update_hideKeys e τ s.keyA tI key, hideKeys_update]

/-- The version of `sendUpdate_hideState` for the receive update. -/
private theorem recvUpdate_hideState (s : GameState P AuthState) (party : Bool) (tsnd : ℕ)
    (r : RecvResult P.toParameters AuthState) (trcv : ℕ) (k₀ : P.EpochKey)
    (hkeys : ∀ k, s.keysAt (!party) e = some k → k = k₀)
    (hr : ∀ key, r.outputKey = some (e, key) → key = k₀) :
    recvUpdate (hideState e d τ s) party tsnd (hideRecvRes e d τ r) trcv =
      hideState e d τ (recvUpdate s party tsnd r trcv) := by
  rcases hk : r.outputKey with _ | ⟨tI, key⟩
  · cases party <;>
      simp only [recvUpdate, Bool.false_eq_true, ↓reduceIte, SCKAScheme.recvBUpdate, hideRecvRes,
          hk, Option.map_none, hideState, SCKAScheme.knownPrefix_hideKeys, SCKAScheme.recvAUpdate]
  · have hkey : tI = e → key = k₀ := fun h => hr key (h ▸ hk)
    have hb := hideKeys_beq_hideKey e τ (s.keysAt (!party)) tI key k₀ hkeys hkey
    cases party
    · simp only [GameState.keysAt, Bool.not_false, ↓reduceIte] at hb
      simp only [recvUpdate, Bool.false_eq_true, ↓reduceIte, SCKAScheme.recvBUpdate, hideRecvRes,
          hk, Option.map_some, hideKey, hideState, SCKAScheme.hideKeys_isNone, hb,
          knownPrefix_update_hideKeys e τ s.keyB tI key, hideKeys_update]
    · simp only [GameState.keysAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      simp only [recvUpdate, ↓reduceIte, SCKAScheme.recvAUpdate, hideRecvRes, hk, Option.map_some,
          hideKey, hideState, SCKAScheme.hideKeys_isNone, hb,
          knownPrefix_update_hideKeys e τ s.keyA tI key, hideKeys_update]

end Updates

/-! ### The exposure policy under hiding -/

/-- Hiding does not change the epochs exposed by a corruption. -/
private theorem vuln_corrupt_hideSt (st : PartyState P AuthState) :
    (vuln P AuthState).corrupt (hideSt e d st) = (vuln P AuthState).corrupt st := by
  simp only [vuln, hideSt_holdsSecret, hideSt_epoch, hideSt_authUpdated]

/-- Hiding does not change the epochs exposed by a leaking send. -/
private theorem vuln_rleak_hideSt (st : PartyState P AuthState)
    (rand : Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :
    (vuln P AuthState).rleak (hideSt e d st) rand = (vuln P AuthState).rleak st rand := by
  simp only [vuln, hideSt_samplesRand, hideSt_epoch]

/-- For `e' ∈ P.secretSpan e`, hiding at `e` fixes every state whose corruption does not expose
`e'`. -/
private theorem hideSt_eq_self_of_not_mem_corrupt (he' : e' ∈ P.secretSpan e)
    {st : PartyState P AuthState} (h : e' ∉ (vuln P AuthState).corrupt st) :
    hideSt e d st = st := by
  by_cases hsec : st.holdsSecret
  · refine hideSt_eq_of_ne e d fun hne => h ?_
    rw [vuln_corrupt_of_holdsSecret hsec, hne]
    exact he'
  · exact hideSt_eq_self_of_not_holdsSecret e d (Bool.eq_false_iff.mpr hsec)

/-- A state from which a send draws fresh coins is `keysUnsampled` or `headerReceived`. -/
private theorem samplesRand_cases {st : PartyState P AuthState}
    (h : st.samplesRand = true) :
    (∃ t a, st = .keysUnsampled t a) ∨
      (∃ t a hdr dec, st = .headerReceived t a hdr dec) := by
  cases st <;> simp only [State.samplesRand, State.keysUnsampled.injEq, exists_and_left,
      ↓existsAndEq, and_true, exists_eq', reduceCtorEq, exists_false, or_false,
      Bool.false_eq_true, State.headerReceived.injEq, or_true] at h ⊢

/-! ### The queries -/

section Queries

variable (kemMat : KEMMaterial P)

/-- Hiding with dummy secrets `d` and their derived epoch key `P.kdfOK d.k e`. -/
local notation "hide" => hideState e d (P.kdfOK d.k e)

/-- The pinned invariant of the KEM material `kemMat` at `e`. -/
local notation "PinInv" =>
  PinnedInv auth (some (Prod.fst kemMat.kg)) (some (Prod.fst kemMat.enc)) e

/-- The operations pinned to the KEM material `kemMat` at `e`. -/
local notation "pinMat" => pinOps (some kemMat.kg) (some kemMat.enc) e

/-- Simulated instance with dummy KEM secrets and the honest authenticator update at `e`. -/
local notation "simOf" =>
  simSchemeOf auth sampleInitKey e d kemMat.pk kemMat.ct1 kemMat.ct2
    (fun a => auth.update a e (kemMat.epochKey e))

/-- The honest instance of `kemMat`. -/
local notation "honOf" => honestSchemeOf auth sampleInitKey e kemMat

/-- Corruption commutes with hiding when its answer is masked on exposure of `e'`. -/
private theorem oracleCorrupt_sim_hide (party : Bool) (he' : e' ∈ P.secretSpan e)
    (s : GameState P AuthState) :
    (fun y : Option (PartyState P AuthState) × GameState P AuthState =>
        (if SCKAScheme.isExposed e' y.2 then none else some y.1, y.2)) <$>
      (SCKAScheme.oracleCorrupt (vuln P AuthState).corrupt P.EpochKey (Message P.Sym) party
        ()).run (hideState e d τ s) =
    (fun y : Option (PartyState P AuthState) × GameState P AuthState =>
        (if SCKAScheme.isExposed e' y.2 then none else some y.1, hideState e d τ y.2)) <$>
      (SCKAScheme.oracleCorrupt (vuln P AuthState).corrupt P.EpochKey (Message P.Sym) party
        ()).run s := by
  rw [oracleCorrupt_vuln_run, oracleCorrupt_vuln_run, hideState_stateAt, hideState_challenged,
    vuln_corrupt_hideSt]
  split_ifs with hg
  · by_cases he : e' ∈ s.exposed <;> simp only [decide_eq_true_eq, map_pure, hideState_exposed, he,
      ↓reduceIte]
  · simp only [map_pure, hideState_exposed, SCKAScheme.isExposed]
    by_cases he : e' ∈ s.exposed ∪ (vuln P AuthState).corrupt (s.stateAt party)
    · simp only [he, decide_true, ↓reduceIte, hideState]
    · have hst := hideSt_eq_self_of_not_mem_corrupt e d he'
        (fun h => he (Finset.mem_union_right _ h))
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, hst, hideState]

section Challenge

variable [SampleableType P.EpochKey]

/-- Pinning the challenge key at `e` makes the challenge oracle commute with hiding. -/
private theorem pinnedChallenge_run_hideState (kStar : P.EpochKey) (t : ℕ)
    (s : GameState P AuthState) :
    (SCKAScheme.pinnedChallenge e kStar t).run (hideState e d τ s) =
      Prod.map id (hideState e d τ) <$> (SCKAScheme.pinnedChallenge e kStar t).run s := by
  by_cases hg : t ∈ s.exposed ∨ t ∈ s.challenged
  · simp only [SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith, bind_pure_comp, id_eq,
      pure_bind, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, hideState_exposed,
      hideState_challenged, hg, ↓reduceIte, StateT.run_pure, map_pure, Prod.map_apply]
  · by_cases ht : t = e
    · subst ht
      cases hA : s.keyA t <;> cases hB : s.keyB t <;>
        simp only [SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith, bind_pure_comp,
            id_eq, pure_bind, QueryImpl.mk_apply, lt_self_iff_false, and_false, ↓reduceIte,
            hideState, StateT.run_bind, StateT.run_get, hg, hideKeys_self, hA, Option.map_none, hB,
            StateT.run_pure, map_pure, Prod.map_apply, Option.map_some, StateT.run_map,
            StateT.run_set]
    · cases hA : s.keyA t <;> cases hB : s.keyB t <;> by_cases hr : 0 < t ∧ t < e <;>
        simp only [SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith, bind_pure_comp,
            id_eq, pure_bind, QueryImpl.mk_apply, hr, and_self, ↓reduceIte, hideState,
            StateT.run_bind, StateT.run_get, hg, hideKeys_of_ne _ _ _ ht, hA, hB, StateT.run_pure,
            map_pure, Prod.map_apply, ht, StateT.run_monadLift, monadLift_self, StateT.run_map,
            StateT.run_set, Functor.map_map]

/-- The challenge oracle commutes with hiding if eligible challenges at `e` get uniform keys. -/
private theorem challOf_run_hideState (mode : ℕ → Bool) (hmode : mode e = true) (t : ℕ)
    (s : GameState P AuthState) :
    (SCKAScheme.challOf mode t).run (hideState e d τ s) =
      Prod.map id (hideState e d τ) <$> (SCKAScheme.challOf mode t).run s := by
  by_cases hg : t ∈ s.exposed ∨ t ∈ s.challenged
  · simp only [SCKAScheme.challOf, SCKAScheme.oracleChall, bind_pure_comp, pure_bind,
      QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, hideState_exposed, hideState_challenged,
      hg, ↓reduceIte, StateT.run_pure, map_pure, Prod.map_apply, id_eq]
  · by_cases ht : t = e
    · subst ht
      cases hA : s.keyA t <;> cases hB : s.keyB t <;>
        simp only [SCKAScheme.challOf, SCKAScheme.oracleChall, bind_pure_comp, pure_bind,
            QueryImpl.mk_apply, hmode, ↓reduceIte, hideState, StateT.run_bind, StateT.run_get, hg,
            hideKeys_self, hA, Option.map_none, hB, StateT.run_pure, map_pure, Prod.map_apply,
            id_eq, Option.map_some, StateT.run_monadLift, monadLift_self, StateT.run_map,
            StateT.run_set, Functor.map_map]
    · cases hA : s.keyA t <;> cases hB : s.keyB t <;> cases hm : mode t <;>
        simp only [SCKAScheme.challOf, SCKAScheme.oracleChall, bind_pure_comp, pure_bind,
            QueryImpl.mk_apply, hm, Bool.false_eq_true, ↓reduceIte, hideState, StateT.run_bind,
            StateT.run_get, hg, hideKeys_of_ne _ _ _ ht, hA, hB, StateT.run_pure, map_pure,
            Prod.map_apply, id_eq, StateT.run_map, StateT.run_set, StateT.run_monadLift,
            monadLift_self, Functor.map_map]

end Challenge

/-- Under `PinInv`, both parties satisfy `OpsPossibleAt` for possible pinned KEM samples. -/
private theorem material_pinOps_possibleAt (hm : kemMat ∈ support sampleMaterial)
    {s : GameState P AuthState} (hs : PinInv s) (party : Bool) :
    OpsPossibleAt pinMat (s.stateAt party) :=
  pinOps_possibleAt auth (kg? := some kemMat.kg) (enc? := some kemMat.enc)
    (fun kg h => by cases h; exact (sampleMaterial_ordinary_support kemMat hm).1)
    (fun kg enc h1 h2 => by
      cases h1; cases h2; exact (sampleMaterial_ordinary_support kemMat hm).2)
    (fun _ _ => ⟨kemMat.kg, rfl⟩) hs party

/-- Under `PinInv`, any key output by an honest send at `e` is `kemMat.epochKey e`. -/
private theorem honest_send_key_eq (hm : kemMat ∈ support sampleMaterial)
    {s : GameState P AuthState} (hs : PinInv s) (party : Bool)
    {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth pinMat (s.stateAt party)))
    {key : P.EpochKey} (hkey : r.outputKey = some (e, key)) : key = kemMat.epochKey e := by
  classical
  exact PinnedInv.keys_eq auth
    (pinnedInv_sendUpdate auth (kg? := some kemMat.kg) (enc? := some kemMat.enc) party
      (material_pinOps_possibleAt auth e kemMat hm hs party) hs hr) party
    (keysAt_sendUpdate_self s party r hkey)

/-! ### The leaking sends -/

/-- Result of sending the first authenticated header chunk for the key pair `(pk, sk)`. -/
def hdrResult (t : ℕ) (a : AuthState) (pk : P.PK) (sk : P.SK) :
    SendResult P.toParameters AuthState :=
  let hdr := P.inc.toHeader pk
  let vec := P.inc.toVector pk
  let tag := auth.macHeader a t hdr
  let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
  ⟨⟨t, .hdr, some chunk⟩, t - 1, none, .keysSampled t a sk vec enc⟩

/-- Result of sending the first ciphertext chunk and outputting the derived epoch key. -/
def ct1Result (t : ℕ) (a : AuthState) (hdr : P.inc.PKheader) (dec : P.decEk.D)
    (es : P.inc.St) (c1 : P.inc.C₁) (k : P.K) :
    SendResult P.toParameters AuthState :=
  let ik := P.kdfOK k t
  let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
  ⟨⟨t, .ct1, some chunk⟩, t - 1, some (t, ik),
    .ct1Sampled t (auth.update a t ik) hdr es c1 enc dec⟩

/-- A leaking send from `keysUnsampled` at `e` uses the pinned key pair and reveals its coins. -/
theorem sendRleakWith_pinOps_keysUnsampled (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand))
    {t : ℕ} (a : AuthState) (he : t = e) :
    sendRleakWith auth (pinOps (some kg) enc? e) (.keysUnsampled t a) =
      pure (hdrResult auth t a kg.1.1 kg.1.2, .keygen kg.2) := by
  subst he
  simp only [sendRleakWith, pinOps_keygenRleak_self, Option.elim, pure_bind]
  rfl

/-- From `keysUnsampled` at `e`, the simulated leaking send returns the hidden honest result
and fresh key generation coins. -/
private theorem sendRleakWith_simOps_keysUnsampled {t : ℕ} (a : AuthState) (he : t = e) :
    sendRleakWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e) (.keysUnsampled t a) =
      (fun res => (hideSendRes e d τ (hdrResult auth t a kemMat.pk kemMat.sk), .keygen res.2)) <$>
        P.irl.keygenRleak := by
  subst he
  simp only [sendRleakWith, simOps, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def]
  refine bind_congr fun res => ?_
  simp only [RatchetedAuthenticator.authAt_macHeader, hideSendRes, hdrResult, Option.map_none,
      hideSt, ↓reduceIte]

/-- A leaking send from `headerReceived` at `e` uses the pinned first-stage encapsulation
and reveals its coins. -/
theorem sendRleakWith_pinOps_headerReceived (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)
    {t : ℕ} (a : AuthState) (hdr : P.inc.PKheader) (dec : P.decEk.D) (he : t = e) :
    sendRleakWith auth (pinOps kg? (some enc) e) (.headerReceived t a hdr dec) =
      pure (ct1Result auth t a hdr dec enc.1.1 enc.1.2.1 enc.1.2.2, .encaps1 enc.2) := by
  subst he
  simp only [sendRleakWith, pinOps_encaps1Rleak_self, Option.elim, pure_bind]
  rfl

/-- From `headerReceived` at `e`, the simulated leaking send returns the hidden honest result
and fresh first-stage encapsulation coins. -/
private theorem sendRleakWith_simOps_headerReceived {t : ℕ} (a : AuthState) (hdr : P.inc.PKheader)
    (dec : P.decEk.D) (he : t = e) :
    sendRleakWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e) (.headerReceived t a hdr dec) =
      (fun res => (hideSendRes e d (P.kdfOK d.k e)
        (ct1Result auth t a hdr dec kemMat.es kemMat.ct1 kemMat.key),
        .encaps1 res.2)) <$> P.irl.encaps1Rleak hdr := by
  subst he
  simp only [sendRleakWith, simOps, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def]
  refine bind_congr fun res => ?_
  simp only [KEMMaterial.epochKey, RatchetedAuthenticator.authAt_update_self, hideSendRes,
      ct1Result, Option.map_some, hideKey, ↓reduceIte, hideSt]

include hSound in
/-- Under `PinInv`, any key output at `e` by an honest receive of a message recorded by the
peer is `kemMat.epochKey e`. -/
private theorem honest_recv_key_eq {s : GameState P AuthState} (hs : PinInv s) (party : Bool)
    {n : ℕ} {msg : Message P.Sym} {tsnd : ℕ}
    (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    {r : RecvResult P.toParameters AuthState}
    (hr : recvWith auth (idealOps pinMat s) (s.stateAt party) msg = .ok r)
    {key : P.EpochKey} (hkey : r.outputKey = some (e, key)) : key = kemMat.epochKey e := by
  classical
  exact PinnedInv.keys_eq auth
    (pinnedInv_recvUpdate auth (kg? := some kemMat.kg)
      (enc? := some kemMat.enc) hSound hs party hentry hr) party
    (keysAt_recvUpdate_self s party tsnd r (msg.epoch - 1) hkey)

variable [DecidableEq P.EpochKey]

/-- Under `PinInv`, ordinary send queries commute with hiding in distribution. -/
private theorem oracleSend_sim_hide (party : Bool) (hm : kemMat ∈ support sampleMaterial)
    (s : GameState P AuthState) (hs : PinInv s) :
    (SCKAScheme.oracleSend (simOf (hide s)) party ()).run (hide s) =ᵈ
      Prod.map id hide <$> (SCKAScheme.oracleSend (honOf s) party ()).run s := by
  rw [oracleSend_schemeWith_run, oracleSend_schemeWith_run, hideState_stateAt]
  simp only [sendWith_idealOps, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine ((sendWith_sim_hide auth e d kemMat (s.stateAt party)).bind_left _).trans ?_
  rw [bind_map_left]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun r hr =>
    ToVCVio.evalDistEq_of_eq (congrArg pure ?_)
  rw [sendUpdate_hideState e d (P.kdfOK d.k e) s party r (kemMat.epochKey e)
    (fun k hk => PinnedInv.keys_eq auth hs _ hk)
    (fun key hkey => honest_send_key_eq auth e kemMat hm hs party hr hkey)]
  simp only [hideSendRes, Option.map_map, Function.comp_def, hideKey, Prod.map, id_eq]

include hSound in
/-- Under `PinInv`, receive queries commute with hiding. -/
private theorem oracleRecv_sim_hide (party : Bool) (s : GameState P AuthState) (hs : PinInv s)
    (n : ℕ) :
    (SCKAScheme.oracleRecv (simOf (hide s)) party n).run (hide s) =
      Prod.map id hide <$> (SCKAScheme.oracleRecv (honOf s) party n).run s := by
  rw [oracleRecv_schemeWith_run, oracleRecv_schemeWith_run, map_pure, hideState_stateAt,
    hideState_messagesAt]
  rcases hentry : s.messagesAt (!party) n with _ | ⟨ρ, tsnd⟩
  · rfl
  · dsimp only
    rw [recvWith_sim_hide auth hSound e d kemMat hs party hentry]
    rcases hr : recvWith auth (idealOps pinMat s) (s.stateAt party) ρ with err | r
    · simp only [Except.map, hideState, Prod.map_apply, id_eq]
    · have h := recvUpdate_hideState e d (P.kdfOK d.k e) s party tsnd r (ρ.epoch - 1)
        (kemMat.epochKey e) (fun k hk => PinnedInv.keys_eq auth hs _ hk)
        (fun key hkey => honest_recv_key_eq auth hSound e kemMat hs party hentry hr hkey)
      simp only [Except.map, hideRecvRes] at h ⊢
      rw [h]
      simp only [Option.map_map, Function.comp_def, hideKey, Prod.map, id_eq]

/-- Under `PinInv`, leaking sends commute with hiding in distribution when their answers
are masked on exposure of `e'`. -/
private theorem oracleSendRleak_sim_hide (party : Bool) (hm : kemMat ∈ support sampleMaterial)
    (he' : e' ∈ P.secretSpan e) (s : GameState P AuthState) (hs : PinInv s) :
    (fun y : Option (ℕ × Option ℕ × Message P.Sym ×
          Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand) × GameState P AuthState =>
        (if SCKAScheme.isExposed e' y.2 then none else some y.1, y.2)) <$>
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak (simOf (hide s)) party ()).run
        (hide s) =ᵈ
    (fun y : Option (ℕ × Option ℕ × Message P.Sym ×
          Braid.SendRand P.irl.KeygenRand P.irl.Encaps1Rand) × GameState P AuthState =>
        (if SCKAScheme.isExposed e' y.2 then none else some y.1, hide y.2)) <$>
      (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak (honOf s) party ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, hideState_stateAt]
  simp only [sendRleakWith_idealOps, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, SCKAScheme.isExposed]
  have hkeys : ∀ k, s.keysAt (!party) e = some k → k = kemMat.epochKey e :=
    fun k hk => PinnedInv.keys_eq auth hs _ hk
  by_cases hsamp : (s.stateAt party).samplesRand = true ∧ (s.stateAt party).epoch = e
  · rcases samplesRand_cases hsamp.1 with ⟨t, a, hst⟩ | ⟨t, a, hdr, dec, hst⟩
    · have he : t = e := by simpa only [State.epoch, hst] using hsamp.2
      subst he
      have h := sendUpdate_hideState t d (P.kdfOK d.k t) s party
        (hdrResult auth t a kemMat.pk kemMat.sk) (kemMat.epochKey t) hkeys
        (fun key hkey => by simp only [hdrResult, reduceCtorEq] at hkey)
      rw [hst, hideSt_eq_self_of_not_holdsSecret t d rfl,
        sendRleakWith_simOps_keysUnsampled auth t d (P.kdfOK d.k t) kemMat a rfl,
        sendRleakWith_pinOps_keysUnsampled auth t kemMat.kg (some kemMat.enc) a rfl]
      simp only [KEMMaterial.pk, KEMMaterial.sk] at h ⊢
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine OracleComp.EvalDistEq.bind_const_of_support P.irl.keygenRleak fun res _ => ?_
      refine congrArg pure ?_
      simp only [vuln, State.epoch, State.samplesRand, ↓reduceIte, hideState_challenged]
      by_cases hc : (P.secretSpan t ∩ s.challenged : Finset ℕ) = ∅
      · have hx : e' ∈ s.exposed ∪ P.secretSpan t := Finset.mem_union_right _ he'
        simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, hx, decide_true, hideState_exposed]
        rw [h]
        simp only [hideState]
      · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hideState_exposed, decide_eq_true_eq]
    · have he : t = e := by simpa only [State.epoch, hst] using hsamp.2
      subst he
      have h := sendUpdate_hideState t d (P.kdfOK d.k t) s party
        (ct1Result auth t a hdr dec kemMat.es kemMat.ct1 kemMat.key) (kemMat.epochKey t) hkeys
        (fun key hkey => by
          simp only [ct1Result, Option.some.injEq, Prod.mk.injEq, true_and] at hkey
          exact hkey.symm)
      rw [hst, hideSt_eq_self_of_not_holdsSecret t d rfl,
        sendRleakWith_simOps_headerReceived auth t d kemMat a hdr dec rfl,
        sendRleakWith_pinOps_headerReceived auth t (some kemMat.kg) kemMat.enc a hdr dec rfl]
      simp only [KEMMaterial.es, KEMMaterial.ct1, KEMMaterial.key] at h ⊢
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine OracleComp.EvalDistEq.bind_const_of_support (P.irl.encaps1Rleak hdr) fun res _ => ?_
      refine congrArg pure ?_
      simp only [vuln, State.epoch, State.samplesRand, ↓reduceIte, hideState_challenged]
      by_cases hc : (P.secretSpan t ∩ s.challenged : Finset ℕ) = ∅
      · have hx : e' ∈ s.exposed ∪ P.secretSpan t := Finset.mem_union_right _ he'
        simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, hx, decide_true, hideState_exposed]
        rw [h]
        simp only [hideState]
      · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hideState_exposed, decide_eq_true_eq]
  · rw [sendRleakWith_sim_hide_of_not_samples auth e d kemMat (s.stateAt party) hsamp]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun res hres =>
      ToVCVio.evalDistEq_of_eq (congrArg pure ?_)
    obtain ⟨r, rand⟩ := res
    have hr : r ∈ support (sendWith auth pinMat (s.stateAt party)) := by
      simp only [sendWith, support_map, Set.mem_image]
      exact ⟨(r, rand), hres, rfl⟩
    have h := sendUpdate_hideState e d (P.kdfOK d.k e) s party r (kemMat.epochKey e) hkeys
      (fun key hkey => honest_send_key_eq auth e kemMat hm hs party hr hkey)
    simp only [Prod.map, id, vuln_rleak_hideSt, hideSendRes, hideState_challenged] at h ⊢
    by_cases hg : (vuln P AuthState).rleak (s.stateAt party) rand ∩ s.challenged ≠ ∅
    · rw [ite_eq_left hg, ite_eq_left hg]
      by_cases he : e' ∈ s.exposed <;> simp only [hideState_exposed, he, decide_true, ↓reduceIte,
          decide_false, Bool.false_eq_true]
    · rw [ite_eq_right hg, ite_eq_right hg]
      simp only [hideState_exposed]
      rw [h]
      simp only [Finset.mem_union, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq,
          Option.map_map, Function.comp_def, hideKey, hideState]

/-! ### The simulation theorem -/

include hSound in
/-- For sound stream decoders and possible KEM samples, queries in the honest game preserve
`PinnedInv` if the challenge oracle records challenges. -/
theorem honestImpl_preservesInv (hm : kemMat ∈ support sampleMaterial)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hchall : SCKAScheme.RecordsChallenges chall) :
    QueryImpl.PreservesInv (securityImpl honOf chall) PinInv :=
  SCKAScheme.securityImplAt_preservesInv _ _ _ _ _
    (fun _ exposed challenged h => h.with_bookkeeping auth exposed challenged)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st)
    (fun _ st => schemeWith_sendArleak_forget auth _ sampleInitKey st) hchall
    (fun s hs t res hres => pinnedCorrectness_preserves_at auth (kg? := some kemMat.kg)
      (enc? := some kemMat.enc) sampleInitKey hSound
      (fun kg h => by cases h; exact (sampleMaterial_ordinary_support kemMat hm).1)
      (fun kg enc h1 h2 => by
        cases h1; cases h2; exact (sampleMaterial_ordinary_support kemMat hm).2)
      (fun _ _ => ⟨kemMat.kg, rfl⟩) s hs t res hres)

variable [SampleableType P.EpochKey]

omit [SampleableType P.EpochKey] in
include hSound in
/-- Under `PinInv`, queries in the stopped games commute with hiding in distribution
if the challenge oracle commutes with hiding. -/
private theorem oracle_sim_hide (hm : kemMat ∈ support sampleMaterial)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hchall : ∀ t s, (chall t).run (hide s) = Prod.map id hide <$> (chall t).run s)
    (he' : e' ∈ P.secretSpan e)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState) (hs : PinInv s) :
    ((stopOnState (securityImpl simOf chall) (SCKAScheme.isExposed e') t).run).run (hide s) =ᵈ
      Prod.map id hide <$>
        ((stopOnState (securityImpl honOf chall) (SCKAScheme.isExposed e') t).run).run s := by
  have hstop : ∀ u : GameState P AuthState,
      SCKAScheme.isExposed e' (hide u) = SCKAScheme.isExposed e' u := fun _ => rfl
  rcases t with (((((t | u) | u) | t) | u) | u)
  · apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    rcases t with ((((n | u) | u) | n) | n)
    · simp only [SCKAScheme.sckaCorrectnessImpl]
      exact ToVCVio.evalDistEq_of_eq (SCKAScheme.oracleUnif_run_map _ n s)
    · cases u
      simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact oracleSend_sim_hide auth sampleInitKey e d kemMat true hm s hs
    · cases u
      simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact oracleSend_sim_hide auth sampleInitKey e d kemMat false hm s hs
    · simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq
        (oracleRecv_sim_hide auth sampleInitKey hSound e d kemMat true s hs n)
    · simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq
        (oracleRecv_sim_hide auth sampleInitKey hSound e d kemMat false s hs n)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    exact oracleSendRleak_sim_hide auth sampleInitKey e d kemMat true hm he' s hs
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    exact oracleSendRleak_sim_hide auth sampleInitKey e d kemMat false hm he' s hs
  · apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    exact ToVCVio.evalDistEq_of_eq (hchall t s)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_sim_hide e d _ true he' s)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inr]
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_sim_hide e d _ false he' s)

omit [SampleableType P.EpochKey] in
include hSound in
/-- For sound stream decoders and possible KEM samples at `e`, the honest and simulated games
stopped at `e' ∈ P.secretSpan e` accept with equal probability if their common challenge oracle
records challenges and commutes with hiding. -/
theorem prEvent_stoppedRun_sim_eq_honest (hm : kemMat ∈ support sampleMaterial)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hrec : SCKAScheme.RecordsChallenges chall)
    (hchall : ∀ t s, (chall t).run (hide s) = Prod.map id hide <$> (chall t).run s)
    (he' : e' ∈ P.secretSpan e) (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← stoppedGame auth (securityImpl simOf chall) e' adv ik}[x = true] =
      Pr{let x ← stoppedGame auth (securityImpl honOf chall) e' adv ik}[x = true] := by
  have h0 := hideState_initState auth e d (P.kdfOK d.k e) ik
  unfold stoppedGame
  conv_lhs => rw [← h0]
  unfold stoppedRun
  refine prEvent_optionRun_eq_of_state_map _ _ hide PinInv ?_ ?_ adv _
    (pinnedInv_initState auth _ _ e ik)
  · intro t s hs res hres hsome
    obtain ⟨y, hy, -, hzy⟩ := exists_of_mem_support_stopOnState _ _ t s res hres hsome
    rw [hzy]
    exact honestImpl_preservesInv auth sampleInitKey hSound e kemMat hm _ hrec t s hs y hy
  · intro t s hs
    exact oracle_sim_hide auth sampleInitKey hSound e d kemMat hm chall hchall he' t s hs

include hSound in
/-- The honest and simulated games accept with equal probability when both answer eligible
challenges at epoch `e` with the fixed key `kStar` and stop at the first exposure of `e`. -/
theorem prEvent_stoppedRun_sim_eq_honest_pinned (hm : kemMat ∈ support sampleMaterial)
    (kStar : P.EpochKey) (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← stoppedGame auth (securityImpl simOf (SCKAScheme.pinnedChallenge e kStar))
        e adv ik}[x = true] =
      Pr{let x ← stoppedGame auth (securityImpl honOf (SCKAScheme.pinnedChallenge e kStar))
          e adv ik}[x = true] :=
  prEvent_stoppedRun_sim_eq_honest auth sampleInitKey hSound e d kemMat hm _
    (SCKAScheme.pinnedChallenge_recordsChallenges e kStar)
    (pinnedChallenge_run_hideState e d _ kStar) (mem_secretSpan_self e) adv ik

include hSound in
/-- Under the keyed policy, the honest and simulated games accept with equal probability when
both answer eligible challenges at epoch `e` with a uniform key and stop at the first exposure of
`e + 1`. -/
theorem prEvent_stoppedRun_sim_eq_honest_challOf (hm : kemMat ∈ support sampleMaterial)
    (hk : P.keyed = true) (mode : ℕ → Bool) (hmode : mode e = true)
    (adv : SecurityAdversary P AuthState) (ik : InitKey) :
    Pr{let x ← stoppedGame auth (securityImpl simOf (SCKAScheme.challOf mode))
        (e + 1) adv ik}[x = true] =
      Pr{let x ← stoppedGame auth (securityImpl honOf (SCKAScheme.challOf mode))
          (e + 1) adv ik}[x = true] :=
  prEvent_stoppedRun_sim_eq_honest auth sampleInitKey hSound e d kemMat hm _
    (SCKAScheme.challOf_recordsChallenges mode)
    (challOf_run_hideState e d _ mode hmode) (succ_mem_secretSpan hk e) adv ik

end Queries

end Braid.Security
