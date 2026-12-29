/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Ideal
public import SecureMessaging.SCKA.Security.HideKeys

/-!
# The honest and the simulated instance of an epoch

This module defines, for an epoch `e`, two instances of SPQR over ideal operations
(`Security.Basic`):
- the *honest instance*, whose samples at `e` are fixed in advance by a KEM material `kemMat`,
  and
- the *simulated instance*, which is given only the public key and the ciphertext of `kemMat`,
  and stores *dummy secrets* `d : Dummies P`, independent of `kemMat`, in place of the
  decapsulation key, the encapsulation state, and the KEM key of `e`. Its authenticator is
  updated as in the honest instance.

The *hiding map* `hideState e d τ` maps a game state of the honest instance to a game state of
the simulated instance: it replaces the decapsulation key and the encapsulation state of `e` by
those of `d`, and every key recorded at `e` by the epoch key `τ := P.kdfOK d.k e` derived from
the dummy KEM key `d.k`.

**Main results.** The hiding map commutes with the sends and the receives of the two instances.
Writing `hide` for the hiding map on states and on results, and `=ᵈ` for equality of
distributions:

```text
send_sim (hide st)      =ᵈ  hide <$> send_hon st         -- sendWith_sim_hide
recv_sim (hide st) msg  =   hide <$> recv_hon st msg     -- recvWith_sim_hide
```

The first identity also holds for a leaking send, with equal coins, unless the send draws fresh
coins at `e` (`sendRleakWith_sim_hide_of_not_samples`). The second holds for a message `msg`
recorded by the peer, if the stream decoders are sound and the game state satisfies the
invariant `PinnedInv` of the honest instance.

`Reduction.Simulation` extends these results to the queries of the two instances.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open SCKAScheme (hideKeys hideKey hideKeys_of_ne hideKeys_self hideKeys_none)

namespace SPQR

open Chunked

/-- The KEM material of one epoch: the outputs and the coins of a key generation and of a
first-stage encapsulation. -/
structure KEMMaterial (P : SPQR.Parameters ProbComp) where
  /-- The key pair and the coins of key generation. -/
  kg : (P.PK × P.SK) × P.det.KeygenRand
  /-- The encapsulation state, the first ciphertext component, the KEM key, and the coins of
  first-stage encapsulation. -/
  enc : (P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand

namespace KEMMaterial

variable {P : SPQR.Parameters ProbComp} (kemMat : KEMMaterial P)

/-- The public key. -/
def pk : P.PK := kemMat.kg.1.1

/-- The secret key. -/
def sk : P.SK := kemMat.kg.1.2

/-- The encapsulation state. -/
def es : P.det.St := kemMat.enc.1.1

/-- The first ciphertext component. -/
def ct1 : P.det.C₁ := kemMat.enc.1.2.1

/-- The KEM key. -/
def key : P.K := kemMat.enc.1.2.2

/-- The second ciphertext component: the second-stage encapsulation from `es` on the header and
the vector of `pk`. -/
def ct2 : P.det.C₂ :=
  P.det.encaps2Det kemMat.es (P.det.toHeader kemMat.pk) (P.det.toVector kemMat.pk)

/-- The epoch key that `P.kdfOK` derives from the KEM key at the epoch `e`. -/
def epochKey (e : ℕ) : P.EpochKey := P.kdfOK kemMat.key e

end KEMMaterial

/-- The dummy secrets of the simulated epoch. -/
structure Dummies (P : SPQR.Parameters ProbComp) where
  /-- The dummy decapsulation key. -/
  sk : P.SK
  /-- The dummy encapsulation state. -/
  es : P.det.St
  /-- The dummy KEM key. -/
  k : P.K

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)

/-! ### Sampling KEM material and dummies -/

/-- The sampler of the KEM material: key generation, then first-stage encapsulation. -/
def sampleMaterial : ProbComp (KEMMaterial P) := do
  let kg ← P.det.toRandLeak.keygenRleak
  let enc ← P.det.toRandLeak.encaps1Rleak (P.det.toHeader kg.1.1)
  pure ⟨kg, enc⟩

/-- The two components of a possible KEM material are possible outputs of key generation with
coins, and of first-stage encapsulation with coins on the header of its public key. -/
theorem sampleMaterial_support (kemMat : KEMMaterial P)
    (hm : kemMat ∈ support sampleMaterial) :
    kemMat.kg ∈ support P.det.toRandLeak.keygenRleak ∧
      kemMat.enc ∈ support (P.det.toRandLeak.encaps1Rleak (P.det.toHeader kemMat.pk)) := by
  simp only [sampleMaterial, mem_support_bind_iff, mem_support_pure_iff] at hm
  obtain ⟨kg, hkg, enc, henc, rfl⟩ := hm
  exact ⟨hkg, henc⟩

/-- The version of `sampleMaterial_support` for the operations without coins. -/
theorem sampleMaterial_ordinary_support (kemMat : KEMMaterial P)
    (hm : kemMat ∈ support sampleMaterial) :
    kemMat.kg.1 ∈ support P.det.toKEM.keygen ∧
      kemMat.enc.1 ∈ support (P.det.toIncremental.encaps1 (P.det.toHeader kemMat.pk)) := by
  obtain ⟨hkg, henc⟩ := sampleMaterial_support kemMat hm
  exact ⟨(opsPossible_real (P := P)).1 0 _ hkg,
    (opsPossible_real (P := P)).2.1 0 (P.det.toHeader kemMat.pk) _ henc⟩

/-- A computation `f` on the values `pk`, `ct1`, `ct2`, and `key` of a sampled KEM material is `f`
on a public key from `keygen` and on the ciphertext and the key of an encapsulation under it. -/
theorem sampleMaterial_bind_challenge {α : Type}
    (f : P.PK → P.det.C₁ → P.det.C₂ → P.K → ProbComp α) :
    (do
      let kemMat ← sampleMaterial
      f kemMat.pk kemMat.ct1 kemMat.ct2 kemMat.key) =
    (do
      let (pk, _) ← P.det.toKEM.keygen
      let (c, k) ← P.det.toKEM.encaps pk
      f pk (P.det.splitC c).1 (P.det.splitC c).2 k) := by
  rw [← P.det.toRandLeak.keygen_fst]
  simp only [sampleMaterial, bind_assoc, pure_bind]
  refine bind_congr fun kg => ?_
  obtain ⟨⟨pk, sk⟩, r⟩ := kg
  simp only [KEMMaterial.pk]
  rw [P.det.toIncremental.encaps_eq_stagedEncaps, KEMScheme.IncrementalStructure.stagedEncaps,
    ← P.det.toRandLeak.encaps1_fst]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun enc => ?_
  obtain ⟨⟨es, c1, k⟩, r'⟩ := enc
  simp only [pure_bind, KEMMaterial.ct1, KEMMaterial.ct2, KEMMaterial.key,
    KEMMaterial.es, KEMMaterial.pk, KEMScheme.IncrementalKEMDet.toIncremental,
    KEMScheme.IncrementalKEMDet.toHeader,
    KEMScheme.IncrementalKEMDet.toVector, KEMScheme.IncrementalStructure.toHeader,
    KEMScheme.IncrementalStructure.toVector]
  erw [P.det.splitC.apply_symm_apply]
  rfl

/-- The sampler of the dummy secrets, from a fresh key pair and a first-stage encapsulation. -/
def sampleDummies : ProbComp (Dummies P) := do
  let (pk, sk) ← P.det.toKEM.keygen
  let (es, _, k) ← P.det.toIncremental.encaps1 (P.det.toHeader pk)
  pure ⟨sk, es, k⟩

/-! ### Pinned operations and the pinned invariant -/

/-- The pinned operations: those of SPQR, except that at the epoch `e` key generation returns `kg?`
and first-stage encapsulation returns `enc?`, when these are given. -/
def pinOps (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
    (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (e : ℕ) : Ops P :=
  { Ops.real P with
    keygenRleak t := if t = e then kg?.elim P.det.toRandLeak.keygenRleak pure else
      P.det.toRandLeak.keygenRleak
    encaps1Rleak t hdr :=
      if t = e then enc?.elim (P.det.toRandLeak.encaps1Rleak hdr) pure else
        P.det.toRandLeak.encaps1Rleak hdr }

section PinOps

variable (kg? : Option ((P.PK × P.SK) × P.det.KeygenRand))
  (enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)) (e : ℕ)

/-- Pinning neither sample gives `Ops.real P`. -/
theorem pinOps_none_none : pinOps none none e = Ops.real P := by
  dsimp only [pinOps, Ops.real, Option.elim, Parameters.generateRleak, Parameters.encaps1Rleak,
    KEMScheme.IncrementalKEMDet.toRandLeak, KEMScheme.IncrementalKEMDet.toIncremental]
  simp only [ite_self]
  rfl

/-- At the epoch `e`, the key generation of `pinOps kg? enc? e` returns `kg` if `kg? = some kg`,
and is that of `P` otherwise. -/
@[simp] theorem pinOps_keygenRleak_self :
    (pinOps kg? enc? e).keygenRleak e = kg?.elim P.det.toRandLeak.keygenRleak pure :=
  ite_eq_left rfl

/-- At an epoch `t ≠ e`, the key generation of `pinOps kg? enc? e` is that of `P`. -/
theorem pinOps_keygenRleak_of_ne {t : ℕ} (h : t ≠ e) :
    (pinOps kg? enc? e).keygenRleak t = P.det.toRandLeak.keygenRleak :=
  ite_eq_right h

/-- The version of `pinOps_keygenRleak_self` for first-stage encapsulation and `enc?`. -/
@[simp] theorem pinOps_encaps1Rleak_self (hdr : P.det.PKheader) :
    (pinOps kg? enc? e).encaps1Rleak e hdr = enc?.elim (P.det.toRandLeak.encaps1Rleak hdr) pure :=
  ite_eq_left rfl

/-- The version of `pinOps_keygenRleak_of_ne` for first-stage encapsulation. -/
theorem pinOps_encaps1Rleak_of_ne {t : ℕ} (h : t ≠ e) (hdr : P.det.PKheader) :
    (pinOps kg? enc? e).encaps1Rleak t hdr = P.det.toRandLeak.encaps1Rleak hdr :=
  ite_eq_right h

/-- The pinned instance at the game state `s`: SPQR over the ideal operations of
`pinOps kg? enc? e`. -/
abbrev pinnedSchemeOf (s : GameState P AuthState) :=
  schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey

/-- The honest instance of `kemMat` at the game state `s`: the pinned instance of its samples. -/
abbrev honestSchemeOf (kemMat : KEMMaterial P) (s : GameState P AuthState) :=
  pinnedSchemeOf auth sampleInitKey (some kemMat.kg) (some kemMat.enc) e s

/-- A send from `keysUnsampled` at the epoch `e`, with key generation pinned to `kg`, leads to the
state `keysSampled` that stores the key pair of `kg`. -/
private theorem sendWith_pinOps_keysUnsampled (kg : (P.PK × P.SK) × P.det.KeygenRand)
    (core : EkSender.KeysUnsampled AuthState) (he : core.ep = e) {r : SendResult P AuthState}
    (hr : r ∈ support (sendWith auth (pinOps (some kg) enc? e) (.keysUnsampled core))) :
    r.state = .keysSampled ⟨core.ep, core.authSt, kg.1.1, kg.1.2⟩ (EncoderState.init P.ecpHdr
      (P.det.toHeader kg.1.1,
        auth.macHeader core.authSt core.ep (P.det.toHeader kg.1.1))).nextChunk.2 := by
  subst he
  simp only [sendWith, sendRleakWith, pinOps_keygenRleak_self, Option.elim, pure_bind,
    support_map, Set.mem_image, mem_support_pure_iff] at hr
  obtain ⟨x, rfl, rfl⟩ := hr
  rfl

/-- A send from `headerReceived` at the epoch `e`, with first-stage encapsulation pinned to `enc`,
leads to `ct1Sampled` with the samples of `enc` and outputs the epoch key of its KEM key. -/
private theorem sendWith_pinOps_headerReceived
    (enc : (P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)
    (core : CtSender.HeaderReceived P AuthState) (dec : P.decEk.D)
    (he : core.ep = e) {r : SendResult P AuthState}
    (hr : r ∈ support (sendWith auth (pinOps kg? (some enc) e) (.headerReceived core dec))) :
    r.state = .ct1Sampled ⟨core.ep, auth.update core.authSt core.ep (P.kdfOK enc.1.2.2 core.ep),
        core.hdr, enc.1.1, enc.1.2.1⟩ (EncoderState.init P.ecpCt1 enc.1.2.1).nextChunk.2 dec ∧
      r.outputKey = some (core.ep, P.kdfOK enc.1.2.2 core.ep) := by
  subst he
  simp only [sendWith, sendRleakWith, pinOps_encaps1Rleak_self, Option.elim, pure_bind,
    support_map, Set.mem_image, mem_support_pure_iff] at hr
  obtain ⟨x, rfl, rfl⟩ := hr
  exact ⟨rfl, rfl⟩

end PinOps

/-- The transcript `T` agrees with the pinned samples `kg?` and `enc?` at the epoch `e`, where
public keys are compared by header and vector, and KEM keys by their epoch key at `e`. -/
def PinnedTranscript (kg? : Option (P.PK × P.SK)) (enc? : Option (P.det.St × P.det.C₁ × P.K))
    (e : ℕ) (T : ℕ → Braid.EpochTranscript P.toBraid) : Prop :=
  (∀ pk₀ sk₀, kg? = some (pk₀, sk₀) → ∀ pk sk, (T e).keypair = some (pk, sk) →
    sk = sk₀ ∧ P.det.toHeader pk = P.det.toHeader pk₀ ∧ P.det.toVector pk = P.det.toVector pk₀) ∧
  (∀ es₀ ct1₀ k₀, enc? = some (es₀, ct1₀, k₀) → ∀ es ct1 k, (T e).encaps1 = some (es, ct1, k) →
    es = es₀ ∧ ct1 = ct1₀ ∧ P.kdfOK k e = P.kdfOK k₀ e)

/-- The pinned invariant: the game state `s` is sample-consistent for a transcript that agrees
with `kg?` and `enc?` at the epoch `e` (`PinnedTranscript`). -/
def PinnedInv (kg? : Option (P.PK × P.SK)) (enc? : Option (P.det.St × P.det.C₁ × P.K)) (e : ℕ)
    (s : GameState P AuthState) : Prop :=
  (∃ (ik : InitKey) (T : ℕ → Braid.EpochTranscript P.toBraid),
    Braid.TranscriptInv auth (fun _ _ _ _ _ _ => True) ik T s.toBraid ∧
      PinnedTranscript kg? enc? e T) ∧ Ct1AckInv s

section PinnedInv

variable {kg? : Option ((P.PK × P.SK) × P.det.KeygenRand)}
  {enc? : Option ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)} {e : ℕ}

/-- The empty transcript satisfies `PinnedTranscript`. -/
private theorem pinnedTranscript_empty (kg? : Option (P.PK × P.SK))
    (enc? : Option (P.det.St × P.det.C₁ × P.K)) (e : ℕ) :
    PinnedTranscript kg? enc? e (fun _ => { keypair := none, encaps1 := none }) := by
  simp only [PinnedTranscript, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_self]

/-- The initial game state satisfies `PinnedInv`. -/
theorem pinnedInv_initState (kg? : Option (P.PK × P.SK))
    (enc? : Option (P.det.St × P.det.C₁ × P.K)) (e : ℕ) (ik : InitKey) :
    PinnedInv auth kg? enc? e (initState auth ik) :=
  ⟨⟨ik, _, Braid.transcriptInv_initGameState (P := P.toBraid) auth ik,
    pinnedTranscript_empty kg? enc? e⟩, ct1AckInv_initGameState auth ik⟩

/-- `PinnedInv` does not depend on the sets `exposed` and `challenged`. -/
theorem PinnedInv.with_bookkeeping {kg? : Option (P.PK × P.SK)}
    {enc? : Option (P.det.St × P.det.C₁ × P.K)} {e : ℕ} {s : GameState P AuthState}
    (h : PinnedInv auth kg? enc? e s) (exposed challenged : Finset ℕ) :
    PinnedInv auth kg? enc? e { s with exposed := exposed, challenged := challenged } :=
  let ⟨⟨ik, T, hT, hpin⟩, hack⟩ := h
  ⟨⟨ik, T, hT.setFlags exposed challenged, hpin⟩, hack⟩

/-- Under `PinnedInv` with `enc? = some (es₀, ct1₀, k₀)`, every key recorded at `e` is
`P.kdfOK k₀ e`. -/
theorem PinnedInv.keys_eq {kg? : Option (P.PK × P.SK)} {es₀ : P.det.St} {ct1₀ : P.det.C₁}
    {k₀ : P.K} {e : ℕ} {s : GameState P AuthState}
    (h : PinnedInv auth kg? (some (es₀, ct1₀, k₀)) e s) (party : Bool) {k : P.EpochKey}
    (hk : s.keysAt party e = some k) : k = P.kdfOK k₀ e := by
  obtain ⟨⟨ik, T, hT, -, hpin⟩, -⟩ := h
  have hkeys := hT.keys party e
  have hk' : (if party then s.toBraid.keyA else s.toBraid.keyB) e = some k := by
    cases party <;> exact hk
  rw [hk'] at hkeys
  by_cases hb : 0 < e ∧
    e ≤ (if party then s.toBraid.stA else s.toBraid.stB).completedEpoch
  · rw [ite_eq_left hb] at hkeys
    obtain ⟨⟨es, ct1, key⟩, hc, hkey⟩ := Option.map_eq_some_iff.mp hkeys.symm
    obtain ⟨-, -, hkdf⟩ := hpin es₀ ct1₀ k₀ rfl es ct1 key hc
    dsimp only at hkey
    rw [← hkey, hkdf]
  · rw [ite_eq_right hb] at hkeys
    cases hkeys

/-- Under `PinnedInv` with `kg? = some (pk₀, sk₀)`, a party in the state `headerReceived` at the
epoch `e` stores the header of `pk₀`. -/
theorem PinnedInv.hdr_eq {pk₀ : P.PK} {sk₀ : P.SK} {enc? : Option (P.det.St × P.det.C₁ × P.K)}
    {e : ℕ} {s : GameState P AuthState} (h : PinnedInv auth (some (pk₀, sk₀)) enc? e s)
    (party : Bool) {core : CtSender.HeaderReceived P AuthState} {dec : P.decEk.D}
    (hst : s.stateAt party = .headerReceived core dec) (he : core.ep = e) :
    core.hdr = P.det.toHeader pk₀ := by
  obtain ⟨⟨ik, T, hT, hpin, -⟩, -⟩ := h
  have hL := hT.local (P := P.toBraid) auth party
  rw [GameState.toBraid_stateAt, hst] at hL
  simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hL
  obtain ⟨-, -, pk, sk, hkp, hhdr, -⟩ := hL
  rw [he] at hkp
  obtain ⟨-, hh, -⟩ := hpin pk₀ sk₀ rfl pk sk hkp
  exact hhdr.trans hh

/-- Under `PinnedInv`, `pinOps kg? enc? e` is possible at the state of each party, if the pinned
samples are possible and `enc?` is pinned only together with `kg?`. -/
theorem pinOps_possibleAt
    (hkg : ∀ kg, kg? = some kg → kg.1 ∈ support P.det.toKEM.keygen)
    (henc : ∀ kg enc, kg? = some kg → enc? = some enc →
      enc.1 ∈ support (P.det.toIncremental.encaps1 (P.det.toHeader kg.1.1)))
    (hstage : ∀ enc, enc? = some enc → ∃ kg, kg? = some kg)
    {s : GameState P AuthState} (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s)
    (party : Bool) : OpsPossibleAt (pinOps kg? enc? e) (s.stateAt party) := by
  cases hst : s.stateAt party
  case keysUnsampled core =>
    intro out hout
    by_cases hee : core.ep = e
    · rw [hee, pinOps_keygenRleak_self] at hout
      cases hkgq : kg? with
      | none =>
        rw [hkgq] at hout
        simp only [Option.elim] at hout
        rw [← P.det.toRandLeak.keygen_fst]
        exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, by simp only [MonadAttach.support_pure,
            Set.mem_singleton_iff]⟩
      | some kg =>
        rw [hkgq] at hout
        simp only [Option.elim, mem_support_pure_iff] at hout
        subst hout
        exact hkg _ hkgq
    · rw [pinOps_keygenRleak_of_ne _ _ _ hee] at hout
      rw [← P.det.toRandLeak.keygen_fst]
      exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, by simp only [MonadAttach.support_pure,
          Set.mem_singleton_iff]⟩
  case headerReceived core dec =>
    intro out hout
    by_cases hee : core.ep = e
    · rw [hee, pinOps_encaps1Rleak_self] at hout
      cases hencq : enc? with
      | none =>
        rw [hencq] at hout
        simp only [Option.elim] at hout
        exact (opsPossible_real (P := P)).2.1 core.ep core.hdr out hout
      | some enc =>
        rw [hencq] at hout
        simp only [Option.elim, mem_support_pure_iff] at hout
        subst hout
        obtain ⟨⟨⟨pk₀, sk₀⟩, rkg⟩, hkgq⟩ := hstage _ hencq
        rw [hkgq, Option.map_some] at hs
        rw [PinnedInv.hdr_eq auth hs party hst hee]
        exact henc _ _ hkgq hencq
    · rw [pinOps_encaps1Rleak_of_ne _ _ _ hee] at hout
      exact (opsPossible_real (P := P)).2.1 core.ep core.hdr out hout
  all_goals trivial

variable [DecidableEq P.EpochKey]

/-- A send of `party` through `sendWith auth (pinOps kg? enc? e)` preserves `PinnedInv` if the
pinned operations are possible at the state of `party`. -/
theorem pinnedInv_sendUpdate {s : GameState P AuthState} (party : Bool)
    (hposs : OpsPossibleAt (pinOps kg? enc? e) (s.stateAt party))
    (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s) {r : SendResult P AuthState}
    (hr : r ∈ support (sendWith auth (pinOps kg? enc? e) (s.stateAt party))) :
    PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e (sendUpdate s party r) := by
  classical
  obtain ⟨⟨ik, T, hT, hpin⟩, hack⟩ := hs
  have hedge : Braid.SendEdge auth (s.toBraid.stateAt party) r.toBraid := by
    rw [GameState.toBraid_stateAt]
    exact sendEdge_toBraid auth (sendWith_mem_support_send auth hposs hr)
  have hCP := Braid.controlInv_statePairInv_sendUpdate (P := P.toBraid) auth ⟨hT.control,
    hT.statePair⟩ party hedge
  have hc := Braid.sendUpdate_correct_of_transcriptInv (P := P.toBraid) auth hT party hedge
  have heq := Braid.sendUpdate_eq_successor_of_correct s.toBraid party r.toBraid hT.correct hc
  rw [heq] at hCP
  refine ⟨⟨ik, ?_⟩, ct1AckInv_sendUpdate auth party hposs hack hr⟩
  rw [toBraid_sendUpdate, heq]
  cases hst : s.stateAt party with
  | keysUnsampled core =>
    have hst' : s.toBraid.stateAt party = .keysUnsampled core.ep core.authSt := by
      rw [GameState.toBraid_stateAt, hst]; rfl
    rw [hst'] at hedge
    generalize hrb : r.toBraid = rb at hedge hCP
    obtain ⟨_, _, pk, sk, -⟩ := hedge
    have hT' := Braid.send_keysUnsampled_transcript (P := P.toBraid) auth hT party hst' pk sk hCP
    have hstate := congrArg Braid.SendResult.state hrb
    refine ⟨_, hT', fun pk₀ sk₀ hkg pk' sk' hkp => ?_, fun es₀ ct1₀ k₀ henc es ct1 k hc' => ?_⟩
    · by_cases hee : core.ep = e
      · subst hee
        rw [Function.update_self] at hkp
        simp only [Option.some.injEq, Prod.mk.injEq] at hkp
        obtain ⟨rfl, rfl⟩ := hkp
        obtain ⟨kg, rfl⟩ : ∃ kg, kg? = some kg := by
          cases hkgq : kg? with
          | none => rw [hkgq] at hkg; simp only [Option.map_none, reduceCtorEq] at hkg
          | some kg => exact ⟨kg, rfl⟩
        simp only [Option.map_some, Option.some.injEq] at hkg
        rw [hst] at hr
        have hr' := sendWith_pinOps_keysUnsampled auth enc? core.ep kg core rfl hr
        simp only [hkg] at hr'
        have hstate' := congrArg PartyState.toBraid hr'
        rw [show r.toBraid.state = r.state.toBraid from rfl, hstate'] at hstate
        dsimp only [PartyState.toBraid] at hstate
        obtain ⟨-, -, hsk, hvec, henc⟩ := Braid.State.keysSampled.inj hstate
        refine ⟨hsk.symm, ?_, hvec.symm⟩
        exact (congrArg
          (fun st : EncoderState (P.det.PKheader × P.Mac) P.Sym => st.payload.1) henc).symm
      · rw [Function.update_of_ne (Ne.symm hee)] at hkp
        exact hpin.1 pk₀ sk₀ hkg pk' sk' hkp
    · have hc'' : (T e).encaps1 = some (es, ct1, k) := by
        by_cases hee : core.ep = e
        · rw [hee, Function.update_self] at hc'; exact hc'
        · rw [Function.update_of_ne (Ne.symm hee)] at hc'; exact hc'
      exact hpin.2 es₀ ct1₀ k₀ henc es ct1 k hc''
  | headerReceived core dec =>
    have hst' : s.toBraid.stateAt party = .headerReceived core.ep core.authSt core.hdr dec := by
      rw [GameState.toBraid_stateAt, hst]; rfl
    rw [hst'] at hedge
    generalize hrb : r.toBraid = rb at hedge hCP
    cases hedge
    rename_i es ct1 key _
    have hT' := Braid.send_headerReceived_transcript (P := P.toBraid) auth hT party hst' es ct1
      key hCP
    have hstate := congrArg Braid.SendResult.state hrb
    have hout := congrArg Braid.SendResult.outputKey hrb
    refine ⟨_, hT', fun pk₀ sk₀ hkg pk' sk' hkp => ?_, fun es₀ ct1₀ k₀ henc es' ct1' k' hc' => ?_⟩
    · have hkp' : (T e).keypair = some (pk', sk') := by
        by_cases hee : core.ep = e
        · rw [hee, Function.update_self] at hkp; exact hkp
        · rw [Function.update_of_ne (Ne.symm hee)] at hkp; exact hkp
      exact hpin.1 pk₀ sk₀ hkg pk' sk' hkp'
    · by_cases hee : core.ep = e
      · subst hee
        rw [Function.update_self] at hc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hc'
        obtain ⟨rfl, rfl, rfl⟩ := hc'
        obtain ⟨enc, rfl⟩ : ∃ enc, enc? = some enc := by
          cases hencq : enc? with
          | none => rw [hencq] at henc; simp only [Option.map_none, reduceCtorEq] at henc
          | some enc => exact ⟨enc, rfl⟩
        simp only [Option.map_some, Option.some.injEq] at henc
        rw [hst] at hr
        obtain ⟨hr', hout'⟩ := sendWith_pinOps_headerReceived auth kg? core.ep enc core dec rfl hr
        simp only [henc] at hr' hout'
        have hstate' := congrArg PartyState.toBraid hr'
        rw [show r.toBraid.state = r.state.toBraid from rfl, hstate'] at hstate
        dsimp only [PartyState.toBraid] at hstate
        obtain ⟨-, -, -, hes, hct1, -, -⟩ := Braid.State.ct1Sampled.inj hstate
        rw [show r.toBraid.outputKey = r.outputKey from rfl, hout'] at hout
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hout
        exact ⟨hes.symm, hct1.symm, hout.symm⟩
      · rw [Function.update_of_ne (Ne.symm hee)] at hc'
        exact hpin.2 es₀ ct1₀ k₀ henc es' ct1' k' hc'
  | _ =>
    refine ⟨T, Braid.send_existing_transcript (P := P.toBraid) auth hT party hedge ?_ hCP, hpin⟩
    rw [GameState.toBraid_stateAt, hst]
    trivial

include hSound in
/-- A successful receive by `party` of a message recorded by its peer, through
`recvWith auth (idealOps (pinOps kg? enc? e) s)`, preserves `PinnedInv`. -/
theorem pinnedInv_recvUpdate {s : GameState P AuthState}
    (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s) (party : Bool) {n : ℕ}
    {msg : Message P.Sym} {tsnd : ℕ} (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    {r : RecvResult P AuthState}
    (hr : recvWith auth (idealOps (pinOps kg? enc? e) s) (s.stateAt party) msg = .ok r) :
    PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e
      (recvUpdate s party tsnd r r.receivingEpoch) := by
  obtain ⟨⟨ik, T, hT, hpin⟩, hack⟩ := hs
  obtain ⟨hT', hack', -⟩ := transcriptInv_recvUpdate_ideal auth hSound (ops := pinOps kg? enc? e)
    (fun _ => rfl) hT hack party hentry hr
  exact ⟨⟨ik, T, hT', hpin⟩, hack'⟩

include hSound in
/-- The correctness queries of the pinned instance preserve `PinnedInv`, provided that the pinned
samples are possible and that `enc?` is pinned only together with `kg?`. -/
theorem pinnedCorrectness_preserves_at
    (hkg : ∀ kg, kg? = some kg → kg.1 ∈ support P.det.toKEM.keygen)
    (henc : ∀ kg enc, kg? = some kg → enc? = some enc →
      enc.1 ∈ support (P.det.toIncremental.encaps1 (P.det.toHeader kg.1.1)))
    (hstage : ∀ enc, enc? = some enc → ∃ kg, kg? = some kg)
    (s : GameState P AuthState) (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Domain)
    (res : (SCKAScheme.sckaCorrectnessSpec (Message P.Sym)).Range t × GameState P AuthState)
    (hres : res ∈ support ((SCKAScheme.sckaCorrectnessImpl
      (schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey) t).run s)) :
    PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e res.2 :=
  schemeWith_correctness_preserves auth sampleInitKey (pinOps kg? enc? e)
    (PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e) s hs
    (fun party _ hr => pinnedInv_sendUpdate auth party
      (pinOps_possibleAt auth hkg henc hstage hs party) hs hr)
    (fun party _ _ _ hentry => by
      obtain ⟨r, hr, -⟩ := recvWith_ideal_outcome auth hSound
        (ops := pinOps kg? enc? e) (fun _ => rfl) hs.1.choose_spec.choose_spec.1 hs.2 party hentry
      exact ⟨r, hr, pinnedInv_recvUpdate auth hSound
        hs party hentry hr⟩)
    t res hres

end PinnedInv

/-! ### Simulated operations and the hiding map -/

/-- The simulated operations: at the epoch `e`, they return the public values `pk`, `ct1`, and
`ct2` with the dummy secrets `d`, and at every other epoch they are the operations of SPQR. -/
def simOps (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂) (d : Dummies P) (e : ℕ) : Ops P where
  keygenRleak t :=
    if t = e then (fun z => ((pk, d.sk), z.2)) <$> P.det.toRandLeak.keygenRleak
    else P.det.toRandLeak.keygenRleak
  encaps1Rleak t hdr :=
    if t = e then (fun z => ((d.es, ct1, d.k), z.2)) <$> P.det.toRandLeak.encaps1Rleak hdr
    else P.det.toRandLeak.encaps1Rleak hdr
  encaps2 t es hdr vec := if t = e then ct2 else P.det.encaps2Det es hdr vec
  completeKey t sk c1 c2 :=
    (P.det.decapsDet sk (P.det.splitC.symm (c1, c2))).map (fun k => P.kdfOK k t)

/-- The hiding map on party states: it replaces the decapsulation key or the encapsulation state
stored in a state of the epoch `e` by that of `d`. -/
def hideSt (e : ℕ) (d : Dummies P) : PartyState P AuthState → PartyState P AuthState
  | .keysSampled core enc =>
      .keysSampled (if core.ep = e then { core with sk := d.sk } else core) enc
  | .headerSent core enc dec =>
      .headerSent (if core.ep = e then { core with sk := d.sk } else core) enc dec
  | .ct1Received core enc =>
      .ct1Received (if core.ep = e then { core with sk := d.sk } else core) enc
  | .ekSentCt1Received core dec =>
      .ekSentCt1Received (if core.ep = e then { core with sk := d.sk } else core) dec
  | .ct1Sampled core enc dec =>
      .ct1Sampled (if core.ep = e then { core with encapsSt := d.es } else core) enc dec
  | .ekReceivedCt1Sampled core enc =>
      .ekReceivedCt1Sampled (if core.ep = e then { core with encapsSt := d.es } else core) enc
  | .ct1Acknowledged core dec =>
      .ct1Acknowledged (if core.ep = e then { core with encapsSt := d.es } else core) dec
  | st => st

/-- The hiding map on game states: it applies `hideSt e d` to both party states and
`hideKeys e τ` to both key tables. -/
@[simps -fullyApplied]
def hideState (e : ℕ) (d : Dummies P) (τ : P.EpochKey) (s : GameState P AuthState) :
    GameState P AuthState :=
  { s with
    stA := hideSt e d s.stA
    stB := hideSt e d s.stB
    keyA := hideKeys e τ s.keyA
    keyB := hideKeys e τ s.keyB }

/-- The hiding map on send results, which hides the new state and the output key. -/
def hideSendRes (e : ℕ) (d : Dummies P) (τ : P.EpochKey) (r : SendResult P AuthState) :
    SendResult P AuthState :=
  ⟨r.msg, r.sendingEpoch, r.outputKey.map (hideKey e τ), hideSt e d r.state⟩

/-- The version of `hideSendRes` for receive results. -/
def hideRecvRes (e : ℕ) (d : Dummies P) (τ : P.EpochKey) (r : RecvResult P AuthState) :
    RecvResult P AuthState :=
  ⟨r.receivingEpoch, r.outputKey.map (hideKey e τ), hideSt e d r.state⟩

variable (e : ℕ) (d : Dummies P) (τ : P.EpochKey)

/-- `hideSt` preserves the epoch. -/
theorem hideSt_epoch (st : PartyState P AuthState) : (hideSt e d st).epoch = st.epoch := by
  cases st <;> simp only [hideSt, PartyState.epoch] <;> split_ifs <;> rfl

/-- `hideSt` preserves `holdsSecret`. -/
@[simp] theorem hideSt_holdsSecret (st : PartyState P AuthState) :
    (hideSt e d st).holdsSecret = st.holdsSecret := by
  cases st <;> rfl

/-- `hideSt` preserves `authUpdated`. -/
@[simp] theorem hideSt_authUpdated (st : PartyState P AuthState) :
    (hideSt e d st).authUpdated = st.authUpdated := by
  cases st <;> rfl

/-- `hideSt` preserves `samplesRand`. -/
@[simp] theorem hideSt_samplesRand (st : PartyState P AuthState) :
    (hideSt e d st).samplesRand = st.samplesRand := by
  cases st <;> rfl

/-- `hideSt e d` fixes every state whose epoch is not `e`. -/
theorem hideSt_eq_of_ne {st : PartyState P AuthState} (h : st.epoch ≠ e) : hideSt e d st = st := by
  cases st <;> simp only [hideSt, PartyState.epoch] at h ⊢ <;> simp only [h, ↓reduceIte]

/-- `hideSt e d` fixes every state that holds no secret. -/
theorem hideSt_eq_self_of_not_holdsSecret {st : PartyState P AuthState}
    (h : st.holdsSecret = false) : hideSt e d st = st := by
  cases st <;> first
    | rfl
    | simp only [PartyState.holdsSecret, PartyState.sk?, Option.isSome_some, PartyState.encapsSt?,
        Option.isSome_none, Bool.or_false, Bool.true_eq_false, Bool.or_true] at h

/-- `hideState` fixes the initial game state. -/
theorem hideState_initState (ik : InitKey) :
    hideState e d τ (initState auth ik) = initState auth ik := by
  simp only [hideState, hideSt, initState, SCKAScheme.initGameState, initA, initB, hideKeys_none]

/-- The key table of `party` in a hidden game state is its hidden key table. -/
private theorem hideState_keysAt (s : GameState P AuthState) (party : Bool) :
    (hideState e d τ s).keysAt party = hideKeys e τ (s.keysAt party) := by
  cases party <;> rfl

/-- The state of `party` in a hidden game state is its hidden state. -/
theorem hideState_stateAt (s : GameState P AuthState) (party : Bool) :
    (hideState e d τ s).stateAt party = hideSt e d (s.stateAt party) := by
  cases party <;> rfl

/-- Hiding keeps the messages recorded by `party`. -/
theorem hideState_messagesAt (s : GameState P AuthState) (party : Bool) :
    (hideState e d τ s).messagesAt party = s.messagesAt party := by
  cases party <;> rfl

/-! ### Hiding commutes with sends -/

section Sends

variable (kemMat : KEMMaterial P)

/-- The ordinary send of the simulated instance from the hidden state `hideSt e d st` has the
distribution of the hidden result of the honest send from `st`. -/
theorem sendWith_sim_hide (st : PartyState P AuthState) :
    sendWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e) (hideSt e d st) =ᵈ
      hideSendRes e d (P.kdfOK d.k e) <$>
        sendWith auth (pinOps (some kemMat.kg) (some kemMat.enc) e) st := by
  obtain ⟨⟨⟨pk, sk⟩, rkg⟩, ⟨⟨es, c1, k⟩, renc⟩⟩ := kemMat
  cases st
  case keysUnsampled core =>
    by_cases h : core.ep = e
    · subst h
      simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, Option.elim, ↓reduceIte,
        KEMMaterial.pk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine (OracleComp.EvalDistEq.bind_const_of_support P.det.toRandLeak.keygenRleak
        (fun _ _ => rfl)).trans (ToVCVio.evalDistEq_of_eq ?_)
      simp only [authAt_macHeader, hideSendRes, Option.map_none, hideSt, ↓reduceIte]
    · simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, h, ↓reduceIte,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        KEMScheme.IncrementalKEMDet.toRandLeak, KEMScheme.IncrementalKEMDet.toIncremental]
      refine ToVCVio.evalDistEq_of_eq (bind_congr fun z => ?_)
      simp only [authAt_macHeader, hideSendRes, Option.map_none, hideSt, h, ↓reduceIte]
  case headerReceived core dec =>
    by_cases h : core.ep = e
    · subst h
      simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, Option.elim, ↓reduceIte,
        KEMMaterial.ct1, KEMMaterial.epochKey, KEMMaterial.key, map_eq_bind_pure_comp, bind_assoc,
        pure_bind, Function.comp_def, authAt_update_self]
      refine (OracleComp.EvalDistEq.bind_const_of_support (P.det.toRandLeak.encaps1Rleak core.hdr)
        (fun _ _ => rfl)).trans (ToVCVio.evalDistEq_of_eq ?_)
      simp only [hideSendRes, Option.map_some, hideKey, ↓reduceIte, hideSt]
    · simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, h, ↓reduceIte,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        authAt_update_of_ne auth e _ _ h, KEMScheme.IncrementalKEMDet.toRandLeak,
        KEMScheme.IncrementalKEMDet.toIncremental]
      refine ToVCVio.evalDistEq_of_eq (bind_congr fun z => ?_)
      simp only [hideSendRes, Option.map_some, hideKey, h, ↓reduceIte, hideSt]
  all_goals
    refine ToVCVio.evalDistEq_of_eq ?_
    simp only [sendWith, sendRleakWith, SPQR.send, Chunked.send, hideSt, hideSendRes, map_pure]
    first | (split_ifs <;> simp only [Option.map_none, *]) | simp only [Option.map_none]

/-- If the send from `st` draws no fresh coins at `e`, the simulated leaking send from
`hideSt e d st` is the honest leaking send from `st` with the result hidden and the same coins. -/
theorem sendRleakWith_sim_hide_of_not_samples (st : PartyState P AuthState)
    (h : ¬ (st.samplesRand = true ∧ st.epoch = e)) :
    sendRleakWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e) (hideSt e d st) =
      Prod.map (hideSendRes e d (P.kdfOK d.k e)) id <$>
        sendRleakWith auth (pinOps (some kemMat.kg) (some kemMat.enc) e) st := by
  obtain ⟨⟨⟨pk, sk⟩, rkg⟩, ⟨⟨es, c1, k⟩, renc⟩⟩ := kemMat
  cases st
  case keysUnsampled core =>
    have hne : core.ep ≠ e := fun hee => h ⟨rfl, hee⟩
    simp only [sendRleakWith, hideSt, simOps, pinOps, hne, ↓reduceIte, map_eq_bind_pure_comp,
      Function.comp_def, KEMScheme.IncrementalKEMDet.toRandLeak,
      KEMScheme.IncrementalKEMDet.toIncremental, bind_assoc, pure_bind]
    refine bind_congr fun z => ?_
    simp only [authAt_macHeader, Prod.map_apply, hideSendRes, Option.map_none, hideSt, hne,
        ↓reduceIte, id_eq]
  case headerReceived core dec =>
    have hne : core.ep ≠ e := fun hee => h ⟨rfl, hee⟩
    simp only [sendRleakWith, hideSt, simOps, pinOps, hne, ↓reduceIte, map_eq_bind_pure_comp,
      Function.comp_def, authAt_update_of_ne auth e _ _ hne,
      KEMScheme.IncrementalKEMDet.toRandLeak, KEMScheme.IncrementalKEMDet.toIncremental,
      bind_assoc, pure_bind]
    refine bind_congr fun z => ?_
    simp only [Prod.map_apply, hideSendRes, Option.map_some, hideKey, hne, ↓reduceIte, hideSt,
        id_eq]
  all_goals
    simp only [sendRleakWith, SPQR.send, Chunked.send, hideSt, hideSendRes, map_pure, Prod.map]
    first | (split_ifs <;> simp only [Option.map_none, id_eq, *]) | simp only [Option.map_none,
        id_eq]

end Sends

/-- The simulated instance at the game state `s`: SPQR over the ideal operations of
`simOps pk ct1 ct2 d e`, with the authenticator `authAt auth e upd`. -/
abbrev simSchemeOf (pk : P.PK) (ct1 : P.det.C₁) (ct2 : P.det.C₂)
    (upd : AuthState → AuthState) (s : GameState P AuthState) :=
  schemeWith (authAt auth e upd) (idealOps (simOps pk ct1 ct2 d e) s) sampleInitKey

/-! ### Hiding commutes with receives -/

variable (kemMat : KEMMaterial P)

section Facts

variable {ik : InitKey} {T : ℕ → Braid.EpochTranscript P.toBraid} {s : GameState P AuthState}
  {D : ℕ → P.toBraid.PK → P.toBraid.SK → P.toBraid.inc.St → P.toBraid.inc.C₁ → P.toBraid.K → Prop}
  (hT : Braid.TranscriptInv auth D ik T s.toBraid)
  (hpin : PinnedTranscript (some kemMat.kg.1) (some kemMat.enc.1) e T)

include hT hpin

include hSound in
/-- If the vector decoder completes on a vector chunk that the peer recorded at the epoch `e`,
the decoded vector is that of `kemMat.pk`. -/
private theorem ek_decoded_eq (party : Bool)
    {n tsnd : ℕ} {payload : Payload P.Sym} {chunk : ℕ × P.Sym}
    (hentry : s.messagesAt (!party) n = some (⟨e, payload⟩, tsnd))
    (hpay : payload = .ek chunk ∨ payload = .ekCt1Ack chunk)
    {pk : P.PK} {sk : P.SK} (hkp : (T e).keypair = some (pk, sk))
    {dec : P.decEk.D} (hrcv : P.decEk.Received P.ecpEk (P.det.toVector pk) dec)
    {vec : P.det.PKvector} (hv : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = some vec) :
    vec = P.det.toVector kemMat.pk := by
  have hPayload := hT.messages (!party) n _ tsnd (GameState.toBraid_messagesAt_eq_some hentry)
  obtain ⟨pk', sk', i, hkp', hch⟩ : ∃ pk' sk' i, (T e).keypair = some (pk', sk') ∧
      chunk = P.ecpEk.encode (P.det.toVector pk') i := by
    rcases hpay with rfl | rfl <;>
      simp only [Message.toBraid, Braid.MessagePayloadInv, Option.some.injEq] at hPayload <;>
      exact hPayload
  obtain ⟨rfl, -⟩ : pk = pk' ∧ sk = sk' := by
    simpa only [Option.some.injEq, Prod.mk.injEq] using hkp.symm.trans hkp'
  have hC := hSound.ek.received_addChunk hrcv i
  erw [← hch] at hC
  obtain ⟨-, hnone | hsome⟩ := hC
  · rw [hnone] at hv; cases hv
  · rw [hsome] at hv
    obtain ⟨-, -, hvec⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
    rw [← hvec]
    exact (Option.some.inj hv).symm

/-- A party in `ct1Sampled` at `e` stores the header of `kemMat.pk` and `kemMat.es`, and its vector
decoder has received only chunks of the vector of the key pair that `T` records at `e`. -/
private theorem PinnedInv.ct1Sampled_facts (party : Bool) {core : CtSender.Ct1Sent P AuthState}
    {enc : EncoderState P.det.C₁ P.Sym} {dec : P.decEk.D}
    (hst : s.stateAt party = .ct1Sampled core enc dec) (he : core.ep = e) :
    core.hdr = P.det.toHeader kemMat.pk ∧ core.encapsSt = kemMat.es ∧
      ∃ pk sk, (T e).keypair = some (pk, sk) ∧
        P.decEk.Received P.ecpEk (P.det.toVector pk) dec := by
  have hL := hT.local (P := P.toBraid) auth party
  rw [GameState.toBraid_stateAt, hst] at hL
  simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, -, hrcv⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, -⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hes, pk, sk, hkp, hrcv⟩

/-- A party in the state `ekReceivedCt1Sampled` at the epoch `e` stores the header and the vector
of `kemMat.pk` and the encapsulation state `kemMat.es`. -/
private theorem PinnedInv.ekReceived_facts (party : Bool)
    {core : CtSender.Ct1SentEkReceived P AuthState} {enc : EncoderState P.det.C₁ P.Sym}
    (hst : s.stateAt party = .ekReceivedCt1Sampled core enc) (he : core.ep = e) :
    core.hdr = P.det.toHeader kemMat.pk ∧ core.ek = P.det.toVector kemMat.pk
      ∧ core.encapsSt = kemMat.es := by
  have hL := hT.local (P := P.toBraid) auth party
  rw [GameState.toBraid_stateAt, hst] at hL
  simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, hvec, -⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, hv⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hvec.trans hv, hes⟩

/-- The version of `PinnedInv.ct1Sampled_facts` for the state `ct1Acknowledged`. -/
private theorem PinnedInv.ct1Acknowledged_facts (party : Bool)
    {core : CtSender.Ct1Sent P AuthState} {dec : P.decEk.D}
    (hst : s.stateAt party = .ct1Acknowledged core dec) (he : core.ep = e) :
    core.hdr = P.det.toHeader kemMat.pk ∧ core.encapsSt = kemMat.es ∧
      ∃ pk sk, (T e).keypair = some (pk, sk) ∧
        P.decEk.Received P.ecpEk (P.det.toVector pk) dec := by
  have hL := hT.local (P := P.toBraid) auth party
  rw [GameState.toBraid_stateAt, hst] at hL
  simp only [PartyState.toBraid, Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, hrcv⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, -⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hes, pk, sk, hkp, hrcv⟩

end Facts

section Receive

/-- The six pairs of a state `st` and a message `msg` of the epoch of `st` on which `recvWith`
differs from `recv`. -/
private def isOverrideCell : PartyState P AuthState → Message P.Sym → Prop
  | .ekSentCt1Received core _, ⟨me, .ct2 _⟩ => me = core.ep
  | .ct1Sampled core _ _, ⟨me, .ekCt1Ack _⟩ => me = core.ep
  | .ekReceivedCt1Sampled core _, ⟨me, .ct1Ack⟩ => me = core.ep
  | .ekReceivedCt1Sampled core _, ⟨me, .ekCt1Ack _⟩ => me = core.ep
  | .ct1Acknowledged core _, ⟨me, .ek _⟩ => me = core.ep
  | .ct1Acknowledged core _, ⟨me, .ekCt1Ack _⟩ => me = core.ep
  | _, _ => False

/-- On a message whose epoch is not that of `st`, `recvWith` is `recv`. -/
private theorem recvWith_of_epoch_ne {A : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac} (ops : Ops P) (st : PartyState P AuthState)
    (msg : Message P.Sym) (hne : msg.epoch ≠ st.epoch) :
    recvWith A ops st msg = recv P A st msg := by
  obtain ⟨me, payload⟩ := msg
  cases st <;> cases payload <;> try rfl
  all_goals
    simp only [PartyState.epoch] at hne
    simp only [recvWith, hne, ↓reduceIte]

/-- On a message whose epoch is not that of `st`, the receive over `authAt auth e upd` from the
hidden state is the hidden result of the receive over `auth` from `st`. -/
private theorem recv_hide_of_epoch_ne (upd : AuthState → AuthState) (st : PartyState P AuthState)
    (msg : Message P.Sym) (hne : msg.epoch ≠ st.epoch) :
    recv P (authAt auth e upd) (hideSt e d st) msg =
      Except.map (hideRecvRes e d τ) (recv P auth st msg) := by
  obtain ⟨me, payload⟩ := msg
  simp only at hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : me < (hideSt e d st).epoch := by rwa [hideSt_epoch]
    simp only [recv, hlt', ↓reduceIte, Except.map, hlt, hideRecvRes, Option.map_none]
  · have hgt' : (hideSt e d st).epoch < me := by rwa [hideSt_epoch]
    have hnl : ¬ me < st.epoch := not_lt.mpr hgt.le
    have hnl' : ¬ me < (hideSt e d st).epoch := not_lt.mpr hgt'.le
    dsimp only [recv]
    rw [ite_eq_right hnl', ite_eq_left hgt', ite_eq_right hnl, ite_eq_left hgt]
    by_cases he : st.epoch = e
    all_goals cases st
    case pos.ct2Sampled core _ | neg.ct2Sampled core _ =>
      dsimp only [hideSt]; cases CtSender.recvNextEpoch core me <;> rfl
    all_goals rfl

/-- Outside `isOverrideCell`, the receive over `authAt auth e upd` and `ops₁` from the hidden
state is the hidden result of the receive over `auth` and `ops₂` from `st`. -/
private theorem recvWith_hide_other (ops₁ ops₂ : Ops P) (upd : AuthState → AuthState)
    (st : PartyState P AuthState) (msg : Message P.Sym) (h : ¬ isOverrideCell st msg) :
    recvWith (authAt auth e upd) ops₁ (hideSt e d st) msg =
      Except.map (hideRecvRes e d τ) (recvWith auth ops₂ st msg) := by
  by_cases hme : msg.epoch = st.epoch
  swap
  · rw [recvWith_of_epoch_ne _ _ _ (by rwa [hideSt_epoch]), recvWith_of_epoch_ne _ _ _ hme]
    exact recv_hide_of_epoch_ne auth e d τ upd st msg hme
  obtain ⟨me, payload⟩ := msg
  cases st <;> simp only [PartyState.epoch] at hme <;> subst hme
  case keysUnsampled core | headerReceived core _ | ct2Sampled core _ =>
    cases payload <;> simp only [recvWith, hideSt, recv, PartyState.epoch, lt_self_iff_false,
        ↓reduceIte, Except.map, hideRecvRes, Option.map_none]
  case keysSampled core enc =>
    by_cases he : core.ep = e <;> cases payload <;>
      simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
          Except.map, hideRecvRes, Option.map_none, EkSender.sendEk]
  case headerSent core enc dec =>
    cases payload
    case ct1 chunk =>
      by_cases he : core.ep = e <;>
        (simp only [recvWith, recv, hideSt, he, ↓reduceIte, PartyState.epoch, lt_self_iff_false,
          EkSender.recvCt1];
         cases P.decCt1.decodedPayload (P.decCt1.addChunk dec chunk) <;>
          simp only [Except.map, hideRecvRes, Option.map_none, hideSt, he, ↓reduceIte])
    all_goals
      by_cases he : core.ep = e <;>
        simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
            Except.map, hideRecvRes, Option.map_none]
  case ct1Received core enc =>
    by_cases he : core.ep = e <;> cases payload <;>
      simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
          Except.map, hideRecvRes, Option.map_none]
  case ekSentCt1Received core dec =>
    cases payload
    case ct2 => exact absurd rfl h
    all_goals
      by_cases he : core.ep = e <;>
        simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
            Except.map, hideRecvRes, Option.map_none]
  case noHeaderReceived core dec =>
    cases payload
    case hdr chunk =>
      simp only [recvWith, recv, hideSt, PartyState.epoch, lt_self_iff_false, ↓reduceIte,
        CtSender.recvHeader, authAt_verifyHeader]
      cases P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) with
      | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt]
      | some ht => simp only; split_ifs <;> simp only [Except.map, hideRecvRes, Option.map_none,
          hideSt]
    all_goals simp only [recvWith, hideSt, recv, PartyState.epoch, lt_self_iff_false, ↓reduceIte,
        Except.map, hideRecvRes, Option.map_none]
  case ct1Sampled core enc dec =>
    cases payload
    case ekCt1Ack => exact absurd rfl h
    case ek chunk =>
      by_cases he : core.ep = e <;>
        (simp only [recvWith, recv, hideSt, he, ↓reduceIte, PartyState.epoch, lt_self_iff_false];
         cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
         | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, he, ↓reduceIte]
         | some vec =>
           simp only [CtSender.recvEk]
           split_ifs <;> simp only [Except.map, hideRecvRes, Option.map_none, hideSt, he,
               ↓reduceIte])
    all_goals
      by_cases he : core.ep = e <;>
        simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
            Except.map, hideRecvRes, Option.map_none]
  case ekReceivedCt1Sampled core enc =>
    cases payload
    case ct1Ack | ekCt1Ack => exact absurd rfl h
    all_goals
      by_cases he : core.ep = e <;>
        simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
            Except.map, hideRecvRes, Option.map_none]
  case ct1Acknowledged core dec =>
    cases payload
    case ek | ekCt1Ack => exact absurd rfl h
    all_goals
      by_cases he : core.ep = e <;>
        simp only [recvWith, hideSt, he, ↓reduceIte, recv, PartyState.epoch, lt_self_iff_false,
            Except.map, hideRecvRes, Option.map_none]

/-- At an epoch other than `e`, the receive of a vector chunk in the states `ct1Sampled` and
`ct1Acknowledged` gives, in the simulated instance, the hidden result of the honest instance. -/
private theorem ek_step_of_ne (core : CtSender.Ct1Sent P AuthState) (dec : P.decEk.D)
    (chunk : ℕ × P.Sym) (hee : core.ep ≠ e) :
    (match P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | some vec =>
          match CtSender.recvEk P core vec with
          | some core' => Except.ok
              ⟨core.ep - 1, none,
                completeCt2With (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
                  (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e).encaps2 core'⟩
          | none => Except.error Error.erroneousDataReceived
      | none => Except.ok ⟨core.ep - 1, none, .ct1Acknowledged core (P.decEk.addChunk dec chunk)⟩) =
    Except.map (hideRecvRes e d (P.kdfOK d.k e))
      (match P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => Except.ok
                ⟨core.ep - 1, none,
                  completeCt2With auth (pinOps (some kemMat.kg) (some kemMat.enc) e).encaps2 core'⟩
            | none => Except.error Error.erroneousDataReceived
        | none =>
            Except.ok ⟨core.ep - 1, none, .ct1Acknowledged core (P.decEk.addChunk dec chunk)⟩) := by
  cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
  | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, hee, ↓reduceIte]
  | some vec =>
    simp only [CtSender.recvEk]
    split_ifs with hv
    · simp only [completeCt2With, simOps, hee, ↓reduceIte, authAt_macCiphertext, Except.map,
        hideRecvRes, Option.map_none, hideSt, pinOps, Ops.real_encaps2]
    · rfl

/-- `isOverrideCell st msg` implies `msg.epoch = st.epoch`. -/
private theorem not_isOverrideCell_of_epoch_ne {st : PartyState P AuthState} {msg : Message P.Sym}
    (hne : msg.epoch ≠ st.epoch) : ¬ isOverrideCell st msg := by
  obtain ⟨me, payload⟩ := msg
  cases st <;> cases payload <;>
    simp only [isOverrideCell, PartyState.epoch, not_false_eq_true] at hne ⊢ <;>
    exact hne

/-- From a state `st` whose epoch is not `e`, the receive of the simulated instance from the
hidden state is the hidden result of the honest receive from `st`. -/
private theorem recvWith_sim_hide_of_ne (s : GameState P AuthState) (st : PartyState P AuthState)
    (hee : st.epoch ≠ e) (msg : Message P.Sym) :
    recvWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (idealOps (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e)
          (hideState e d (P.kdfOK d.k e) s))
        (hideSt e d st) msg =
      Except.map (hideRecvRes e d (P.kdfOK d.k e))
        (recvWith auth (idealOps (pinOps (some kemMat.kg) (some kemMat.enc) e) s) st msg) := by
  by_cases hme : msg.epoch = st.epoch
  swap
  · exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ st msg
      (not_isOverrideCell_of_epoch_ne hme)
  obtain ⟨me, payload⟩ := msg
  cases st
  case ekSentCt1Received core dec =>
    cases payload with
    | ct2 chunk =>
      simp only [PartyState.epoch] at hme hee; subst hme
      rw [hideSt_eq_of_ne e d (st := .ekSentCt1Received core dec) hee]
      simp only [recvWith, ↓reduceIte, idealOps, recvCt2With, hideState_keysAt,
        hideKeys_of_ne _ _ _ hee, authAt_update_of_ne _ _ _ _ hee, authAt_verifyCiphertext]
      cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, hee, ↓reduceIte]
      | some ct =>
        obtain ⟨c2, tag⟩ := ct; dsimp only
        cases s.keysAt (!generatorOf core.ep) core.ep with
        | none => rfl
        | some ik =>
          dsimp only
          split_ifs <;> simp only [Except.map, hideRecvRes, Option.map_some, hideKey, hee,
              ↓reduceIte, hideSt]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ct1Sampled core enc dec =>
    cases payload with
    | ekCt1Ack chunk =>
      simp only [PartyState.epoch] at hme hee; subst hme
      rw [hideSt_eq_of_ne e d (st := .ct1Sampled core enc dec) hee]
      dsimp only [recvWith, idealOps]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ek_step_of_ne auth e d kemMat core dec chunk hee
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ekReceivedCt1Sampled core enc =>
    cases payload with
    | ct1Ack | ekCt1Ack _ =>
      simp only [PartyState.epoch] at hme hee; subst hme
      rw [hideSt_eq_of_ne e d (st := .ekReceivedCt1Sampled core enc) hee]
      simp only [recvWith, ↓reduceIte, completeCt2With, idealOps, simOps, hee, authAt_macCiphertext,
          Except.map, pinOps, Ops.real_encaps2, hideRecvRes, Option.map_none, hideSt]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ct1Acknowledged core dec =>
    cases payload with
    | ek chunk | ekCt1Ack chunk =>
      simp only [PartyState.epoch] at hme hee; subst hme
      rw [hideSt_eq_of_ne e d (st := .ct1Acknowledged core dec) hee]
      dsimp only [recvWith, idealOps]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ek_step_of_ne auth e d kemMat core dec chunk hee
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  all_goals
    exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
        not_false_eq_true])

include hSound in
/-- Under the pinned invariant of `kemMat`, the simulated receive from the hidden state of `party`,
on a message recorded by its peer, is the hidden result of the honest receive from its state. -/
theorem recvWith_sim_hide {s : GameState P AuthState}
    (hs : PinnedInv auth (some kemMat.kg.1) (some kemMat.enc.1) e s) (party : Bool) {n : ℕ}
    {msg : Message P.Sym} {tsnd : ℕ} (hentry : s.messagesAt (!party) n = some (msg, tsnd)) :
    recvWith (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
        (idealOps (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e)
          (hideState e d (P.kdfOK d.k e) s))
        (hideSt e d (s.stateAt party)) msg =
      Except.map (hideRecvRes e d (P.kdfOK d.k e))
        (recvWith auth (idealOps (pinOps (some kemMat.kg) (some kemMat.enc) e) s)
          (s.stateAt party) msg) := by
  obtain ⟨⟨ik, T, hT, hpin⟩, hack⟩ := hs
  obtain ⟨st, hst⟩ : ∃ st, s.stateAt party = st := ⟨_, rfl⟩
  rw [hst]
  rcases eq_or_ne st.epoch e with hee | hee
  swap
  · exact recvWith_sim_hide_of_ne auth e d kemMat s st hee msg
  by_cases hme : msg.epoch = st.epoch
  swap
  · exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ st msg
      (not_isOverrideCell_of_epoch_ne hme)
  obtain ⟨me, payload⟩ := msg
  cases st
  case ekSentCt1Received core dec =>
    cases payload with
    | ct2 chunk =>
      simp only [PartyState.epoch] at hee hme; subst hee hme
      rw [show hideSt core.ep d (.ekSentCt1Received core dec) =
          .ekSentCt1Received { core with sk := d.sk } dec by simp only [hideSt, ↓reduceIte]]
      simp only [recvWith, ↓reduceIte, idealOps, recvCt2With,
        hideState_keysAt, hideKeys_self, authAt_update_self, authAt_verifyCiphertext]
      cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, ↓reduceIte]
      | some ct =>
        obtain ⟨c2, tag⟩ := ct; dsimp only
        cases hk : s.keysAt (!generatorOf core.ep) core.ep with
        | none => rfl
        | some ik =>
          have hik : ik = kemMat.epochKey core.ep :=
            PinnedInv.keys_eq auth ⟨⟨_, T, hT, hpin⟩, hack⟩ _ hk
          subst hik
          simp only [KEMMaterial.epochKey]
          split_ifs with hv <;> simp only [Option.map_some, hv, ↓reduceIte, Except.map, hideRecvRes,
              hideKey, hideSt, Bool.false_eq_true]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ct1Sampled core enc dec =>
    cases payload with
    | ekCt1Ack chunk =>
      simp only [PartyState.epoch] at hee hme; subst hee hme
      obtain ⟨hhdr, hes, pk, sk, hkp, hrcv⟩ :=
        PinnedInv.ct1Sampled_facts auth core.ep kemMat hT hpin party hst rfl
      rw [show hideSt core.ep d (.ct1Sampled core enc dec) =
          .ct1Sampled { core with encapsSt := d.es } enc dec by simp only [hideSt, ↓reduceIte]]
      simp only [recvWith, ↓reduceIte]
      cases hdec : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, ↓reduceIte]
      | some vec =>
        have hv := ek_decoded_eq auth hSound core.ep kemMat hT hpin party hentry
          (Or.inr rfl) hkp hrcv hdec
        subst hv
        have hvalid : P.det.validPK (P.det.toHeader kemMat.pk) (P.det.toVector kemMat.pk) = true :=
          (P.det.splitPK kemMat.pk).property
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader, hhdr, hvalid, ↓reduceIte,
            completeCt2With, idealOps, simOps, KEMMaterial.ct2, authAt_macCiphertext, Except.map,
            hes, pinOps, Ops.real_encaps2, hideRecvRes, Option.map_none, hideSt]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ekReceivedCt1Sampled core enc =>
    cases payload with
    | ct1Ack | ekCt1Ack _ =>
      simp only [PartyState.epoch] at hee hme; subst hee hme
      obtain ⟨hhdr, hvec, hes⟩ :=
        PinnedInv.ekReceived_facts auth core.ep kemMat hT hpin party hst rfl
      rw [show hideSt core.ep d (.ekReceivedCt1Sampled core enc) =
          .ekReceivedCt1Sampled { core with encapsSt := d.es } enc by simp only [hideSt,
              ↓reduceIte]]
      simp only [recvWith, ↓reduceIte, completeCt2With, idealOps, simOps, KEMMaterial.ct2, hhdr,
          hvec, authAt_macCiphertext, Except.map, pinOps, hes, Ops.real_encaps2, hideRecvRes,
          Option.map_none, hideSt]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  case ct1Acknowledged core dec =>
    cases payload with
    | ek chunk | ekCt1Ack chunk =>
      simp only [PartyState.epoch] at hee hme; subst hee hme
      obtain ⟨hhdr, hes, pk, sk, hkp, hrcv⟩ :=
        PinnedInv.ct1Acknowledged_facts auth core.ep kemMat hT hpin party hst rfl
      rw [show hideSt core.ep d (.ct1Acknowledged core dec) =
          .ct1Acknowledged { core with encapsSt := d.es } dec by simp only [hideSt, ↓reduceIte]]
      simp only [recvWith, ↓reduceIte]
      cases hdec : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => simp only [Except.map, hideRecvRes, Option.map_none, hideSt, ↓reduceIte]
      | some vec =>
        have hv := ek_decoded_eq auth hSound core.ep kemMat hT hpin party hentry
          (by first | exact .inl rfl | exact .inr rfl) hkp hrcv hdec
        subst hv
        have hvalid : P.det.validPK (P.det.toHeader kemMat.pk) (P.det.toVector kemMat.pk) = true :=
          (P.det.splitPK kemMat.pk).property
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader, hhdr, hvalid, ↓reduceIte,
            completeCt2With, idealOps, simOps, KEMMaterial.ct2, authAt_macCiphertext, Except.map,
            hes, pinOps, Ops.real_encaps2, hideRecvRes, Option.map_none, hideSt]
    | _ =>
      exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
          not_false_eq_true])
  all_goals
    exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ _ _ (by simp only [isOverrideCell,
        not_false_eq_true])

end Receive

end SPQR
