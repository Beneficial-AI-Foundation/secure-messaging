/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Ideal

/-!
# The honest and the simulated instance of an epoch

This module defines, for an epoch `e`, two instances of authenticated Braid over ideal operations
(`Auth.Basic`):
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
open RatchetedAuthenticator (authAt authAt_update_self authAt_update_of_ne
  authAt_verifyHeader authAt_verifyCiphertext)

namespace Braid.Auth.Proof

/-- The KEM material of one epoch: the outputs and the coins of a key generation and of a
first-stage encapsulation. -/
structure KEMMaterial (P : Config) where
  /-- The key pair and the coins of key generation. -/
  kg : (P.PK × P.SK) × P.irl.KeygenRand
  /-- The encapsulation state, the first ciphertext component, the KEM key, and the coins of
  first-stage encapsulation. -/
  enc : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand

namespace KEMMaterial

variable {P : Config} (kemMat : KEMMaterial P)

/-- The public key. -/
def pk : P.PK := kemMat.kg.1.1

/-- The secret key. -/
def sk : P.SK := kemMat.kg.1.2

/-- The encapsulation state. -/
def es : P.inc.St := kemMat.enc.1.1

/-- The first ciphertext component. -/
def ct1 : P.inc.C₁ := kemMat.enc.1.2.1

/-- The KEM key. -/
def key : P.K := kemMat.enc.1.2.2

/-- The second ciphertext component: the second-stage encapsulation from `es` on the header and
the vector of `pk`. -/
def ct2 : P.inc.C₂ :=
  P.hEnc2.encaps2Det kemMat.es (P.inc.toHeader kemMat.pk) (P.inc.toVector kemMat.pk)

/-- The epoch key that `P.kdfOK` derives from the KEM key at the epoch `e`. -/
def epochKey (e : ℕ) : P.EpochKey := P.kdfOK kemMat.key e

end KEMMaterial

/-- The dummy secrets of the simulated epoch. -/
structure Dummies (P : Config) where
  /-- The dummy decapsulation key. -/
  sk : P.SK
  /-- The dummy encapsulation state. -/
  es : P.inc.St
  /-- The dummy KEM key. -/
  k : P.K

variable {P : Config} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
  (hSound : P.DecodersSound)

/-! ### Sampling KEM material and dummies -/

/-- The sampler of the KEM material: key generation, then first-stage encapsulation. -/
def sampleMaterial : ProbComp (KEMMaterial P) := do
  let kg ← P.irl.keygenRleak
  let enc ← P.irl.encaps1Rleak (P.inc.toHeader kg.1.1)
  pure ⟨kg, enc⟩

/-- The two components of a possible KEM material are possible outputs of key generation with
coins, and of first-stage encapsulation with coins on the header of its public key. -/
theorem sampleMaterial_support (kemMat : KEMMaterial P)
    (hm : kemMat ∈ support sampleMaterial) :
    kemMat.kg ∈ support P.irl.keygenRleak ∧
      kemMat.enc ∈ support (P.irl.encaps1Rleak (P.inc.toHeader kemMat.pk)) := by
  simp only [sampleMaterial, mem_support_bind_iff, mem_support_pure_iff] at hm
  obtain ⟨kg, hkg, enc, henc, rfl⟩ := hm
  exact ⟨hkg, henc⟩

/-- The version of `sampleMaterial_support` for the operations without coins. -/
theorem sampleMaterial_ordinary_support (kemMat : KEMMaterial P)
    (hm : kemMat ∈ support sampleMaterial) :
    kemMat.kg.1 ∈ support P.kem.keygen ∧
      kemMat.enc.1 ∈ support (P.inc.encaps1 (P.inc.toHeader kemMat.pk)) := by
  obtain ⟨hkg, henc⟩ := sampleMaterial_support kemMat hm
  exact ⟨(opsPossible_real (P := P)).1 0 _ hkg,
    (opsPossible_real (P := P)).2.1 0 (P.inc.toHeader kemMat.pk) _ henc⟩

/-- A computation `f` on the values `pk`, `ct1`, `ct2`, and `key` of a sampled KEM material is `f`
on a public key from `keygen` and on the ciphertext and the key of an encapsulation under it. -/
theorem sampleMaterial_bind_challenge {α : Type}
    (f : P.PK → P.inc.C₁ → P.inc.C₂ → P.K → ProbComp α) :
    (do
      let kemMat ← sampleMaterial
      f kemMat.pk kemMat.ct1 kemMat.ct2 kemMat.key) =
    (do
      let (pk, _) ← P.kem.keygen
      let (c, k) ← P.kem.encaps pk
      f pk (P.inc.splitC c).1 (P.inc.splitC c).2 k) := by
  rw [← P.irl.keygen_fst]
  simp only [sampleMaterial, bind_assoc, pure_bind]
  refine bind_congr fun kg => ?_
  obtain ⟨⟨pk, sk⟩, r⟩ := kg
  simp only [KEMMaterial.pk]
  rw [P.inc.encaps_eq_stagedEncaps, KEMScheme.IncrementalStructure.stagedEncaps,
    ← P.irl.encaps1_fst]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun enc => ?_
  obtain ⟨⟨es, c1, k⟩, r'⟩ := enc
  rw [P.hEnc2.encaps2_eq]
  simp only [pure_bind, KEMMaterial.ct1, KEMMaterial.ct2, KEMMaterial.key,
    KEMMaterial.es, KEMMaterial.pk]
  erw [P.inc.splitC.apply_symm_apply]

/-- The sampler of the dummy secrets, from a fresh key pair and a first-stage encapsulation. -/
def sampleDummies : ProbComp (Dummies P) := do
  let (pk, sk) ← P.kem.keygen
  let (es, _, k) ← P.inc.encaps1 (P.inc.toHeader pk)
  pure ⟨sk, es, k⟩

/-! ### Pinned operations and the pinned invariant -/

/-- The pinned operations: those of Braid, except that at the epoch `e` key generation returns
`kg?` and first-stage encapsulation returns `enc?`, when these are given. -/
def pinOps (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
    (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (e : ℕ) : Ops P :=
  { Ops.real P with
    keygenRleak t := if t = e then kg?.elim P.irl.keygenRleak pure else P.irl.keygenRleak
    encaps1Rleak t hdr :=
      if t = e then enc?.elim (P.irl.encaps1Rleak hdr) pure else P.irl.encaps1Rleak hdr }

section PinOps

variable (kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand))
  (enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)) (e : ℕ)

/-- Pinning neither sample gives `Ops.real P`. -/
theorem pinOps_none_none : pinOps none none e = Ops.real P := by
  dsimp only [pinOps, Ops.real, Option.elim]
  simp only [ite_self]

/-- At the epoch `e`, the key generation of `pinOps kg? enc? e` returns `kg` if `kg? = some kg`,
and is that of `P` otherwise. -/
@[simp] theorem pinOps_keygenRleak_self :
    (pinOps kg? enc? e).keygenRleak e = kg?.elim P.irl.keygenRleak pure :=
  ite_eq_left rfl

/-- At an epoch `t ≠ e`, the key generation of `pinOps kg? enc? e` is that of `P`. -/
theorem pinOps_keygenRleak_of_ne {t : ℕ} (h : t ≠ e) :
    (pinOps kg? enc? e).keygenRleak t = P.irl.keygenRleak :=
  ite_eq_right h

/-- The version of `pinOps_keygenRleak_self` for first-stage encapsulation and `enc?`. -/
@[simp] theorem pinOps_encaps1Rleak_self (hdr : P.inc.PKheader) :
    (pinOps kg? enc? e).encaps1Rleak e hdr = enc?.elim (P.irl.encaps1Rleak hdr) pure :=
  ite_eq_left rfl

/-- The version of `pinOps_keygenRleak_of_ne` for first-stage encapsulation. -/
theorem pinOps_encaps1Rleak_of_ne {t : ℕ} (h : t ≠ e) (hdr : P.inc.PKheader) :
    (pinOps kg? enc? e).encaps1Rleak t hdr = P.irl.encaps1Rleak hdr :=
  ite_eq_right h

/-- The pinned instance at the game state `s`: Braid over the ideal operations of
`pinOps kg? enc? e`. -/
abbrev pinnedSchemeOf (s : GameState P AuthState) :=
  schemeWith auth (idealOps (pinOps kg? enc? e) s) sampleInitKey

/-- The honest instance of `kemMat` at the game state `s`: the pinned instance of its samples. -/
abbrev honestSchemeOf (kemMat : KEMMaterial P) (s : GameState P AuthState) :=
  pinnedSchemeOf auth sampleInitKey (some kemMat.kg) (some kemMat.enc) e s

/-- A send from `keysUnsampled` at the epoch `e`, with key generation pinned to `kg`, leads to the
state `keysSampled` that stores the key pair of `kg`. -/
private theorem sendWith_pinOps_keysUnsampled (kg : (P.PK × P.SK) × P.irl.KeygenRand)
    {t : ℕ} (a : AuthState) (he : t = e) {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth (pinOps (some kg) enc? e) (.keysUnsampled t a))) :
    r.state = .keysSampled t a kg.1.2 (P.inc.toVector kg.1.1)
      (EncoderState.init P.ecpHdr
        (P.inc.toHeader kg.1.1, auth.macHeader a t (P.inc.toHeader kg.1.1))).nextChunk.2 := by
  subst he
  simp only [sendWith, sendRleakWith, pinOps_keygenRleak_self, Option.elim, pure_bind,
    support_map, Set.mem_image, mem_support_pure_iff] at hr
  obtain ⟨x, rfl, rfl⟩ := hr
  rfl

/-- A send from `headerReceived` at the epoch `e`, with first-stage encapsulation pinned to `enc`,
leads to `ct1Sampled` with the samples of `enc` and outputs the epoch key of its KEM key. -/
private theorem sendWith_pinOps_headerReceived
    (enc : (P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)
    {t : ℕ} (a : AuthState) (hdr : P.inc.PKheader) (dec : P.decEk.D)
    (he : t = e) {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth (pinOps kg? (some enc) e) (.headerReceived t a hdr dec))) :
    r.state = .ct1Sampled t (auth.update a t (P.kdfOK enc.1.2.2 t)) hdr enc.1.1 enc.1.2.1
        (EncoderState.init P.ecpCt1 enc.1.2.1).nextChunk.2 dec ∧
      r.outputKey = some (t, P.kdfOK enc.1.2.2 t) := by
  subst he
  simp only [sendWith, sendRleakWith, pinOps_encaps1Rleak_self, Option.elim, pure_bind,
    support_map, Set.mem_image, mem_support_pure_iff] at hr
  obtain ⟨x, rfl, rfl⟩ := hr
  exact ⟨rfl, rfl⟩

end PinOps

/-- The transcript `T` agrees with the pinned samples `kg?` and `enc?` at the epoch `e`, where
public keys are compared by header and vector, and KEM keys by their epoch key at `e`. -/
def PinnedTranscript (kg? : Option (P.PK × P.SK)) (enc? : Option (P.inc.St × P.inc.C₁ × P.K))
    (e : ℕ) (T : ℕ → Braid.EpochTranscript P.toParameters) : Prop :=
  (∀ pk₀ sk₀, kg? = some (pk₀, sk₀) → ∀ pk sk, (T e).keypair = some (pk, sk) →
    sk = sk₀ ∧ P.inc.toHeader pk = P.inc.toHeader pk₀ ∧ P.inc.toVector pk = P.inc.toVector pk₀) ∧
  (∀ es₀ ct1₀ k₀, enc? = some (es₀, ct1₀, k₀) → ∀ es ct1 k, (T e).encaps1 = some (es, ct1, k) →
    es = es₀ ∧ ct1 = ct1₀ ∧ P.kdfOK k e = P.kdfOK k₀ e)

/-- The pinned invariant: the game state `s` is sample-consistent for a transcript that agrees
with `kg?` and `enc?` at the epoch `e` (`PinnedTranscript`). -/
def PinnedInv (kg? : Option (P.PK × P.SK)) (enc? : Option (P.inc.St × P.inc.C₁ × P.K)) (e : ℕ)
    (s : GameState P AuthState) : Prop :=
  ∃ (ik : InitKey) (T : ℕ → Braid.EpochTranscript P.toParameters),
    Braid.TranscriptInv auth (fun _ _ _ _ _ _ => True) ik T s ∧
      PinnedTranscript kg? enc? e T

section PinnedInv

variable {kg? : Option ((P.PK × P.SK) × P.irl.KeygenRand)}
  {enc? : Option ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)} {e : ℕ}

/-- The empty transcript satisfies `PinnedTranscript`. -/
private theorem pinnedTranscript_empty (kg? : Option (P.PK × P.SK))
    (enc? : Option (P.inc.St × P.inc.C₁ × P.K)) (e : ℕ) :
    PinnedTranscript kg? enc? e (fun _ => { keypair := none, encaps1 := none }) := by
  simp [PinnedTranscript]

/-- The initial game state satisfies `PinnedInv`. -/
theorem pinnedInv_initState (kg? : Option (P.PK × P.SK))
    (enc? : Option (P.inc.St × P.inc.C₁ × P.K)) (e : ℕ) (ik : InitKey) :
    PinnedInv auth kg? enc? e (initState auth ik) :=
  ⟨ik, _, Braid.transcriptInv_initGameState auth ik, pinnedTranscript_empty kg? enc? e⟩

/-- `PinnedInv` does not depend on the sets `exposed` and `challenged`. -/
theorem PinnedInv.with_bookkeeping {kg? : Option (P.PK × P.SK)}
    {enc? : Option (P.inc.St × P.inc.C₁ × P.K)} {e : ℕ} {s : GameState P AuthState}
    (h : PinnedInv auth kg? enc? e s) (exposed challenged : Finset ℕ) :
    PinnedInv auth kg? enc? e { s with exposed := exposed, challenged := challenged } :=
  let ⟨ik, T, hT, hpin⟩ := h
  ⟨ik, T, hT.setFlags exposed challenged, hpin⟩

/-- Under `PinnedInv` with `enc? = some (es₀, ct1₀, k₀)`, every key recorded at `e` is
`P.kdfOK k₀ e`. -/
theorem PinnedInv.keys_eq {kg? : Option (P.PK × P.SK)} {es₀ : P.inc.St} {ct1₀ : P.inc.C₁}
    {k₀ : P.K} {e : ℕ} {s : GameState P AuthState}
    (h : PinnedInv auth kg? (some (es₀, ct1₀, k₀)) e s) (party : Bool) {k : P.EpochKey}
    (hk : s.keysAt party e = some k) : k = P.kdfOK k₀ e := by
  obtain ⟨ik, T, hT, -, hpin⟩ := h
  have hkeys := hT.keys party e
  have hk' : (if party then s.keyA else s.keyB) e = some k := by
    cases party <;> exact hk
  rw [hk'] at hkeys
  by_cases hb : 0 < e ∧ e ≤ (if party then s.stA else s.stB).completedEpoch
  · rw [ite_eq_left hb] at hkeys
    obtain ⟨⟨es, ct1, key⟩, hc, hkey⟩ := Option.map_eq_some_iff.mp hkeys.symm
    obtain ⟨-, -, hkdf⟩ := hpin es₀ ct1₀ k₀ rfl es ct1 key hc
    dsimp only at hkey
    rw [← hkey, hkdf]
  · rw [ite_eq_right hb] at hkeys
    cases hkeys

/-- Under `PinnedInv` with `kg? = some (pk₀, sk₀)`, a party in the state `headerReceived` at the
epoch `e` stores the header of `pk₀`. -/
theorem PinnedInv.hdr_eq {pk₀ : P.PK} {sk₀ : P.SK} {enc? : Option (P.inc.St × P.inc.C₁ × P.K)}
    {e : ℕ} {s : GameState P AuthState} (h : PinnedInv auth (some (pk₀, sk₀)) enc? e s)
    (party : Bool) {t : ℕ} {a : AuthState} {hdr : P.inc.PKheader} {dec : P.decEk.D}
    (hst : s.stateAt party = .headerReceived t a hdr dec) (he : t = e) :
    hdr = P.inc.toHeader pk₀ := by
  obtain ⟨ik, T, hT, hpin, -⟩ := h
  have hL := hT.local auth party
  rw [hst] at hL
  simp only [Braid.LocalPayloadInv] at hL
  obtain ⟨-, -, pk, sk, hkp, hhdr, -⟩ := hL
  rw [he] at hkp
  obtain ⟨-, hh, -⟩ := hpin pk₀ sk₀ rfl pk sk hkp
  exact hhdr.trans hh

/-- Under `PinnedInv`, `pinOps kg? enc? e` is possible at the state of each party, if the pinned
samples are possible and `enc?` is pinned only together with `kg?`. -/
theorem pinOps_possibleAt
    (hkg : ∀ kg, kg? = some kg → kg.1 ∈ support P.kem.keygen)
    (henc : ∀ kg enc, kg? = some kg → enc? = some enc →
      enc.1 ∈ support (P.inc.encaps1 (P.inc.toHeader kg.1.1)))
    (hstage : ∀ enc, enc? = some enc → ∃ kg, kg? = some kg)
    {s : GameState P AuthState} (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s)
    (party : Bool) : OpsPossibleAt (pinOps kg? enc? e) (s.stateAt party) := by
  cases hst : s.stateAt party
  case keysUnsampled t a =>
    intro out hout
    by_cases hee : t = e
    · rw [hee, pinOps_keygenRleak_self] at hout
      cases hkgq : kg? with
      | none =>
        rw [hkgq] at hout
        simp only [Option.elim] at hout
        rw [← P.irl.keygen_fst]
        exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, by simp⟩
      | some kg =>
        rw [hkgq] at hout
        simp only [Option.elim, mem_support_pure_iff] at hout
        subst hout
        exact hkg _ hkgq
    · rw [pinOps_keygenRleak_of_ne _ _ _ hee] at hout
      rw [← P.irl.keygen_fst]
      exact (mem_support_bind_iff _ _ _).mpr ⟨out, hout, by simp⟩
  case headerReceived t a hdr dec =>
    intro out hout
    by_cases hee : t = e
    · rw [hee, pinOps_encaps1Rleak_self] at hout
      cases hencq : enc? with
      | none =>
        rw [hencq] at hout
        simp only [Option.elim] at hout
        exact (opsPossible_real (P := P)).2.1 t hdr out hout
      | some enc =>
        rw [hencq] at hout
        simp only [Option.elim, mem_support_pure_iff] at hout
        subst hout
        obtain ⟨⟨⟨pk₀, sk₀⟩, rkg⟩, hkgq⟩ := hstage _ hencq
        rw [hkgq, Option.map_some] at hs
        rw [PinnedInv.hdr_eq auth hs party hst hee]
        exact henc _ _ hkgq hencq
    · rw [pinOps_encaps1Rleak_of_ne _ _ _ hee] at hout
      exact (opsPossible_real (P := P)).2.1 t hdr out hout
  all_goals trivial

variable [DecidableEq P.EpochKey]

/-- A send of `party` through `sendWith auth (pinOps kg? enc? e)` preserves `PinnedInv` if the
pinned operations are possible at the state of `party`. -/
theorem pinnedInv_sendUpdate {s : GameState P AuthState} (party : Bool)
    (hposs : OpsPossibleAt (pinOps kg? enc? e) (s.stateAt party))
    (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s)
    {r : SendResult P.toParameters AuthState}
    (hr : r ∈ support (sendWith auth (pinOps kg? enc? e) (s.stateAt party))) :
    PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e (sendUpdate s party r) := by
  classical
  obtain ⟨ik, T, hT, hpin⟩ := hs
  have hedge : Braid.SendEdge auth (s.stateAt party) r :=
    (Braid.mem_support_send_iff auth).mp (sendWith_mem_support_send auth hposs hr)
  have hCP := Braid.controlInv_statePairInv_sendUpdate auth ⟨hT.control, hT.statePair⟩ party hedge
  have hc := Braid.sendUpdate_correct_of_transcriptInv auth hT party hedge
  have heq := Braid.sendUpdate_eq_successor_of_correct s party r hT.correct hc
  rw [heq] at hCP ⊢
  refine ⟨ik, ?_⟩
  cases hst : s.stateAt party with
  | keysUnsampled t a =>
    rw [hst] at hedge
    generalize hrb : r = rb at hedge hCP
    obtain ⟨_, _, pk, sk, -⟩ := hedge
    have hT' := Braid.send_keysUnsampled_transcript auth hT party hst pk sk hCP
    have hstate := congrArg Braid.SendResult.state hrb
    refine ⟨_, hT', fun pk₀ sk₀ hkg pk' sk' hkp => ?_, fun es₀ ct1₀ k₀ henc es ct1 k hc' => ?_⟩
    · by_cases hee : t = e
      · subst hee
        rw [Function.update_self] at hkp
        simp only [Option.some.injEq, Prod.mk.injEq] at hkp
        obtain ⟨rfl, rfl⟩ := hkp
        obtain ⟨kg, rfl⟩ : ∃ kg, kg? = some kg := by
          cases hkgq : kg? with
          | none => rw [hkgq] at hkg; simp at hkg
          | some kg => exact ⟨kg, rfl⟩
        simp only [Option.map_some, Option.some.injEq] at hkg
        rw [hst] at hr
        have hr' := sendWith_pinOps_keysUnsampled auth enc? t kg a rfl hr
        simp only [hkg] at hr'
        rw [hr'] at hstate
        obtain ⟨-, -, hsk, hvec, henc⟩ := Braid.State.keysSampled.inj hstate
        refine ⟨hsk.symm, ?_, hvec.symm⟩
        exact (congrArg
          (fun st : EncoderState (P.inc.PKheader × P.Mac) P.Sym => st.payload.1) henc).symm
      · rw [Function.update_of_ne (Ne.symm hee)] at hkp
        exact hpin.1 pk₀ sk₀ hkg pk' sk' hkp
    · have hc'' : (T e).encaps1 = some (es, ct1, k) := by
        by_cases hee : t = e
        · rw [hee, Function.update_self] at hc'; exact hc'
        · rw [Function.update_of_ne (Ne.symm hee)] at hc'; exact hc'
      exact hpin.2 es₀ ct1₀ k₀ henc es ct1 k hc''
  | headerReceived t a hdr dec =>
    rw [hst] at hedge
    generalize hrb : r = rb at hedge hCP
    cases hedge
    rename_i es ct1 key _
    have hT' := Braid.send_headerReceived_transcript auth hT party hst es ct1 key hCP
    have hstate := congrArg Braid.SendResult.state hrb
    have hout := congrArg Braid.SendResult.outputKey hrb
    refine ⟨_, hT', fun pk₀ sk₀ hkg pk' sk' hkp => ?_, fun es₀ ct1₀ k₀ henc es' ct1' k' hc' => ?_⟩
    · have hkp' : (T e).keypair = some (pk', sk') := by
        by_cases hee : t = e
        · rw [hee, Function.update_self] at hkp; exact hkp
        · rw [Function.update_of_ne (Ne.symm hee)] at hkp; exact hkp
      exact hpin.1 pk₀ sk₀ hkg pk' sk' hkp'
    · by_cases hee : t = e
      · subst hee
        rw [Function.update_self] at hc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hc'
        obtain ⟨rfl, rfl, rfl⟩ := hc'
        obtain ⟨enc, rfl⟩ : ∃ enc, enc? = some enc := by
          cases hencq : enc? with
          | none => rw [hencq] at henc; simp at henc
          | some enc => exact ⟨enc, rfl⟩
        simp only [Option.map_some, Option.some.injEq] at henc
        rw [hst] at hr
        obtain ⟨hr', hout'⟩ := sendWith_pinOps_headerReceived auth kg? t enc a hdr dec rfl hr
        simp only [henc] at hr' hout'
        rw [hr'] at hstate
        obtain ⟨-, -, -, hes, hct1, -, -⟩ := Braid.State.ct1Sampled.inj hstate
        rw [hout'] at hout
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hout
        exact ⟨hes.symm, hct1.symm, hout.symm⟩
      · rw [Function.update_of_ne (Ne.symm hee)] at hc'
        exact hpin.2 es₀ ct1₀ k₀ henc es' ct1' k' hc'
  | _ =>
    refine ⟨T, Braid.send_existing_transcript auth hT party hedge ?_ hCP, hpin⟩
    simp only [hst, State.SendsNoSample]

include hSound in
/-- A successful receive by `party` of a message recorded by its peer, through
`recvWith auth (idealOps (pinOps kg? enc? e) s)`, preserves `PinnedInv`. -/
theorem pinnedInv_recvUpdate {s : GameState P AuthState}
    (hs : PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e s) (party : Bool) {n : ℕ}
    {msg : Message P.Sym} {tsnd : ℕ} (hentry : s.messagesAt (!party) n = some (msg, tsnd))
    {r : RecvResult P.toParameters AuthState}
    (hr : recvWith auth (idealOps (pinOps kg? enc? e) s) (s.stateAt party) msg = .ok r) :
    PinnedInv auth (kg?.map Prod.fst) (enc?.map Prod.fst) e
      (recvUpdate s party tsnd r (msg.epoch - 1)) := by
  obtain ⟨ik, T, hT, hpin⟩ := hs
  obtain ⟨hT', -⟩ := transcriptInv_recvUpdate_ideal auth hSound (ops := pinOps kg? enc? e)
    (fun _ => rfl) hT party hentry hr
  exact ⟨ik, T, hT', hpin⟩

include hSound in
/-- The correctness queries of the pinned instance preserve `PinnedInv`, provided that the pinned
samples are possible and that `enc?` is pinned only together with `kg?`. -/
theorem pinnedCorrectness_preserves_at
    (hkg : ∀ kg, kg? = some kg → kg.1 ∈ support P.kem.keygen)
    (henc : ∀ kg enc, kg? = some kg → enc? = some enc →
      enc.1 ∈ support (P.inc.encaps1 (P.inc.toHeader kg.1.1)))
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
        (ops := pinOps kg? enc? e) (fun _ => rfl) hs.choose_spec.choose_spec.1 party hentry
      exact ⟨r, hr, pinnedInv_recvUpdate auth hSound hs party hentry hr⟩)
    t res hres

end PinnedInv

/-! ### Simulated operations and the hiding map -/

/-- The simulated operations: at the epoch `e`, they return the public values `pk`, `ct1`, and
`ct2` with the dummy secrets `d`, and at every other epoch they are the operations of Braid. -/
def simOps (pk : P.PK) (ct1 : P.inc.C₁) (ct2 : P.inc.C₂) (d : Dummies P) (e : ℕ) : Ops P where
  keygenRleak t :=
    if t = e then (fun z => ((pk, d.sk), z.2)) <$> P.irl.keygenRleak
    else P.irl.keygenRleak
  encaps1Rleak t hdr :=
    if t = e then (fun z => ((d.es, ct1, d.k), z.2)) <$> P.irl.encaps1Rleak hdr
    else P.irl.encaps1Rleak hdr
  encaps2 t es hdr vec := if t = e then ct2 else P.hEnc2.encaps2Det es hdr vec
  completeKey t sk c1 c2 :=
    (P.hDet.decapsDet sk (P.inc.splitC.symm (c1, c2))).map (fun k => P.kdfOK k t)

/-- The hiding map on party states: it replaces the decapsulation key or the encapsulation state
stored in a state of the epoch `e` by that of `d`. -/
def hideSt (e : ℕ) (d : Dummies P) : PartyState P AuthState → PartyState P AuthState
  | .keysSampled t a sk vec enc =>
      .keysSampled t a (if t = e then d.sk else sk) vec enc
  | .headerSent t a sk dec enc =>
      .headerSent t a (if t = e then d.sk else sk) dec enc
  | .ct1Received t a sk ct1 enc =>
      .ct1Received t a (if t = e then d.sk else sk) ct1 enc
  | .ekSentCt1Received t a sk ct1 dec =>
      .ekSentCt1Received t a (if t = e then d.sk else sk) ct1 dec
  | .ct1Sampled t a hdr es ct1 enc dec =>
      .ct1Sampled t a hdr (if t = e then d.es else es) ct1 enc dec
  | .ekReceivedCt1Sampled t a es ct1 hdr vec enc =>
      .ekReceivedCt1Sampled t a (if t = e then d.es else es) ct1 hdr vec enc
  | .ct1Acknowledged t a hdr es ct1 dec =>
      .ct1Acknowledged t a hdr (if t = e then d.es else es) ct1 dec
  | st => st

/-- The hiding map on key tables: it replaces a key recorded at `e` by `τ`. -/
def hideKeys (e : ℕ) (τ : P.EpochKey) (keys : ℕ → Option P.EpochKey) : ℕ → Option P.EpochKey :=
  fun t => if t = e then (keys t).map (fun _ => τ) else keys t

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

/-- The hiding map on a key `p.2` output at the epoch `p.1`, which becomes `τ` if `p.1 = e`. -/
def hideKey (e : ℕ) (τ : P.EpochKey) (p : ℕ × P.EpochKey) : ℕ × P.EpochKey :=
  (p.1, if p.1 = e then τ else p.2)

/-- The hiding map on send results, which hides the new state and the output key. -/
def hideSendRes (e : ℕ) (d : Dummies P) (τ : P.EpochKey)
    (r : SendResult P.toParameters AuthState) : SendResult P.toParameters AuthState :=
  ⟨r.msg, r.sendingEpoch, r.outputKey.map (hideKey e τ), hideSt e d r.state⟩

/-- The version of `hideSendRes` for receive results. -/
def hideRecvRes (e : ℕ) (d : Dummies P) (τ : P.EpochKey)
    (r : RecvResult P.toParameters AuthState) : RecvResult P.toParameters AuthState :=
  ⟨r.receivingEpoch, r.outputKey.map (hideKey e τ), hideSt e d r.state⟩

variable (e : ℕ) (d : Dummies P) (τ : P.EpochKey)

/-- `hideSt` preserves the epoch. -/
theorem hideSt_epoch (st : PartyState P AuthState) : (hideSt e d st).epoch = st.epoch := by
  cases st <;> rfl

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
  cases st <;> simp only [hideSt, State.epoch] at h ⊢ <;> simp [h]

/-- `hideSt e d` fixes every state that holds no secret. -/
theorem hideSt_eq_self_of_not_holdsSecret {st : PartyState P AuthState}
    (h : st.holdsSecret = false) : hideSt e d st = st := by
  cases st <;> first
    | rfl
    | simp [State.holdsSecret] at h

/-- `hideKeys` preserves `isSome`. -/
@[simp] theorem hideKeys_isSome (keys : ℕ → Option P.EpochKey) (t : ℕ) :
    (hideKeys e τ keys t).isSome = (keys t).isSome := by
  unfold hideKeys; split_ifs <;> simp

/-- `hideKeys` preserves `isNone`. -/
@[simp] theorem hideKeys_isNone (keys : ℕ → Option P.EpochKey) (t : ℕ) :
    (hideKeys e τ keys t).isNone = (keys t).isNone := by
  unfold hideKeys; split_ifs <;> simp

/-- `hideKeys e τ` keeps the entry of every epoch `t ≠ e`. -/
theorem hideKeys_of_ne (keys : ℕ → Option P.EpochKey) {t : ℕ} (h : t ≠ e) :
    hideKeys e τ keys t = keys t := by
  simp [hideKeys, h]

/-- `hideKeys e τ` replaces a key recorded at `e` by `τ`. -/
@[simp] theorem hideKeys_self (keys : ℕ → Option P.EpochKey) :
    hideKeys e τ keys e = (keys e).map (fun _ => τ) := by
  simp [hideKeys]

/-- Hiding commutes with recording a key `k` at the epoch `t`: the hidden table records `τ` if
`t = e`, and `k` otherwise. -/
theorem hideKeys_update (keys : ℕ → Option P.EpochKey) (t : ℕ) (k : P.EpochKey) :
    hideKeys e τ (Function.update keys t (some k)) =
      Function.update (hideKeys e τ keys) t (some (if t = e then τ else k)) := by
  funext u
  by_cases hu : u = t
  · subst hu
    simp only [hideKeys, Function.update_self, Option.map_some]
    split_ifs <;> rfl
  · simp [hideKeys, Function.update_of_ne hu]

/-- `hideKeys` preserves `knownPrefix`. -/
@[simp] theorem knownPrefix_hideKeys (keys : ℕ → Option P.EpochKey) (n : ℕ) :
    SCKAScheme.knownPrefix (hideKeys e τ keys) n = SCKAScheme.knownPrefix keys n := by
  simp [SCKAScheme.knownPrefix]

/-- `hideKeys` fixes the empty key table. -/
private theorem hideKeys_none : hideKeys e τ (fun _ => none) = fun _ => none := by
  funext t; simp [hideKeys]

/-- `hideState` fixes the initial game state. -/
theorem hideState_initState (ik : InitKey) :
    hideState e d τ (initState auth ik) = initState auth ik := by
  simp [hideState, initState, SCKAScheme.initGameState, Braid.initA, Braid.initB, hideSt,
    hideKeys_none]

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
  case keysUnsampled t a =>
    by_cases h : t = e
    · subst h
      simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, Option.elim, ↓reduceIte,
        KEMMaterial.pk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine (OracleComp.EvalDistEq.bind_const_of_support P.irl.keygenRleak
        (fun _ _ => rfl)).trans (ToVCVio.evalDistEq_of_eq ?_)
      simp [hideSendRes, hideSt]
    · simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, h, ↓reduceIte,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine ToVCVio.evalDistEq_of_eq (bind_congr fun z => ?_)
      simp [hideSendRes, hideSt, h]
  case headerReceived t a hdr dec =>
    by_cases h : t = e
    · subst h
      simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, Option.elim, ↓reduceIte,
        KEMMaterial.ct1, KEMMaterial.epochKey, KEMMaterial.key, map_eq_bind_pure_comp, bind_assoc,
        pure_bind, Function.comp_def, authAt_update_self]
      refine (OracleComp.EvalDistEq.bind_const_of_support (P.irl.encaps1Rleak hdr)
        (fun _ _ => rfl)).trans (ToVCVio.evalDistEq_of_eq ?_)
      simp [hideSendRes, hideSt, hideKey]
    · simp only [sendWith, sendRleakWith, hideSt, simOps, pinOps, h, ↓reduceIte,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        authAt_update_of_ne auth e _ _ h]
      refine ToVCVio.evalDistEq_of_eq (bind_congr fun z => ?_)
      simp [hideSendRes, hideSt, hideKey, h]
  all_goals
    refine ToVCVio.evalDistEq_of_eq ?_
    simp only [sendWith, sendRleakWith, Braid.send, hideSt, hideSendRes, map_pure]
    first | (split_ifs <;> simp [*]) | simp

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
  case keysUnsampled t a =>
    have hne : t ≠ e := fun hee => h ⟨rfl, hee⟩
    simp only [sendRleakWith, hideSt, simOps, pinOps, hne, ↓reduceIte, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun z => ?_
    simp [hideSendRes, hideSt, hne]
  case headerReceived t a hdr dec =>
    have hne : t ≠ e := fun hee => h ⟨rfl, hee⟩
    simp only [sendRleakWith, hideSt, simOps, pinOps, hne, ↓reduceIte, map_eq_bind_pure_comp,
      Function.comp_def, authAt_update_of_ne auth e _ _ hne, bind_assoc, pure_bind]
    refine bind_congr fun z => ?_
    simp [hideSendRes, hideSt, hideKey, hne]
  all_goals
    simp only [sendRleakWith, Braid.send, hideSt, hideSendRes, map_pure, Prod.map]
    first | (split_ifs <;> simp [*]) | simp

end Sends

/-- The simulated instance at the game state `s`: Braid over the ideal operations of
`simOps pk ct1 ct2 d e`, with the authenticator `authAt auth e upd`. -/
abbrev simSchemeOf (pk : P.PK) (ct1 : P.inc.C₁) (ct2 : P.inc.C₂)
    (upd : AuthState → AuthState) (s : GameState P AuthState) :=
  schemeWith (authAt auth e upd) (idealOps (simOps pk ct1 ct2 d e) s) sampleInitKey

/-! ### Hiding commutes with receives -/

variable (kemMat : KEMMaterial P)

section Facts

variable {ik : InitKey} {T : ℕ → Braid.EpochTranscript P.toParameters} {s : GameState P AuthState}
  {D : ℕ → P.PK → P.SK → P.inc.St → P.inc.C₁ → P.K → Prop}
  (hT : Braid.TranscriptInv auth D ik T s)
  (hpin : PinnedTranscript (some kemMat.kg.1) (some kemMat.enc.1) e T)

include hT hpin

include hSound in
/-- If the vector decoder completes on an `ekCt1Ack` chunk that the peer recorded at the epoch `e`,
the decoded vector is that of `kemMat.pk`. -/
private theorem ek_decoded_eq (party : Bool)
    {n tsnd : ℕ} {chunk : ℕ × P.Sym}
    (hentry : s.messagesAt (!party) n = some (⟨e, .ekCt1Ack, some chunk⟩, tsnd))
    {pk : P.PK} {sk : P.SK} (hkp : (T e).keypair = some (pk, sk))
    {dec : P.decEk.D} (hrcv : P.decEk.Received P.ecpEk (P.inc.toVector pk) dec)
    {vec : P.inc.PKvector} (hv : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = some vec) :
    vec = P.inc.toVector kemMat.pk := by
  have hPayload := hT.messages (!party) n _ tsnd hentry
  simp only [Braid.MessagePayloadInv, Option.some.injEq] at hPayload
  obtain ⟨pk', sk', i, hkp', hch⟩ := hPayload
  obtain ⟨rfl, -⟩ : pk = pk' ∧ sk = sk' := by simpa using hkp.symm.trans hkp'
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
private theorem PinnedInv.ct1Sampled_facts (party : Bool)
    {t : ℕ} {a : AuthState} {hdr : P.inc.PKheader} {es : P.inc.St} {ct1 : P.inc.C₁}
    {enc : EncoderState P.inc.C₁ P.Sym} {dec : P.decEk.D}
    (hst : s.stateAt party = .ct1Sampled t a hdr es ct1 enc dec) (he : t = e) :
    hdr = P.inc.toHeader kemMat.pk ∧ es = kemMat.es ∧
      ∃ pk sk, (T e).keypair = some (pk, sk) ∧
        P.decEk.Received P.ecpEk (P.inc.toVector pk) dec := by
  have hL := hT.local auth party
  rw [hst] at hL
  simp only [Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, -, hrcv⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, -⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hes, pk, sk, hkp, hrcv⟩

/-- A party in the state `ekReceivedCt1Sampled` at the epoch `e` stores the header and the vector
of `kemMat.pk` and the encapsulation state `kemMat.es`. -/
private theorem PinnedInv.ekReceived_facts (party : Bool)
    {t : ℕ} {a : AuthState} {es : P.inc.St} {ct1 : P.inc.C₁} {hdr : P.inc.PKheader}
    {vec : P.inc.PKvector} {enc : EncoderState P.inc.C₁ P.Sym}
    (hst : s.stateAt party = .ekReceivedCt1Sampled t a es ct1 hdr vec enc) (he : t = e) :
    hdr = P.inc.toHeader kemMat.pk ∧ vec = P.inc.toVector kemMat.pk ∧ es = kemMat.es := by
  have hL := hT.local auth party
  rw [hst] at hL
  simp only [Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, hvec, -⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, hv⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hvec.trans hv, hes⟩

/-- The version of `PinnedInv.ct1Sampled_facts` for the state `ct1Acknowledged`. -/
private theorem PinnedInv.ct1Acknowledged_facts (party : Bool)
    {t : ℕ} {a : AuthState} {hdr : P.inc.PKheader} {es : P.inc.St} {ct1 : P.inc.C₁}
    {dec : P.decEk.D}
    (hst : s.stateAt party = .ct1Acknowledged t a hdr es ct1 dec) (he : t = e) :
    hdr = P.inc.toHeader kemMat.pk ∧ es = kemMat.es ∧
      ∃ pk sk, (T e).keypair = some (pk, sk) ∧
        P.decEk.Received P.ecpEk (P.inc.toVector pk) dec := by
  have hL := hT.local auth party
  rw [hst] at hL
  simp only [Braid.LocalPayloadInv] at hL
  obtain ⟨-, pk, sk, key, hkp, hc, hhdr, hrcv⟩ := hL
  rw [he] at hkp hc
  obtain ⟨-, hh, -⟩ := hpin.1 kemMat.pk kemMat.sk rfl pk sk hkp
  obtain ⟨hes, -, -⟩ := hpin.2 kemMat.es kemMat.ct1 kemMat.key rfl _ _ _ hc
  exact ⟨hhdr.trans hh, hes, pk, sk, hkp, hrcv⟩

end Facts

section Receive

/-- The four pairs of a state and a message of the same epoch on which `recvWith` differs from
`Braid.receive`. -/
private inductive OverrideCell : PartyState P AuthState → Message P.Sym → Prop
  /-- Final ciphertext delivery in `ekSentCt1Received`. -/
  | ct2 (t : ℕ) (a : AuthState) (sk : P.SK) (ct1 : P.inc.C₁) (dec : P.decCt2.D)
      (chunk : ℕ × P.Sym) :
      OverrideCell (.ekSentCt1Received t a sk ct1 dec) ⟨t, .ct2, some chunk⟩
  /-- Vector-and-acknowledgement delivery in `ct1Sampled`. -/
  | sampleAck (t : ℕ) (a : AuthState) (hdr : P.inc.PKheader) (es : P.inc.St) (ct1 : P.inc.C₁)
      (enc : EncoderState P.inc.C₁ P.Sym) (dec : P.decEk.D) (chunk : ℕ × P.Sym) :
      OverrideCell (.ct1Sampled t a hdr es ct1 enc dec) ⟨t, .ekCt1Ack, some chunk⟩
  /-- Acknowledgement delivery in `ekReceivedCt1Sampled`. -/
  | ekRecAck (t : ℕ) (a : AuthState) (es : P.inc.St) (ct1 : P.inc.C₁) (hdr : P.inc.PKheader)
      (vec : P.inc.PKvector) (enc : EncoderState P.inc.C₁ P.Sym) (chunk : ℕ × P.Sym) :
      OverrideCell (.ekReceivedCt1Sampled t a es ct1 hdr vec enc) ⟨t, .ekCt1Ack, some chunk⟩
  /-- Vector-and-acknowledgement delivery in `ct1Acknowledged`. -/
  | ackedAck (t : ℕ) (a : AuthState) (hdr : P.inc.PKheader) (es : P.inc.St) (ct1 : P.inc.C₁)
      (dec : P.decEk.D) (chunk : ℕ × P.Sym) :
      OverrideCell (.ct1Acknowledged t a hdr es ct1 dec) ⟨t, .ekCt1Ack, some chunk⟩

/-- Outside `OverrideCell`, `recvWith` is `Braid.receive`. -/
private theorem recvWith_of_not_overrideCell {A : RatchetedAuthenticator InitKey P.EpochKey
    AuthState P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac} (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym) (h : ¬ OverrideCell st msg) :
    recvWith A ops st msg = Braid.receive P.toParameters A st msg := by
  obtain ⟨me, ty, data⟩ := msg
  cases st <;> cases ty <;> cases data <;> try rfl
  all_goals
    simp only [recvWith]
    split_ifs with he
    · subst he; exact absurd (by constructor) h
    · rfl

/-- Outside `OverrideCell`, the receive over `authAt auth e upd` and `ops₁` from the hidden
state is the hidden result of the receive over `auth` and `ops₂` from `st`. -/
private theorem recvWith_hide_other (ops₁ ops₂ : Ops P) (upd : AuthState → AuthState)
    (st : PartyState P AuthState) (msg : Message P.Sym) (h : ¬ OverrideCell st msg) :
    recvWith (authAt auth e upd) ops₁ (hideSt e d st) msg =
      Except.map (hideRecvRes e d τ) (recvWith auth ops₂ st msg) := by
  have h' : ¬ OverrideCell (hideSt e d st) msg := by
    intro hc
    apply h
    cases st <;> simp only [hideSt] at hc <;> cases hc <;> constructor
  rw [recvWith_of_not_overrideCell _ _ _ h', recvWith_of_not_overrideCell _ _ _ h]
  cases hwf : msg.wellFormed
  · simp [Braid.receive, hwf, hideSt_epoch, hideRecvRes, Except.map]
  · obtain ⟨me, ty, data⟩ := msg
    simp only [Braid.receive, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases st <;> simp only [hideSt, State.epoch]
    case keysUnsampled t a => rfl
    case keysSampled t a sk vec enc =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte] <;> rfl
    case headerSent t a sk dec enc =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
      · cases P.decCt1.decodedPayload (P.decCt1.addChunk dec chunk) <;> rfl
      · rfl
    case ct1Received t a sk ct1 enc =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte] <;> rfl
    case ekSentCt1Received t a sk ct1 dec =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
      · subst hme; exact absurd (.ct2 _ _ _ _ _ _) h
      · rfl
    case noHeaderReceived t a dec =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      rw [authAt_verifyHeader]
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
      · cases P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) with
        | none => rfl
        | some ht =>
          dsimp only
          by_cases hv : auth.verifyHeader a t ht.1 ht.2 <;>
            simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> rfl
      · rfl
    case headerReceived t a hdr dec => rfl
    case ct1Sampled t a hdr es ct1 enc dec =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      · dsimp only
        by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
        · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
          | none => rfl
          | some vec =>
            dsimp only
            by_cases hv : P.inc.validPK hdr vec <;>
              simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> rfl
        · rfl
      · dsimp only
        by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
        · subst hme; exact absurd (.sampleAck _ _ _ _ _ _ _ _) h
        · rfl
    case ekReceivedCt1Sampled t a es ct1 hdr vec enc =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
      · subst hme; exact absurd (.ekRecAck _ _ _ _ _ _ _ _) h
      · rfl
    case ct1Acknowledged t a hdr es ct1 dec =>
      rcases ty with _ | _ | _ | _ | _ | _ | _ <;> rcases data with _ | chunk <;> try rfl
      dsimp only
      by_cases hme : me = t <;> simp only [hme, ↓reduceIte]
      · subst hme; exact absurd (.ackedAck _ _ _ _ _ _ _) h
      · rfl
    case ct2Sampled t a enc =>
      by_cases hme : me = t + 1 <;> simp only [hme, ↓reduceIte] <;> rfl

/-- At an epoch `t ≠ e`, the receive of an `ekCt1Ack` chunk in `ct1Sampled` and `ct1Acknowledged`
gives, in the simulated instance, the hidden result of the honest instance. -/
private theorem ek_step_of_ne (s : GameState P AuthState) {t : ℕ} (a : AuthState)
    (hdr : P.inc.PKheader) (es : P.inc.St) (ct1 : P.inc.C₁) (dec : P.decEk.D)
    (chunk : ℕ × P.Sym) (hee : t ≠ e) :
    (match P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | some vec =>
          if P.inc.validPK hdr vec then
            Except.ok (completeCt2With
              (authAt auth e (fun a => auth.update a e (kemMat.epochKey e)))
              (idealOps (simOps kemMat.pk kemMat.ct1 kemMat.ct2 d e)
                (hideState e d (P.kdfOK d.k e) s))
              t a es hdr vec ct1)
          else Except.error Failure.ekIntegrity
      | none =>
          Except.ok ⟨t - 1, none, .ct1Acknowledged t a hdr es ct1 (P.decEk.addChunk dec chunk)⟩) =
    Except.map (hideRecvRes e d (P.kdfOK d.k e))
      (match P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | some vec =>
            if P.inc.validPK hdr vec then
              Except.ok (completeCt2With auth
                (idealOps (pinOps (some kemMat.kg) (some kemMat.enc) e) s)
                t a es hdr vec ct1)
            else Except.error Failure.ekIntegrity
        | none =>
            Except.ok
              ⟨t - 1, none, .ct1Acknowledged t a hdr es ct1 (P.decEk.addChunk dec chunk)⟩) := by
  cases hdec : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
  | none => simp [hideRecvRes, hideSt, hee, Except.map]
  | some vec =>
    dsimp only
    split_ifs with hv
    · simp [idealOps, simOps, pinOps, completeCt2With, hideRecvRes, hideSt, hee, Except.map]
    · rfl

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
  by_cases hcell : OverrideCell st msg
  swap
  · exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ st msg hcell
  cases hcell with
  | ct2 t a sk ct1 dec chunk =>
    simp only [State.epoch] at hee
    rw [hideSt_eq_of_ne e d (st := .ekSentCt1Received t a sk ct1 dec) hee]
    simp only [recvWith, ↓reduceIte, idealOps, recvCt2With, hideState_keysAt,
      hideKeys_of_ne _ _ _ hee, authAt_update_of_ne _ _ _ _ hee, authAt_verifyCiphertext]
    cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
    | none => simp [hideRecvRes, hideSt, hee, Except.map]
    | some ct =>
      obtain ⟨c2, tag⟩ := ct; dsimp only
      cases s.keysAt (!generatorOf t) t with
      | none => rfl
      | some ik =>
        dsimp only
        split_ifs <;> simp [hideRecvRes, hideSt, hideKey, hee, Except.map]
  | sampleAck t a hdr es ct1 enc dec chunk =>
    simp only [State.epoch] at hee
    rw [hideSt_eq_of_ne e d (st := .ct1Sampled t a hdr es ct1 enc dec) hee]
    dsimp only [recvWith]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ek_step_of_ne auth e d kemMat s a hdr es ct1 dec chunk hee
  | ekRecAck t a es ct1 hdr vec enc chunk =>
    simp only [State.epoch] at hee
    rw [hideSt_eq_of_ne e d (st := .ekReceivedCt1Sampled t a es ct1 hdr vec enc) hee]
    simp [recvWith, idealOps, simOps, pinOps, completeCt2With, hideRecvRes, hideSt, hee,
      Except.map]
  | ackedAck t a hdr es ct1 dec chunk =>
    simp only [State.epoch] at hee
    rw [hideSt_eq_of_ne e d (st := .ct1Acknowledged t a hdr es ct1 dec) hee]
    dsimp only [recvWith]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ek_step_of_ne auth e d kemMat s a hdr es ct1 dec chunk hee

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
  obtain ⟨ik, T, hT, hpin⟩ := hs
  obtain ⟨st, hst⟩ : ∃ st, s.stateAt party = st := ⟨_, rfl⟩
  rw [hst]
  rcases eq_or_ne st.epoch e with hee | hee
  swap
  · exact recvWith_sim_hide_of_ne auth e d kemMat s st hee msg
  by_cases hcell : OverrideCell st msg
  swap
  · exact recvWith_hide_other auth e d (P.kdfOK d.k e) _ _ _ st msg hcell
  cases hcell with
  | ct2 t a sk ct1 dec chunk =>
    simp only [State.epoch] at hee; subst hee
    rw [show hideSt t d (.ekSentCt1Received t a sk ct1 dec) =
        .ekSentCt1Received t a d.sk ct1 dec by simp [hideSt]]
    simp only [recvWith, ↓reduceIte, idealOps, recvCt2With,
      hideState_keysAt, hideKeys_self, authAt_update_self, authAt_verifyCiphertext]
    cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
    | none => simp [hideRecvRes, hideSt, Except.map]
    | some ct =>
      obtain ⟨c2, tag⟩ := ct; dsimp only
      cases hk : s.keysAt (!generatorOf t) t with
      | none => rfl
      | some ik =>
        have hik : ik = kemMat.epochKey t :=
          PinnedInv.keys_eq auth ⟨_, T, hT, hpin⟩ _ hk
        subst hik
        simp only [KEMMaterial.epochKey]
        split_ifs with hv <;> simp [hv, hideRecvRes, hideSt, hideKey, Except.map]
  | sampleAck t a hdr es ct1 enc dec chunk =>
    simp only [State.epoch] at hee; subst hee
    obtain ⟨hhdr, hes, pk, sk, hkp, hrcv⟩ :=
      PinnedInv.ct1Sampled_facts auth t kemMat hT hpin party hst rfl
    rw [show hideSt t d (.ct1Sampled t a hdr es ct1 enc dec) =
        .ct1Sampled t a hdr d.es ct1 enc dec by simp [hideSt]]
    simp only [recvWith, ↓reduceIte]
    cases hdec : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
    | none => simp [hideRecvRes, hideSt, Except.map]
    | some vec =>
      have hv := ek_decoded_eq auth hSound t kemMat hT hpin party hentry hkp hrcv hdec
      subst hv
      have hvalid : P.inc.validPK (P.inc.toHeader kemMat.pk) (P.inc.toVector kemMat.pk) = true :=
        (P.inc.splitPK kemMat.pk).2
      simp [idealOps, simOps, pinOps, completeCt2With, hideRecvRes, hideSt, hhdr, hes, hvalid,
        KEMMaterial.ct2, Except.map]
  | ekRecAck t a es ct1 hdr vec enc chunk =>
    simp only [State.epoch] at hee; subst hee
    obtain ⟨hhdr, hvec, hes⟩ :=
      PinnedInv.ekReceived_facts auth t kemMat hT hpin party hst rfl
    rw [show hideSt t d (.ekReceivedCt1Sampled t a es ct1 hdr vec enc) =
        .ekReceivedCt1Sampled t a d.es ct1 hdr vec enc by simp [hideSt]]
    simp [recvWith, idealOps, simOps, pinOps, completeCt2With, hideRecvRes, hideSt, hhdr,
      hvec, hes, KEMMaterial.ct2, Except.map]
  | ackedAck t a hdr es ct1 dec chunk =>
    simp only [State.epoch] at hee; subst hee
    obtain ⟨hhdr, hes, pk, sk, hkp, hrcv⟩ :=
      PinnedInv.ct1Acknowledged_facts auth t kemMat hT hpin party hst rfl
    rw [show hideSt t d (.ct1Acknowledged t a hdr es ct1 dec) =
        .ct1Acknowledged t a hdr d.es ct1 dec by simp [hideSt]]
    simp only [recvWith, ↓reduceIte]
    cases hdec : P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
    | none => simp [hideRecvRes, hideSt, Except.map]
    | some vec =>
      have hv := ek_decoded_eq auth hSound t kemMat hT hpin party hentry hkp hrcv hdec
      subst hv
      have hvalid : P.inc.validPK (P.inc.toHeader kemMat.pk) (P.inc.toVector kemMat.pk) = true :=
        (P.inc.splitPK kemMat.pk).2
      simp [idealOps, simOps, pinOps, completeCt2With, hideRecvRes, hideSt, hhdr, hes, hvalid,
        KEMMaterial.ct2, Except.map]

end Receive

end Braid.Auth.Proof
