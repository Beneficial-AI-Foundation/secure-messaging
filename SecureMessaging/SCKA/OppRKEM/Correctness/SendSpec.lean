/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Construction

/-!
# The three stages of an Opp-RKEM send

## Definitions

* `canAdvance` tests whether the sender starts a new responder epoch with a fresh key pair.
* `canEncaps` tests whether the sender encapsulates the epoch key and updates its decapsulation key.
* `emitSend` forms a message with acknowledgements and at most one chunk of an encapsulation
  key or ciphertext.

## Results

* `send_staged` expresses `send` as optional key generation, optional encapsulation and
  message emission, in that order.
* On success, `emitSend` reports the sending epoch from the acknowledgement table and leaves
  all state fields except the chunk counter unchanged (`emitSend_fields`).
-/

@[expose] public section

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-- The greatest nonnegative epoch whose ciphertext and predecessor are acknowledged. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat

/-- Whether a send starts a fresh epoch. -/
def canAdvance (st : State Par EK DK CT Sym) : Bool :=
  st.req.ek.isNone && decide (st.res.resEpoch ∈ st.ack.ctRec ∧
    st.res.resEpoch + 1 ∈ st.ack.ekRec)

/-- A send starts a fresh epoch once the peer has acknowledged both payloads of the current one
and the acknowledged encapsulation key has been deleted. -/
theorem canAdvance_iff (st : State Par EK DK CT Sym) :
    canAdvance st = true ↔ st.req.ek = none ∧ st.res.resEpoch ∈ st.ack.ctRec ∧
      st.res.resEpoch + 1 ∈ st.ack.ekRec := by
  simp [canAdvance]

/-- Install a fresh pair for the next responder epoch. -/
def installFresh (st : State Par EK DK CT Sym) (keys : EK × DK) : State Par EK DK CT Sym :=
  let t := st.res.resEpoch + 2
  { st with
    res := { st.res with resEpoch := t, ich := 0 }
    req := { st.req with
      dk := EpochTable.set st.req.dk (t + 1) (some keys.2)
      ek := some keys.1
      updated := st.req.updated.erase (t + 1) } }

/-- Whether a send performs a new encapsulation. -/
def canEncaps (st : State Par EK DK CT Sym) : Bool :=
  decide (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) &&
    st.res.ct.isNone &&
    decide (st.res.resEpoch ∈ st.ack.ekRec ∧ st.res.resEpoch - 1 ∈ st.ack.ctRec)

/-- A send encapsulates once its encapsulation key is acknowledged, its ciphertext is neither
produced nor acknowledged, and the peer's key and the preceding ciphertext have arrived. -/
theorem canEncaps_iff (st : State Par EK DK CT Sym) :
    canEncaps st = true ↔
      (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) ∧
        st.res.ct = none ∧ st.res.resEpoch ∈ st.ack.ekRec ∧
          st.res.resEpoch - 1 ∈ st.ack.ctRec := by
  simp [canEncaps, and_assoc]

/-- Install a ciphertext and the updated decapsulation key returned by encapsulation. -/
def installEncaps (st : State Par EK DK CT Sym) (ct : CT) (dk : DK) :
    State Par EK DK CT Sym :=
  { st with
    res := { st.res with ct := some ct, ich := 0 }
    req := { st.req with
      dk := EpochTable.set st.req.dk (st.res.resEpoch + 1) (some dk)
      updated := insert (st.res.resEpoch + 1) st.req.updated } }

/-- Finish a message with the current epochs and acknowledgements. -/
def finishMessage (st : State Par EK DK CT Sym) (ch : Option (ℕ × Sym)) (bit : Option Bit) :
    Message Sym :=
  { ch, bit, tRes := st.res.resEpoch, tReq := st.req.reqEpoch
    sendingEpoch := st.ack.sendingHorizon
    ack := { ekRec := decide (st.req.reqEpoch + 1 ∈ st.ack.ekRec)
             ctRec := decide (st.req.reqEpoch ∈ st.ack.ctRec) } }

/-- Emit a chunk of an encapsulation key, a ciphertext chunk, or an acknowledgement-only message. -/
def emitSend (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (key? : Option (ℕ × K)) (st : State Par EK DK CT Sym) :
    Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym) := do
  if st.res.resEpoch + 1 ∉ st.ack.ekRec then
    let ek ← st.req.ek
    let st := { st with res := { st.res with ich := st.res.ich + 1 } }
    let msg := finishMessage st (some (ecEk.encode ek st.res.ich)) (some 0)
    pure (key?, msg, msg.sendingEpoch, st)
  else if st.res.resEpoch ∉ st.ack.ctRec then
    let st := { st with res := { st.res with ich := st.res.ich + 1 } }
    let msg := finishMessage st (st.res.ct.map fun ct => ecCt.encode ct st.res.ich) (some 1)
    pure (key?, msg, msg.sendingEpoch, st)
  else
    let msg := finishMessage st none none
    pure (key?, msg, msg.sendingEpoch, st)

/-- Emit a message after installing the output of one encapsulation. -/
def emitEncapsulation (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (enc : CT × K × DK) :
    Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym) :=
  emitSend ecEk ecCt (some (st.res.resEpoch.toNat, enc.2.1))
    (installEncaps st enc.1 enc.2.2)

/-- The encapsulation and emission stages using the ordinary RKEM primitive. -/
def ordinaryFinish (role : Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    ProbComp (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  if canEncaps st then
    let some ek := st.res.ekPeer st.res.resEpoch | return none
    let some dk := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← role.encaps rkem st.par ek dk
    return emitEncapsulation ecEk ecCt st enc
  else
    return emitSend ecEk ecCt none st

open scoped EpochTable

/-- The two acknowledgement bits at epoch `t` record membership in the receipt sets. -/
theorem ack_at (ack : Acknowledgements) (t : ℤ) :
    ack[t] = ⟨decide (t ∈ ack.ekRec), decide (t ∈ ack.ctRec)⟩ := rfl

/-- A send first decides whether to generate a fresh pair, then proceeds to encapsulation
and message emission in the resulting state. -/
theorem send_staged (role : Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    send role rkem ecEk ecCt st = (do
      if canAdvance st then
        let fresh ← role.keygen rkem st.par
        ordinaryFinish role rkem ecEk ecCt (installFresh st fresh)
      else ordinaryFinish role rkem ecEk ecCt st) := by
  obtain ⟨⟨tRes, ekPeer, ct, ich⟩, ⟨tReq, dk, ek, ch, upd⟩, ack, par⟩ := st
  simp only [send, canAdvance, ack_at, decide_eq_true_eq, Bool.and_eq_true,
    Option.isNone_iff_eq_none, EpochTable.getElem_fun, EpochTable.getElem_list,
    EpochTable.set_list_some, EpochTable.set_finset_true, EpochTable.set_finset_false]
  -- If the epoch advances, compare the continuations for each fresh key pair.
  split <;> try (apply bind_congr; intro keys)
  all_goals
    dsimp only [ordinaryFinish, canEncaps, emitEncapsulation, installEncaps, emitSend, installFresh,
      EpochTable.set_list_some, finishMessage, Acknowledgements.sendingHorizon,
      Option.pure_def, Option.bind_eq_bind]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, and_assoc,
      Option.bind_some, Option.map_some]
    repeat' first | rfl | split
    all_goals grind only [cases Option, = Option.map_some, = Option.map_none,
      = Option.bind_some, = Option.bind_none]

/-! ## Message emission -/

/-- A successful emission preserves local material and records exactly the supplied optional key. -/
theorem emitSend_fields (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st st' : State Par EK DK CT Sym) (key? key?' : Option (ℕ × K)) (msg : Message Sym)
    (epoch : ℕ) (h : emitSend ecEk ecCt key? st = some (key?', msg, epoch, st')) :
    key?' = key? ∧ st' = { st with res := { st.res with ich := st'.res.ich } } ∧
      msg.tRes = st.res.resEpoch ∧ msg.tReq = st.req.reqEpoch ∧
      msg.ack.ctRec = decide (st.req.reqEpoch ∈ st.ack.ctRec) ∧
      epoch = st.ack.sendingHorizon := by
  by_cases he : st.res.resEpoch + 1 ∈ st.ack.ekRec
  · by_cases hc : st.res.resEpoch ∈ st.ack.ctRec <;>
      simp only [emitSend, he, hc, not_true_eq_false, not_false_eq_true,
        ite_true, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;> simp [finishMessage]
  · cases hk : st.req.ek <;>
      simp only [emitSend, he, hk, not_false_eq_true, ite_true, Option.pure_def,
        Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp [finishMessage]

end oppRkemCKA
