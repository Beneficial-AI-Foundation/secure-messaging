/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RecordedHandlers
public import ToVCVio.OracleComp.SimSemantics.StateT.Stop

/-!
# Challenges and permitted corruptions under target masking

Challenges depend only on the unmasked key tables and exposure bookkeeping. A corruption that
keeps the target unexposed returns an unchanged local state. Stopping before an exposing
response is revealed therefore makes corruption commute with masking as well.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type}

/-- Suppress a protocol response as soon as its successor exposes the target. -/
def stopProtocolOutput {α : Type} (t : ℕ) (w : α × ProtocolGameState Par EK DK CT K Sym) :
    Option α × ProtocolGameState Par EK DK CT K Sym :=
  (if t ∈ w.2.exposed then none else some w.1, w.2)

/-- Challenges commute with masking because their key tables and refusal conditions are
unchanged. This applies to both real and random challenge keys. -/
theorem oracleChall_mask [SampleableType K] (b : Bool) (t e : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    (oracleChall b _ _ _ _ e).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (oracleChall b _ _ _ _ e).run s := by
  by_cases hc : e ∈ s.exposed ∨ e ∈ s.challenged
  · simp [oracleChall, maskProtocol, hc]
  · cases hA : s.keyA e <;> cases hB : s.keyB e <;> cases b <;>
      simp [oracleChall, maskProtocol, hc, hA, hB, Functor.map_map]

/-- A's corruption commutes with masking when an exposing response is suppressed. -/
theorem oracleCorruptA_stopped_mask {t : ℕ} (ht : 0 < t) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    stopProtocolOutput t <$>
      (oracleCorruptA vuln _ _ _ ()).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (stopProtocolOutput t <$> (oracleCorruptA vuln _ _ _ ()).run s) := by
  by_cases hc : vuln s.stA ∩ s.challenged ≠ ∅
  · simp [oracleCorruptA_run, maskProtocol, hc, stopProtocolOutput]
  · by_cases he : t ∈ s.exposed ∪ vuln s.stA
    · simp [oracleCorruptA_run, maskProtocol, hc, he, stopProtocolOutput]
    · have hv : t ∉ vuln s.stA := fun h => he (Finset.mem_union_right _ h)
      have hm := s.stA.maskSecrets_eq_of_not_vulnerable ht hv filler
      simp [oracleCorruptA_run, maskProtocol, hc, he, stopProtocolOutput, hm]

/-- B's corruption commutes with masking when an exposing response is suppressed. -/
theorem oracleCorruptB_stopped_mask {t : ℕ} (ht : 0 < t) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    stopProtocolOutput t <$>
      (oracleCorruptB vuln _ _ _ ()).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (stopProtocolOutput t <$> (oracleCorruptB vuln _ _ _ ()).run s) := by
  by_cases hc : vuln s.stB ∩ s.challenged ≠ ∅
  · simp [oracleCorruptB_run, maskProtocol, hc, stopProtocolOutput]
  · by_cases he : t ∈ s.exposed ∪ vuln s.stB
    · simp [oracleCorruptB_run, maskProtocol, hc, he, stopProtocolOutput]
    · have hv : t ∉ vuln s.stB := fun h => he (Finset.mem_union_right _ h)
      have hm := s.stB.maskSecrets_eq_of_not_vulnerable ht hv filler
      simp [oracleCorruptB_run, maskProtocol, hc, he, stopProtocolOutput, hm]

end oppRkemCKA.rleakSampler
