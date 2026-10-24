/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Exposure
import SecureMessaging.SCKA.OppRKEM.Security.Perfect
import SecureMessaging.SCKA.OppRKEM.Security.Refusal
import SecureMessaging.SCKA.OppRKEM.Security.QuantitativeCorrectness
import SecureMessaging.SCKA.OppRKEM.Security.InitializedStopping
import SecureMessaging.SCKA.OppRKEM.Security.Normalized
import SecureMessaging.SCKA.OppRKEM.Security.BootstrapReduction
import SecureMessaging.SCKA.OppRKEM.Security.TapeHistory
import SecureMessaging.SCKA.OppRKEM.Security.BootstrapSecurity
import SecureMessaging.SCKA.OppRKEM.Security.InteriorSimulation
import SecureMessaging.SCKA.OppRKEM.Security.Secrecy
import SecureMessaging.RKEM.Security.ForwardSuffix
import SecureMessaging.RKEM.Security.JointSuffix
import SecureMessaging.RKEM.Security.PrefixBound
import SecureMessaging.SCKA.Security.Advantage

/-!
# Adaptive security of Opp-RKEM-CKA

The full security game uses `exposure` for corruption and send-randomness leakage.
`mem_vuln_iff` characterizes the retained keys that make an epoch vulnerable.
`simulateQ_security_gameInv` preserves the supported transcript under every security query.
With strengthened perfect RKEM correctness, `security_correct_probability_one` gives agreement
throughout these executions, including randomized initialization.

`oracleSendArleak_refuse_before_sampling` and its B counterpart justify checking exposure
conflicts before sampling. The RKEM security modules prove quantitative simulation of complete
chains, ciphertext simulation with a full future chain, and an FS-IND-CPA reduction for a
challenged round followed by fully exposed future rounds.

For at most `q` ordinary and leaking sends, `rleakSampler.replaySecurityExp_eq_actual` identifies
the full security game's output distribution with replay on `q` sampled rounds and one fresh
lookahead pair. `security_correctness_failure_le` gives agreement error at most
`q * δcorr + (q - 1) * δdist` during the full game. Both results include randomized setup.

`recv_eq_recvRecorded` replaces honest decapsulation by the recorded receiver key and updated
public key; `rleakSampler.recordedSecurityExp_eq_actual` lifts this replacement through the
initialized adaptive execution. `rleakSampler.sampledSend_mask` and
`rleakSampler.recvRecorded_mask` commute sends and receives with masking the target's excluded
secrets and coins. `State.maskSecrets_eq_of_not_vulnerable` identifies an unexposing corruption
view with the masked local state.

`rleakSampler.recordedTapeRun_bind_dist_eq_masked` identifies the distinguishing gap between
challenge modes differing at one positive epoch with the gap of their stopped masked
observations. This includes randomized initialization. Exposure before the target challenge
cancels between the two modes; exposure after an accepted challenge is refused.

`security_advantage_le_normalized` bounds guessing advantage by half the normalized game's
fixed-bit gap plus the single correctness term `q * δcorr + (q - 1) * δdist`.
`rleakSampler.bootstrapMaskedExp_dist_le` reconstructs the first epoch's masked tape from a
forward-security challenge, including all future rounds and the lookahead pair.
`rleakSampler.fixedTarget_presample_init` moves a selected random challenge's uniform sample
before randomized initialization without changing the adaptive adversary's output distribution.
`rleakSampler.fixedTarget_run_tape` preserves the entire primitive tape even when adaptive
choices depend on this supplied challenge key.

`rleakSampler.recordedMode_run_keys` identifies every stored session key with its positive
complete-tape entry, including on normalized simulated tapes. The supplied-key game commutes
with replacing the target's shared-key records (`rleakSampler.fixedTargetTapeRun_replaceKeys`),
including all adaptive queries and the correctness flag. Pre-sampling also commutes with
stopping at exposure (`rleakSampler.fixedTarget_stopped_presample`).

`rleakSampler.normalizedSecurityExp_dist_eq_selected` identifies each adaptive challenge gap
with a stopped masked-tape observation. `security_advantage_le_selected_tapes` bounds the
standard guessing advantage by half the sum of these gaps plus one chain correctness error.
`security_advantage_no_sends_eq_zero` needs no RKEM correctness or security assumption.
`security_advantage_one_send_le` gives `εFS + δcorr`, assuming forward security for its explicit
bootstrap reduction and strengthened finite-error correctness.

`rleakSampler.interiorViewTape_eq_mask` reconstructs an interior target's masked tape from
its earlier history, its preceding round's public fields and key, and its forward-security view.
`rleakSampler.selectedMaskedExp_interior_prefix_dist_le` bounds simulation of the earlier
`n` rounds by `2 * εbase + 2 * n * εupd` in each selected adaptive challenge branch.

`rleakSampler.interiorJointObserver_real` identifies the interior prefix hybrid with the real
joint ciphertext-simulation branch. The simulated branch is reconstructed from a forward-security
challenge by `rleakSampler.interiorSimulatedExp_eq_forwardSuffix`. The interior gap at epoch
`n + 2` is at most `2 * εFS + 4 * εbase + 4 * n * εupd + 4 * εctxt`.

`security_advantage_le` bounds standard guessing advantage for an arbitrary adaptive adversary
making at most `q` ordinary or leaking send queries by
`q * εFS + 2 * (q - 1) * εbase + (q - 1) * (q - 2) * εupd + 2 * (q - 1) * εctxt`, plus the
single correctness cost `q * δcorr + (q - 1) * δdist`. Query-count subtraction is natural.
The hypotheses are deterministic decapsulation, correct erasure codes, key-generation
reconstruction, joint simulation bounds for one simulator, and forward security for each
explicit `securityReduction`. Randomized initialization and arbitrary adaptive challenges,
corruptions, leakage, and scheduling are included. Perfect correctness and zero simulation
error simplify the bound to `q * εFS`; forward security remains a separate assumption.
-/
