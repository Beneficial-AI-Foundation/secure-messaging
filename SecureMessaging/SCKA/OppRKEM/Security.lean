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
import SecureMessaging.RKEM.Security.ForwardSuffix
import SecureMessaging.RKEM.Security.JointSuffix
import SecureMessaging.RKEM.Security.PrefixBound
import SecureMessaging.SCKA.Security.Advantage

/-!
# Opp-RKEM security-game foundations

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

The full adaptive secrecy theorem remains unproved. The remaining steps are to connect
challenge-key replacement to the tape observations, reconstruct later target epochs using the
prefix and joint ciphertext simulations, and sum the resulting bounds over challenge epochs.
-/
