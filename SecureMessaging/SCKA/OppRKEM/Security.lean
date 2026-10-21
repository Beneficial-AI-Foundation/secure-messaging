/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Exposure
import SecureMessaging.SCKA.OppRKEM.Security.Perfect
import SecureMessaging.SCKA.OppRKEM.Security.Refusal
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

These results do not yet establish a bound on the adaptive SCKA adversary's secrecy advantage.
The correspondence with the chain retaining primitive coins, target-epoch redaction, and
composition across adaptive challenges remain to be proved.
-/
