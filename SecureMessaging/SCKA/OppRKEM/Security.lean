/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Exposure
import SecureMessaging.SCKA.OppRKEM.Security.Perfect
import SecureMessaging.SCKA.Security.Advantage

/-!
# Opp-RKEM security-game foundations

The full security game uses `exposure` for corruption and send-randomness leakage.
`mem_vuln_iff` characterizes the retained keys that make an epoch vulnerable.
`simulateQ_security_gameInv` preserves the supported transcript under every security query.
With strengthened perfect RKEM correctness, `security_correct_probability_one` gives agreement
throughout these executions, including randomized initialization.

These results do not yet establish a bound on the adversary's secrecy advantage. The chain
simulation and reduction to RKEM FS-IND-CPA and ratchet simulatability remain to be proved.
-/
