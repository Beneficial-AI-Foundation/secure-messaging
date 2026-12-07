import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Chapters.CKA.Defs
import SecureMessaging.CKA.FromKEM.Construction
import SecureMessaging.CKA.FromKEM.Correctness
import SecureMessaging.CKA.FromKEM.Security

/-! # Blueprint chapter: CKA from KEM -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "CKA from KEM" =>

*References:*

- {Informal.citet ACD19}[]

:::group "cka_cka_from_kem"
CKA from KEM.
:::

:::defTitle "cka_from_kem_spec" "CKA from KEM construction"
:::

::::definition "cka_from_kem_spec" (parent := "cka_cka_from_kem") (lean := "kemCKA.scheme") (tags := "gh-3") (uses := "cka")
$`\todo`

```anchor scheme (project := ".") (module := SecureMessaging.CKA.FromKEM.Construction)
def scheme {m : Type → Type u} [Monad m] {K PK SK C : Type}
    (kem : KEMScheme m K PK SK C)
    (hDet : DeterministicDecaps kem)
    (leak : RandLeak kem) :
    CKAScheme m (InitKey PK SK) (State PK SK) K (Message C PK) leak.Rand where
  initKeyGen := kem.keygen
  initA := fun ik => return initA ik
  initB := fun ik => return initB ik
  sendA := send kem
  sendArleak := sendRleak kem leak
  recvA := recv hDet
  sendB := send kem
  sendBrleak := sendRleak kem leak
  recvB := recv hDet
```
::::

:::defTitle "cka_from_kem_correctness" "CKA from KEM correctness"
:::

::::theorem "cka_from_kem_correctness" (parent := "cka_cka_from_kem") (lean := "kemCKA.correctness") (tags := "gh-4") (uses := "cka_from_kem_spec, cka_correctness")
$`\todo`

```anchor correctness (project := ".") (module := SecureMessaging.CKA.FromKEM.Correctness)
theorem correctness [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : DeterministicDecaps kem)
    (leak : RandLeak kem)
    (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp)
    (adv : CKAScheme.CKACorrectnessAdversary (Message C PK) K) :
    Pr{let x ← CKAScheme.correctnessExp (scheme kem hDet leak) adv}[x = true] = 1
```
::::

:::defTitle "cka_from_kem_security" "CKA from KEM security"
:::

::::theorem "cka_from_kem_security" (parent := "cka_cka_from_kem") (lean := "kemCKA.indistinguishability") (tags := "gh-5") (uses := "cka_from_kem_spec, cka_security")
$`\todo`

```anchor indistinguishability (project := ".") (module := SecureMessaging.CKA.FromKEM.Security)
theorem indistinguishability [SampleableType K] [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C)
    (hDet : DeterministicDecaps kem)
    (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp)
    (leak : RandLeak kem)
    (adv : Adversary (kem := kem) leak)
    (gp : CKAScheme.GameParams)
    (hgp : AdmissibleParams gp) :
    CKAScheme.ckaDistAdvantage (scheme kem hDet leak) adv gp ≤
      (KEMScheme.IND_CPA_Advantage (kem := kem) ProbCompRuntime.probComp
        (ckaToINDCPAReduction kem hDet leak adv gp)).toReal
```
::::
