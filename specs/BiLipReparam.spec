RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Mesh
import FamiliesOfMaps.Quantile
import FamiliesOfMaps.QuantileLabelling
import FamiliesOfMaps.Realization
import FamiliesOfMaps.HandleFamilies
import FamiliesOfMaps.BiLipSlice
import FamiliesOfMaps.LipschitzPOU

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "9.3-9.4. Near-Identity Handles and the Reparametrization" =>
%%%
tag := "bilip-reparam"
file := some "bilip-reparam"
number := false
%%%
END
B
P This chapter carries the main regime ($`N > k`) of the bi-Lipschitz case:
M 853-861
H 9.3 A near-identity handle family
H Proposition 9.3.1
M 904-907
M 909-931
P
P In Lean this is a fine variant of the quantile labelling construction, with the
P displacement property (L4) as a fourth conclusion, followed by the realized
P handle family:
P
C original/Submission/BiLipReparam.lean 30-38
C original/Submission/BiLipReparam.lean 42-125
C original/Submission/BiLipReparam.lean 129-175
H 9.4 The reparametrization and its Lipschitz bound in x
M 935-945
M 947-966
P
P In Lean, the reparametrization and its elementary properties:
P
C original/Submission/BiLipReparam.lean 179-201
C original/Submission/BiLipReparam.lean 203-224
H Lemma 9.4.1
M 968-969
M 971-982
C original/Submission/BiLipReparam.lean 226-252
P
P The bundled reparametrization, its face preservation, and its adaptation at
P time $`1`:
P
C original/Submission/BiLipReparam.lean 254-268
C original/Submission/BiLipReparam.lean 270-288
C original/Submission/BiLipReparam.lean 290-317
P
P Finally the main construction, assembling the Lipschitz partition of unity
P (with the trimmed cover), the near-identity handles with
P $`\delta := 1/(L^2\,|A_0|\,M + 1)`, and the slice homeomorphisms of
P {ref "bilip-slices"}[Section 9.5], with the uniform constant
P $`L' := L(1 + L_g) + L/(1 - L^2 L_g)`:
P
C original/Submission/BiLipReparam.lean 321-524
