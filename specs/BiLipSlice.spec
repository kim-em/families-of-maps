RAW
import VersoManual
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "9.5. Slices are Bi-Lipschitz Homeomorphisms" =>
%%%
tag := "bilip-slices"
file := some "bilip-slices"
number := false
%%%
END
B
M 986-988
H Proposition 9.5.1
M 990-992
M 994-1027
M 1029-1034
P
P In Lean, surjectivity via the Banach fixed point and the assembled slice
P homeomorphism are:
P
C original/Submission/BiLipSlice.lean 22-27
C original/Submission/BiLipSlice.lean 29-55
C original/Submission/BiLipSlice.lean 57-141
P
P (The Lean statement takes the target constant $`L'` as an input constrained by
P $`L(1 + L_g) \le L'` and $`L \le L'(1 - L^2 L_g)`; the choice of $`L'`
P displayed above is made at the call site in the
P {ref "bilip-reparam"}[main construction].)
