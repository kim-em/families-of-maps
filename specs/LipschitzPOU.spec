RAW
import VersoManual
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "9.2. A Lipschitz Partition of Unity" =>
%%%
tag := "lipschitz-pou"
file := some "lipschitz-pou"
number := false
%%%
END
B
M 865-871
H Proposition 9.2.1
M 873-878
M 880-895
P
P In Lean, the finite subcover, the Lipschitz quotient bound, the normalization
P step, and the assembled partition of unity are:
P
C original/Submission/LipschitzPOU.lean 17-29
C original/Submission/LipschitzPOU.lean 31-50
C original/Submission/LipschitzPOU.lean 52-99
C original/Submission/LipschitzPOU.lean 101-174
M 897-900
P
P (The trimming of the cover — $`U^\flat_\alpha := \emptyset` when
P $`r_\alpha \equiv 0` — happens at the call site, in the
P {ref "bilip-reparam"}[main construction].)
