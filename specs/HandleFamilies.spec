RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Realization
import FamiliesOfMaps.Quantile
import FamiliesOfMaps.QuantileLabelling

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "3. The Reparametrization from a Handle Family" =>
%%%
tag := "handle-families"
file := some "handle-families"
number := false
%%%
END
B
H Definition 3.0
M 136-145
P
P (There is no separate Lean definition: the handle family's data and properties
P are carried as hypotheses of Proposition 3.2 and conclusions of Theorem 3.4
P below.)
P
H Proposition 3.2
M 156-159
M 161-188
P
P In Lean, the reparametrization, its membership in $`P`, and its continuity are
P built in stages:
P
C original/Submission/Handles.lean 34-49
C original/Submission/Handles.lean 51-58
C original/Submission/Handles.lean 60-69
C original/Submission/Handles.lean 71-81
C original/Submission/Handles.lean 83-94
C original/Submission/Handles.lean 96-102
P
P and the three properties (i)–(iii) are verified in:
P
C original/Submission/Handles.lean 104-159
P
P It remains to construct a handle family. This splits into a trivial regime and
P the genuine geometric construction. First, the finiteness of the active indices:
P
H Proposition 3.1
M 147-152
C original/Submission/HandleFamily.lean 26-49
M 154-154
H Proposition 3.3
M 193-202
C original/Submission/HandleFamily.lean 51-95
H Theorem 3.4
M 204-205
P
P The labelling family — the remaining geometric heart, constructed in the
P {ref "quantile-labelling"}[quantile labelling chapter] — is fed through the
P affine realization of the {ref "realization"}[realization chapter]:
P
C original/Submission/HandleFamily.lean 97-124
C original/Submission/HandleFamily.lean 126-149
M 207-207
