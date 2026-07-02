RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Barycentric

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "8 (continued). Mesh Control" =>
%%%
tag := "mesh"
file := some "mesh"
number := false
%%%
END
B
H Theorem 8.5
M 793-796
M 798-809
P
P In Lean, the centroid contraction estimates come first:
P
C original/Submission/Fine.lean 20-26
C original/Submission/Fine.lean 28-39
C original/Submission/Fine.lean 41-53
C original/Submission/Fine.lean 55-68
C original/Submission/Fine.lean 70-78
C original/Submission/Fine.lean 80-104
C original/Submission/Fine.lean 106-128
P
P then the mesh of a subdivision, the $`\le k+1` bound on face sizes, and the
P iterated shrinkage:
P
C original/Submission/Fine.lean 130-134
C original/Submission/Fine.lean 136-146
C original/Submission/Fine.lean 148-150
C original/Submission/Fine.lean 152-162
C original/Submission/Fine.lean 164-172
C original/Submission/Fine.lean 173-184
C original/Submission/Fine.lean 186-197
H Lemma 8.6
M 811-815
C original/Submission/Fine.lean 199-219
M 817-817
