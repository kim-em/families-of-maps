RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Cones
import FamiliesOfMaps.Regular
import FamiliesOfMaps.Auxiliary

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "7. Every Polytope Admits a Subdivision" =>
%%%
tag := "triangulation"
file := some "triangulation"
number := false
%%%
END
B
H Theorem 7.1
M 493-495
M 497-497
C original/Submission/Triangulation.lean 24-31
H Case 1
M 499-505
C original/Submission/Triangulation.lean 33-88
H Case 2
M 507-510
C original/Submission/Triangulation.lean 90-105
H Case 3
M 512-518
P
P The cone construction and its verification (affine independence, downward
P closure, gluing via the unique apex height) are developed in the
P {ref "cones"}[cone subdivisions chapter]; here it is packaged as a subdivision:
P
C original/Submission/Triangulation.lean 107-126
M 538-540
P
P (An auxiliary separating-functional lemma sits alongside the cone reduction in
P the original development:)
P
C original/Submission/Triangulation.lean 128-142
H Case 4
M 542-548
P
P The regular triangulation is constructed in the
P {ref "regular"}[regular triangulation chapter]; the flat case invokes it:
P
C original/Submission/Triangulation.lean 144-161
P
P The strong induction assembling the four cases, and the form of the result used
P throughout the main text:
P
C original/Submission/Triangulation.lean 163-225
