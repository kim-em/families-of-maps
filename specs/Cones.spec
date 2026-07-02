RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "Cone Subdivisions (Case 3 of Theorem 7.1)" =>
%%%
tag := "cones"
file := some "cones"
number := false
%%%
END
B
P Given a simplicial complex and an apex point lying off the affine span of its
P underlying space, the *cone* over it is again a simplicial complex, whose
P underlying space is the convex join. This is the inductive step of Case 3 of
P {ref "triangulation"}[Theorem 7.1]. The verification, from the informal proof:
P
M 519-537
P
P In Lean: the face set, its affine independence and downward closure, the
P supporting facts for gluing (including the unique apex height), and the
P assembled complex with its underlying space:
P
C original/Submission/Cone.lean 20-27
C original/Submission/Cone.lean 29-34
C original/Submission/Cone.lean 36-63
C original/Submission/Cone.lean 65-82
C original/Submission/Cone.lean 84-92
C original/Submission/Cone.lean 94-111
C original/Submission/Cone.lean 113-201
C original/Submission/Cone.lean 203-211
C original/Submission/Cone.lean 213-247
C original/Submission/Cone.lean 249-259
