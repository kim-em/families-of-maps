RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.HandleFamilies
import FamiliesOfMaps.BiLipSlice
import FamiliesOfMaps.LipschitzPOU
import FamiliesOfMaps.BiLipReparam

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "2. Reduction to a Reparametrization" =>
%%%
tag := "reduction"
file := some "reduction"
number := false
%%%
END
B
P Every homotopy $`F` we construct has the special form
P $`F(t,p,x) = f(u(t,p,x), x)` for a continuous reparametrization
P $`u : [0,1]\times P \times X \to P` of the parameter polyhedron. This chapter
P performs the clean structural reduction: all four conclusions of Theorem A follow
P formally from three properties of $`u`, and likewise all seven conclusions of
P Theorem B. The *existence* of such a $`u` is the geometric core, stated here and
P proved in {ref "part-2"}[Part II] and {ref "part-3"}[Part III].
P
C original/Submission/Reduction.lean 46-53
P
P The geometric core of the continuous case — everything that Part II provides —
P is the following existence statement. (Its two inputs, `handle_family_exists` and
P `reparam_of_handles`, are Theorem 3.4 and Proposition 3.2 in the
P {ref "handle-families"}[handle families chapter].)
P
C original/Submission/Reduction.lean 55-76
H Proposition 2.1
M 108-119
M 121-128
C original/Submission/Reduction.lean 78-113
M 130-132
H 9.1 Reduction, again
M 833-851
P
P Formally, the easy regime is dispatched inside the existence theorem itself,
P whose main regime (more than $`k` active indices) is
P `reparam_biLip_exists_gt`, proved in the
P {ref "bilip-reparam"}[bi-Lipschitz reparametrization chapter]:
P
C original/Submission/Reduction.lean 115-181
P
P The structural reduction for the seven conclusions of Theorem B is exactly as in
P Proposition 2.1, with the two slice conclusions carried over verbatim:
P
C original/Submission/Reduction.lean 183-225
