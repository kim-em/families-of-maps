RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Regular

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "4. From Vertex Labellings to Handles" =>
%%%
tag := "realization"
file := some "realization"
number := false
%%%
END
B
M 211-213
H Definition 4.0
M 215-226
P
P (As with Definition 3.0, the labelling family's properties appear in Lean as the
P hypotheses of the assembly theorem `handle_family_of_labellings` below.)
P
P We take the two stages in the order the Lean development does: first the affine
P realization of a single labelling, then the convexity lemma and the assembly.
P
H Proposition 4.2
M 242-246
M 248-274
P
P In Lean, the prescribed-values affine maps are built first, then glued:
P
C original/Submission/Realization.lean 25-32
C original/Submission/Realization.lean 34-54
C original/Submission/Realization.lean 56-65
C original/Submission/Realization.lean 67-137
M 228-228
H Lemma 4.1
M 230-233
M 235-240
C original/Submission/HandleConstruction.lean 18-78
H Proposition 4.3
M 276-279
M 281-298
C original/Submission/HandleConstruction.lean 80-186
M 300-301
