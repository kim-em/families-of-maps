RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Reduction

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "The Main Theorems" =>
%%%
tag := "main-theorems"
file := some "main-theorems"
number := false
%%%
END
B
P Assembling the {ref "reduction"}[reduction] with the geometric core proved in
P Parts II and III yields the two theorems of the benchmark — Theorem A and
P Theorem B of the {ref "statement"}[statement chapter], stated in full and proved.
P
C original/Submission.lean 55-65
P
P *Theorem A* (the continuous case):
P
C original/Submission.lean 79-100
P
P *Theorem B* (the bi-Lipschitz case):
P
C original/Submission.lean 102-136
H 10. Remarks on the statement
M 1038-1055
