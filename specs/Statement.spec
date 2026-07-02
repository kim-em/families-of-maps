RAW
import VersoManual
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "0. The Precise Statement Proved" =>
%%%
tag := "statement"
file := some "statement"
number := false
%%%
END
B
M 25-26
P
P The Lean definitions in this chapter are the *trusted* part of the benchmark
P statement (the file `ChallengeDeps.lean`): they pin down what the theorems assert.
P We show them alongside the informal conventions they encode. First, the ambient
P setup — everything lives over a compact space $`X`, a target $`T`, and index type
P $`\iota`:
P
C original/ChallengeDeps.lean 51-57
M 36-39
C original/ChallengeDeps.lean 59-67
M 27-34
C original/ChallengeDeps.lean 69-83
M 41-43
P
P (In the Lean development this is Mathlib's `IsExtreme ℝ P Q`.)
P
M 45-54
C original/ChallengeDeps.lean 85-101
H Theorem A (continuous case)
M 56-66
H Theorem B (bi-Lipschitz case)
M 68-82
P The formal statements of Theorems A and B — with the homotopy bundled as a
P continuous map, the clauses as the conjunctions displayed above, and (for
P Theorem B) the slices bundled as homeomorphisms — appear as the final theorems
P in the {ref "main-theorems"}[main theorems chapter], where they are proved by
P assembling everything that follows.
