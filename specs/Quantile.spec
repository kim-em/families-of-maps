RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Mesh

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "5.a. The Quantile Vertex" =>
%%%
tag := "quantile"
file := some "quantile"
number := false
%%%
END
B
M 305-316
P
P This chapter develops the combinatorial core on a single face: cumulative
P weights in a fixed global vertex order, the quantile vertex, and its three key
P lemmas. The data of the construction (the coarse subdivision, thresholds, and
P barycentric coordinate functionals of Section 5.1) and the assembly of the
P labelling family (Sections 5.3–5.4) are in the
P {ref "quantile-labelling"}[next chapter].
P
M 342-345
P
P The Lean development also needs uniqueness of barycentric weights (stated as
P part of Section 5.1's conventions: two weight systems on an affinely independent
P face with unit total mass representing the same point agree):
P
C original/Submission/Quantile.lean 16-44
M 349-352
C original/Submission/Quantile.lean 46-60
H Lemma 5.2.1
M 353-356
M 358-364
C original/Submission/Quantile.lean 62-84
C original/Submission/Quantile.lean 86-165
C original/Submission/Quantile.lean 167-175
H Lemma 5.2.2
M 366-369
M 371-376
C original/Submission/Quantile.lean 177-220
H Lemma 5.2.3
M 378-383
P
P (In Lean this appears in the next chapter as `quantileV_filter_congr`, proved
P directly from the definition.)
