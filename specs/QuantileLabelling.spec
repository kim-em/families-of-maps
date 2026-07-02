RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Realization
import FamiliesOfMaps.Mesh
import FamiliesOfMaps.Quantile

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "5.b. The Quantile Labelling Family" =>
%%%
tag := "quantile-labelling"
file := some "quantile-labelling"
number := false
%%%
END
B
P This chapter assembles the labelling family from the quantile vertex of the
P {ref "quantile"}[previous chapter], following Sections 5.1, 5.3, and 5.4 of the
P informal proof: the data (coarse subdivision, thresholds, barycentric coordinate
P functionals), the consistency of the labelling, and the verification of
P admissibility, with the threshold-separation-versus-oscillation count as the
P general-position mechanism.
P
H 5.1 The data
M 320-345
P
P In Lean, the barycentric coordinate functionals are constructed from
P prescribed-value affine maps and packaged, with their uniqueness, as follows
P (the thresholds appear further down, as `exists_thresholds`):
P
C original/Submission/QuantileLabelling.lean 26-63
C original/Submission/QuantileLabelling.lean 65-79
P
P The Lipschitz bound on the cumulative-weight functionals, uniform over the
P finitely many faces of the coarse subdivision (used for the fineness choice in
P Section 5.4):
P
C original/Submission/QuantileLabelling.lean 81-111
C original/Submission/QuantileLabelling.lean 113-130
P
P Every face of an iterated barycentric refinement lies in the closed cell of a
P single coarse face ({ref "mesh"}[Lemma 8.6], iterated):
P
C original/Submission/QuantileLabelling.lean 132-145
H 5.3 The labelling and its consistency
M 387-393
H Lemma 5.3.1
M 395-398
M 400-410
P
P The Lean proof factors this through three lemmas: the quantile depends only on
P the threshold predicate (Lemma 5.2.3), the barycentric weights restrict
P correctly to subfaces, and the support lemma (Lemma 5.2.2) from the previous
P chapter:
P
C original/Submission/QuantileLabelling.lean 147-158
C original/Submission/QuantileLabelling.lean 160-183
C original/Submission/QuantileLabelling.lean 185-220
M 412-413
H 5.4 The fine subdivision and verification of (L1)–(L3)
M 417-431
P
P We verify that $`\{\ell_\alpha\}` is admissible on $`K`. The counting argument
P for (L3) rests on two Lean lemmas: the cumulative weight at the lex-greatest
P vertex is the total weight (so the threshold predicate never varies there), and
P the abstract straddle count:
P
C original/Submission/QuantileLabelling.lean 222-228
C original/Submission/QuantileLabelling.lean 230-247
P
P *(L1).*
M 433-436
C original/Submission/QuantileLabelling.lean 249-276
P
P *(L2).*
M 438-443
C original/Submission/QuantileLabelling.lean 278-315
P
P *(L3).*
M 445-457
M 459-464
M 466-475
M 477-482
C original/Submission/QuantileLabelling.lean 317-374
P
P Two further lemmas prepare the bi-Lipschitz refinement of Part III: a vertex of
P a face is within the mesh bound of every point of its closed cell, and each
P active label of a vertex is within the coarse mesh of that vertex:
P
C original/Submission/QuantileLabelling.lean 376-396
C original/Submission/QuantileLabelling.lean 398-421
P
P Finally the thresholds, and the assembly of the whole labelling family:
P
C original/Submission/QuantileLabelling.lean 423-436
C original/Submission/QuantileLabelling.lean 438-460
C original/Submission/QuantileLabelling.lean 462-526
P
P The theorem `quantile_labellings_exist` above packages exactly the admissible
P family (L1)–(L3); fed through the affine realization of the
P {ref "realization"}[realization chapter], it yields Theorem 3.4.
