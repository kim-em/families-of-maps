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

#doc (Manual) "8. The Barycentric Subdivision" =>
%%%
tag := "barycentric"
file := some "barycentric"
number := false
%%%
END
B
M 668-669
H Definition 8.1
M 671-673
C original/Submission/Barycentric.lean 20-26
P
P (In Lean the definition appears below, as `baryFaces`, once the facts needed to
P make it a simplicial complex are in place.) A helper expresses a centroid as an
P indicator-weighted sum over an ambient vertex set:
P
C original/Submission/Barycentric.lean 28-37
H Lemma 8.2
M 675-678
M 680-689
C original/Submission/Barycentric.lean 39-100
M 691-701
C original/Submission/Barycentric.lean 102-155
M 703-703
H Lemma 8.3.0
M 705-712
M 714-739
P
P The Lean counterpart is `positiveSupport_eq_superlevel_image` below; it is
P preceded by a run of helper lemmas (the greatest element of a chain, hull
P bounds, superlevel recovery of a single face, weight extraction, and uniqueness
P of affine coordinates):
P
C original/Submission/Barycentric.lean 157-166
C original/Submission/Barycentric.lean 168-180
C original/Submission/Barycentric.lean 182-193
C original/Submission/Barycentric.lean 195-218
C original/Submission/Barycentric.lean 220-236
C original/Submission/Barycentric.lean 238-248
C original/Submission/Barycentric.lean 250-267
C original/Submission/Barycentric.lean 269-334
H Lemma 8.3
M 741-745
M 747-773
C original/Submission/Barycentric.lean 336-352
C original/Submission/Barycentric.lean 353-367
C original/Submission/Barycentric.lean 369-383
C original/Submission/Barycentric.lean 385-491
P
P With affine independence (Lemma 8.2), downward closure, and gluing (Lemma 8.3)
P in hand, the barycentric subdivision is a simplicial complex:
P
C original/Submission/Barycentric.lean 493-500
C original/Submission/Barycentric.lean 502-556
C original/Submission/Barycentric.lean 558-571
C original/Submission/Barycentric.lean 573-581
C original/Submission/Barycentric.lean 583-590
H Lemma 8.4
M 775-776
M 778-787
C original/Submission/Barycentric.lean 592-720
C original/Submission/Barycentric.lean 722-742
M 789-791
C original/Submission/Barycentric.lean 744-758
C original/Submission/Barycentric.lean 760-772
P
P The mesh estimate — the reason for iterating the subdivision — is in the
P {ref "mesh"}[next chapter].
