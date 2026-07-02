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

#doc (Manual) "Auxiliary Infrastructure" =>
%%%
tag := "auxiliary"
file := some "auxiliary"
number := false
%%%
END
B
P The formalization contains five further files: infrastructure developed en
P route that the finished proof does not use. They are reproduced here so that
P the site carries the complete development.
P
H Exposed faces of a polytope
P
P From `Facets.lean`: for a finite vertex set $`S` and a linear functional
P $`\varphi`, the exposed face $`\{x \in \operatorname{conv}(S) : \varphi x = M\}`
P (where $`M` is the maximum of $`\varphi` over the polytope) equals the convex
P hull of the maximizing vertices; two exposed faces meet in the exposed face of
P the summed functional. This was built toward a *pulling* triangulation, before
P the {ref "regular"}[regular triangulation] superseded it.
P
C original/Submission/Facets.lean 20-47
C original/Submission/Facets.lean 49-60
C original/Submission/Facets.lean 62-106
C original/Submission/Facets.lean 108-118
C original/Submission/Facets.lean 120-133
C original/Submission/Facets.lean 135-162
H Unions of simplicial complexes
P
P From `Union.lean`: the union of two simplicial complexes is again a simplicial
P complex provided every cross pair of faces glues nicely — the missing
P primitive for assembling a triangulation from triangulated pieces.
P
C original/Submission/Union.lean 21-33
C original/Submission/Union.lean 35-57
C original/Submission/Union.lean 59-85
C original/Submission/Union.lean 87-101
C original/Submission/Union.lean 103-124
H Continuity of a single affine realization
P
P From `Collapse.lean`: the affine extension over a single simplex, via
P barycentric coordinates of an affine basis, is continuous. (The realization
P actually used is glued from prescribed-value affine maps instead; see the
P {ref "realization"}[realization chapter].)
P
C original/Submission/Collapse.lean 17-39
H At most one extreme point per barycentric face
P
P From `Fineness.lean`: the centroid of a face with at least two vertices is
P never an extreme point, and a barycentric face contains at most one extreme
P point of $`P` — a fineness property that the quantile construction's
P mesh-based argument ended up not needing.
P
C original/Submission/Fineness.lean 17-78
C original/Submission/Fineness.lean 80-112
H Helpers
P
P `Helpers.lean` is an empty namespace, reserved by the project scaffolding:
P
C original/Submission/Helpers.lean 1-3
