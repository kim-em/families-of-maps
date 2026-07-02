import VersoManual

import FamiliesOfMaps.PartOne
import FamiliesOfMaps.PartTwo
import FamiliesOfMaps.PartThree
import FamiliesOfMaps.AppendixIntro

open Verso.Genre Manual

#doc (Manual) "Adapting Families of Maps to Open Covers" =>
%%%
authors := ["Lorenzo Luccioli (Lean proof)", "Claude (informal proof)"]
%%%

This website presents Lemma B.0.1 of Morrison and Walker's
[_The Blob Complex_](https://arxiv.org/abs/1009.5025) (Appendix B):
a complete informal proof, interleaved with the Lean 4 formalization
from which it was derived.

The Lean proof is [Lorenzo Luccioli](https://github.com/LorenzoLuccioli)'s
submission to the [Lean proving benchmark](https://lean-lang.org/eval/)
problem `families_of_maps_b01`, reproduced here with the informal prose
woven around it. Every line of the formalization appears on this site;
the verbatim original files are in the
[`original/`](https://github.com/kim-em/families-of-maps/tree/main/original)
directory of the source repository. The informal proof was written by
Claude by reading the Lean proof (and deliberately _not_ the paper's
Appendix B), so the prose follows the formalization's logical structure
exactly — including where it departs from the paper's own argument.

All Lean code on this site is genuine: each block is elaborated and
type-checked against Mathlib when the site is built, and carries hover
information. Only `import` lines and module docstrings are omitted from
the displayed blocks (imports move to the literate modules' headers; the
docstrings' content became prose). Everything else is byte-identical to
the original submission, as checked in CI.

The benchmark statement itself has a history worth recording: the
original formalization of "boundary subpolyhedron" admitted arbitrary
convex subsets of the frontier, which makes the lemma _false_ — Lorenzo
Luccioli, using Harmonic's Aristotle, gave a formal disproof, and the
statement was repaired to require genuine faces of the polyhedron. The
{ref "statement"}[Statement] chapter discusses the corrected form.

{include 0 FamiliesOfMaps.PartOne}

{include 0 FamiliesOfMaps.PartTwo}

{include 0 FamiliesOfMaps.PartThree}

{include 0 FamiliesOfMaps.AppendixIntro}
