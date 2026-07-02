import VersoManual

import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Cones
import FamiliesOfMaps.Regular
import FamiliesOfMaps.Barycentric
import FamiliesOfMaps.Mesh
import FamiliesOfMaps.Auxiliary

open Verso.Genre Manual

#doc (Manual) "Appendix: Geometric Infrastructure" =>
%%%
tag := "appendix"
file := some "appendix"
number := false
%%%

Two pieces of infrastructure are used throughout the main text and are proved here:
every polytope has a subdivision (Section 7, used for the coarse subdivision $`T_0`
and in the trivial regime of Section 3), and iterated barycentric subdivision refines
any subdivision to arbitrarily small mesh (Section 8, used for the fine subdivision
of Section 5.4).

The final chapter collects the remaining files of the formalization: infrastructure
developed en route that the finished proof does not use.

{include 1 FamiliesOfMaps.Triangulation}

{include 1 FamiliesOfMaps.Cones}

{include 1 FamiliesOfMaps.Regular}

{include 1 FamiliesOfMaps.Barycentric}

{include 1 FamiliesOfMaps.Mesh}

{include 1 FamiliesOfMaps.Auxiliary}
