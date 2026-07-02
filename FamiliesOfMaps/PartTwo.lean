import VersoManual

import FamiliesOfMaps.HandleFamilies
import FamiliesOfMaps.Realization
import FamiliesOfMaps.Quantile
import FamiliesOfMaps.QuantileLabelling

open Verso.Genre Manual

#doc (Manual) "Part II: The Geometric Core" =>
%%%
tag := "part-2"
file := some "part-2"
number := false
%%%

This part constructs the reparametrization $`u` demanded by the reduction of
Section 2: from a *handle family* (Section 3), which is in turn assembled from a
family of *vertex labellings* on a fine subdivision (Sections 4–5). The quantile
labelling of Section 5 is the general-position heart of the whole proof.

{include 1 FamiliesOfMaps.HandleFamilies}

{include 1 FamiliesOfMaps.Realization}

{include 1 FamiliesOfMaps.Quantile}

{include 1 FamiliesOfMaps.QuantileLabelling}
