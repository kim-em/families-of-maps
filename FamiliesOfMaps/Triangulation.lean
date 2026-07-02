import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Cones
import FamiliesOfMaps.Regular
import FamiliesOfMaps.Auxiliary

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "7. Every Polytope Admits a Subdivision" =>
%%%
tag := "triangulation"
file := some "triangulation"
number := false
%%%

# Theorem 7.1
%%%
number := false
%%%

*Theorem 7.1.* _For every finite $`S \subseteq \mathbb R^k`, the polytope
$`\operatorname{conv}(S)` admits a subdivision (a finite simplicial complex with
underlying space $`\operatorname{conv}(S)`)._

The proof is by strong induction on $`|S|`, with four cases.

```lean
open Set Geometry
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}
```

# Case 1
%%%
number := false
%%%

*Case 1: $`S` affinely independent.* Take the full simplex on $`S`: the faces are all
nonempty subsets of $`S`. Affine independence passes to subsets; downward closure is
clear; and the gluing condition
$`\operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau) \subseteq \operatorname{conv}(\sigma\cap\tau)` holds for subsets of an affinely independent set
(faces of a simplex meet along faces, by uniqueness of barycentric coordinates). The
space is $`\operatorname{conv}(S)` (the top face). The face set is finite.

```lean
/-- The full simplex on an affinely independent vertex set `S`: its faces are all
nonempty subsets of `S`. -/
noncomputable def simplexComplex
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    SimplicialComplex ℝ (Fin k → ℝ) :=
  SimplicialComplex.ofErase
    {t : Finset (Fin k → ℝ) | t ⊆ S}
    (by
      intro t ht
      exact hS.mono (by simpa using ht))
    (by
      intro a b hab hb
      exact hab.trans hb)
    (by
      intro s hs t ht
      have := (hS.convexHull_inter (s := S) (t₁ := s) (t₂ := t) hs ht)
      rw [this])

lemma simplexComplex_faces
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    (simplexComplex S hS).faces = {t : Finset (Fin k → ℝ) | t ⊆ S} \ {∅} := by
  rfl

lemma simplexComplex_faces_finite
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    (simplexComplex S hS).faces.Finite := by
  exact Set.finite_iff_bddAbove.mpr ⟨ S, fun t ht => Finset.le_iff_subset.mpr ht.1 ⟩

lemma simplexComplex_space
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    (simplexComplex S hS).space = convexHull ℝ (S : Set (Fin k → ℝ)) := by
  ext x
  simp [simplexComplex, SimplicialComplex.space];
  constructor;
  · rintro ⟨ i, hi, hx ⟩ ; exact convexHull_mono ( Finset.coe_subset.mpr hi.1 ) hx;
  · aesop

/-- If `P` is the convex hull of an affinely independent finite set, it admits a
polyhedral subdivision (namely, the full simplex on its vertices). -/
noncomputable def simplexSubdivision
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    Subdivision (convexHull ℝ (S : Set (Fin k → ℝ))) where
  complex := simplexComplex S hS
  faces_finite := simplexComplex_faces_finite S hS
  space_eq := simplexComplex_space S hS

lemma simplex_has_subdivision
    (S : Finset (Fin k → ℝ))
    (hS : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))) :
    Nonempty (Subdivision (convexHull ℝ (S : Set (Fin k → ℝ)))) :=
  ⟨simplexSubdivision S hS⟩
```

# Case 2
%%%
number := false
%%%

*Case 2: some $`v \in S` is redundant*, i.e.
$`v \in \operatorname{conv}(S \smallsetminus \{v\})`. Then
$`\operatorname{conv}(S) = \operatorname{conv}(S \smallsetminus \{v\})`, and the
inductive hypothesis applies to $`S \smallsetminus \{v\}`.

```lean
/-
Removing a point that already lies in the convex hull of the remaining points does
not change the convex hull.  This lets us reduce triangulation existence for an
arbitrary finite point set to the case of an *irredundant* set (one where every point
is a genuine vertex of the polytope).
-/
lemma convexHull_erase_of_mem
    {S : Finset (Fin k → ℝ)} {v : Fin k → ℝ}
    (hmem : v ∈ convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) :
    convexHull ℝ (S : Set (Fin k → ℝ))
      = convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  refine' le_antisymm _ _;
  · refine' convexHull_min _ _;
    · exact fun x hx => if hxv : x = v then hxv.symm ▸ hmem else subset_convexHull ℝ _ ( by aesop );
    · exact convex_convexHull ℝ _;
  · exact convexHull_mono ( Finset.coe_subset.mpr ( Finset.erase_subset _ _ ) )
```

# Case 3
%%%
number := false
%%%

*Case 3: not Case 1 or 2, and some $`v \in S` is an apex*: $`S \smallsetminus \{v\} \ne \emptyset` and $`v` is not in the affine span of $`S \smallsetminus \{v\}`. Let $`K`
be a subdivision of $`P' := \operatorname{conv}(S \smallsetminus \{v\})` (inductive
hypothesis) and form the *cone* on $`K` with apex $`v`: its faces are the faces
$`\sigma` of $`K`, the sets $`\{v\} \cup \sigma` for $`\sigma` a face of $`K`, and
$`\{v\}`. We check this is a simplicial complex:


The cone construction and its verification (affine independence, downward
closure, gluing via the unique apex height) are developed in the
{ref "cones"}[cone subdivisions chapter]; here it is packaged as a subdivision:

```lean
/-- **Apex / dimension-raising reduction.** If `P` is a nonempty subdivided polytope and
`v` lies off `affineSpan ℝ P`, then the cone `convexJoin ℝ {v} P` (a one-higher-dimensional
polytope) is itself subdivided, by coning the given subdivision of `P` along the cone API
of `Submission/Cone.lean`. -/
noncomputable def coneSubdivision {P : Set (Fin k → ℝ)}
    (v : Fin k → ℝ) (hv : v ∉ affineSpan ℝ P) (hne : P.Nonempty) (K : Subdivision P) :
    Subdivision (convexJoin ℝ {v} P) where
  complex := coneComplex v K.complex (by rw [K.space_eq]; exact hv)
  faces_finite := coneComplex_faces_finite v K.complex _ K.faces_finite
  space_eq := by
    rw [coneComplex_space v K.complex _ (by rw [K.space_eq]; exact hne), K.space_eq]

/-- The convex hull of `insert v S'` is the cone (convex join) of `v` over the convex
hull of a nonempty `S'`. -/
lemma convexHull_insert_eq_join (v : Fin k → ℝ) (S' : Finset (Fin k → ℝ))
    (hS' : S'.Nonempty) :
    convexHull ℝ ((insert v S' : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))
      = convexJoin ℝ {v} (convexHull ℝ (S' : Set (Fin k → ℝ))) := by
  rw [Finset.coe_insert]
  exact convexHull_insert (Finset.coe_nonempty.mpr hS')
```

The space of the cone is the join $`\{(1-a)v + a\,b : a \in [0,1],\ b \in P'\}`, which
equals $`\operatorname{conv}(\{v\} \cup (S\smallsetminus\{v\})) = \operatorname{conv}(S)`. Finiteness is clear.


(An auxiliary separating-functional lemma sits alongside the cone reduction in
the original development:)

```lean
/-- At an irredundant vertex `v` of `S` there is a linear functional strictly
separating `v` from all other vertices (`geometric_hahn_banach` on the closed convex
`convexHull (S.erase v)`).  This is the supporting functional that the slice/cone
decomposition pulls `v` along: every other vertex, hence the whole opposite face, lies
strictly below `φ v`. -/
lemma exists_separating_functional_of_vertex
    (S : Finset (Fin k → ℝ)) (v : Fin k → ℝ)
    (hirr : v ∉ convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) :
    ∃ (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ), ∀ w ∈ S.erase v, φ w < φ v := by
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (((S.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed) hirr
  refine ⟨f.toLinearMap, ?_⟩
  intro w hw
  have : f w < u := hf w (subset_convexHull ℝ _ hw)
  simpa using this.trans hu
```

# Case 4
%%%
number := false
%%%

*Case 4: none of the above* — $`S` is affinely dependent, irredundant (no vertex in
the hull of the others), and _flat_: every $`v \in S` lies in the affine span of
$`S \smallsetminus \{v\}`. (The simplest example: the four corners of a square.) Here
one uses the *regular (lower-envelope) triangulation*, which we now construct. (The
regular triangulation in fact works for arbitrary finite $`S`, making Cases 1–3
logically dispensable; we retain the induction because the earlier cases are
elementary, and invoke the regular triangulation only in this residual case.)


The regular triangulation is constructed in the
{ref "regular"}[regular triangulation chapter]; the flat case invokes it:

```lean
/-- **The genuine residual triangulation problem (flat case).** An *irredundant* finite
vertex set `S` (every point is a real vertex of the polytope) that is **not** affinely
independent and is moreover *flat*: every vertex lies in the affine span of the others
(so no vertex is an apex that the cone reduction `coneSubdivision` could strip off).  The
simplest example is the four corners of a square.  Triangulating such a polytope without
introducing Steiner points is the classical *pulling/placing* triangulation, which
requires a visible-facet / boundary-complex API that Mathlib does not provide.  This
isolated statement is the precise remaining geometric blocker for general triangulation
existence (and hence for conjunct 2 of Morrison–Walker B.0.1). -/
theorem polytope_flat_has_subdivision
    (S : Finset (Fin k → ℝ))
    (_hirr : ∀ v ∈ S,
        v ∉ convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)))
    (_hdep : ¬ AffineIndependent ℝ ((↑) : S → (Fin k → ℝ)))
    (_hflat : ∀ v ∈ S,
        v ∈ affineSpan ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) :
    Nonempty (Subdivision (convexHull ℝ (S : Set (Fin k → ℝ)))) :=
  Submission.FamiliesOfMapsB01Regular.regular_subdivision_exists S
```


The strong induction assembling the four cases, and the form of the result used
throughout the main text:

```lean
/-- **General triangulation existence.** Every polytope `convexHull ℝ S` (the convex
hull of a finite point set in `ℝᵏ`) admits a polyhedral subdivision.  The proof reduces
(by strong induction on `S.card`): discard redundant points via `convexHull_erase_of_mem`;
use `simplex_has_subdivision` for the affinely independent base case; strip off an *apex*
vertex `v ∉ affineSpan` of the rest via `coneSubdivision`; leaving only the irredundant,
affinely dependent, *flat* case handled by `polytope_flat_has_subdivision` — the one
genuinely missing piece (the pulling triangulation). -/
theorem polytope_has_subdivision
    (S : Finset (Fin k → ℝ)) :
    Nonempty (Subdivision (convexHull ℝ (S : Set (Fin k → ℝ)))) := by
  classical
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | _ n IH =>
    by_cases hai : AffineIndependent ℝ ((↑) : S → (Fin k → ℝ))
    · exact simplex_has_subdivision S hai
    · by_cases hred : ∃ v ∈ S,
          v ∈ convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))
      · obtain ⟨v, hvS, hvmem⟩ := hred
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
        have hlt : (S.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvS]; omega
        have hsub := IH (S.erase v).card (hc ▸ hlt) (S.erase v) rfl
        rwa [convexHull_erase_of_mem hvmem]
      · push_neg at hred
        by_cases hapex : ∃ v ∈ S, (S.erase v).Nonempty ∧
            v ∉ affineSpan ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))
        · obtain ⟨v, hvS, hne, hv⟩ := hapex
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
          have hlt : (S.erase v).card < n := by
            rw [Finset.card_erase_of_mem hvS]; omega
          obtain ⟨K⟩ := IH (S.erase v).card (hc ▸ hlt) (S.erase v) rfl
          have hPne : (convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))).Nonempty :=
            (Finset.coe_nonempty.mpr hne).convexHull
          have hv' : v ∉ affineSpan ℝ
              (convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) := by
            rwa [affineSpan_convexHull]
          refine ⟨?_⟩
          rw [show convexHull ℝ ((S : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))
                = convexJoin ℝ {v}
                    (convexHull ℝ ((S.erase v : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) by
            rw [← convexHull_insert_eq_join v (S.erase v) hne, Finset.insert_erase hvS]]
          exact coneSubdivision v hv' hPne K
        · push_neg at hapex
          refine polytope_flat_has_subdivision S hred hai ?_
          intro v hvS
          by_cases hne : (S.erase v).Nonempty
          · exact hapex v hvS hne
          · exfalso
            rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
            rcases hne with h | h
            · subst h; simp at hvS
            · exact hai (h ▸ affineIndependent_of_subsingleton ℝ _)

/-- Equivalently, every `IsPolyhedron P` admits a subdivision. -/
theorem isPolyhedron_has_subdivision
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P) :
    Nonempty (Subdivision P) := by
  obtain ⟨S, rfl⟩ := hP
  exact polytope_has_subdivision S

end FamiliesOfMapsB01
end Submission
```
