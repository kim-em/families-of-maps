import Mathlib
import ChallengeDeps
import Submission.Cone
import Submission.Facets
import Submission.Union
import Submission.Regular

/-!
# Triangulation infrastructure (towards Morrison–Walker B.0.1)

This file develops solver-owned infrastructure on `FamiliesOfMapsB01.Subdivision`.

The benchmark `continuous`/`biLipschitz` conclusions require, as their conjunct 2,
the existence of a polyhedral subdivision `K : Subdivision P` of an arbitrary
polytope `P = convexHull ℝ (S : Finset _)`.  Mathlib provides the
`Geometry.SimplicialComplex` structure but **no** triangulation-existence API.

Here we establish the base case: if the finite vertex set `S` is affinely
independent (so `P` is a *simplex*), then the full simplex on `S` is a subdivision
of `P`.  This is the seed for the general "every polytope is triangulable"
statement (`polytope_has_subdivision` below, left as the precise remaining blocker).
-/

open Set Geometry
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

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