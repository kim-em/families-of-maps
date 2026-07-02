import Mathlib
import ChallengeDeps

/-!
# Union (gluing) of two simplicial complexes

Solver-owned reusable infrastructure on `Geometry.SimplicialComplex`.

Mathlib provides the *intersection* (`Min`/`SemilatticeInf`) of simplicial complexes but
**no** union: in general the union of two complexes is not a complex (faces may intersect
improperly).  The union *is* a complex provided every cross pair of faces (one from each)
glues nicely, i.e. `convexHull s ∩ convexHull t ⊆ convexHull (s ∩ t)`.  This is exactly the
gluing hypothesis that appears when two triangulated pieces of a polytope meet along a
common subcomplex.

We build `unionComplex K₁ K₂ hcross` here, together with its `space` (the union of the two
spaces) and finiteness of its face set.  This is the missing primitive for assembling a
triangulation of a polytope from triangulations of its facets/halves.
-/

open Geometry Set Finset
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

/-- The face set of the union of `K₁` and `K₂` (plus `∅`, removed by `ofErase`). -/
def unionFaceSet (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ)) :
    Set (Finset (Fin k → ℝ)) :=
  K₁.faces ∪ K₂.faces ∪ {∅}

lemma unionFaceSet_indep (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ)) :
    ∀ s ∈ unionFaceSet K₁ K₂, AffineIndependent ℝ ((↑) : s → (Fin k → ℝ)) := by
  intro s hs
  rcases hs with (hs | hs) | hs
  · exact K₁.indep hs
  · exact K₂.indep hs
  · simp only [mem_singleton_iff] at hs
    subst hs
    exact affineIndependent_of_subsingleton _ _

lemma unionFaceSet_isLowerSet (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ)) :
    IsLowerSet (unionFaceSet K₁ K₂) := by
  intro a b hab ha
  simp only [unionFaceSet, mem_union, mem_singleton_iff] at ha ⊢
  by_cases hbe : b = ∅
  · exact Or.inr hbe
  · have hbne : b.Nonempty := Finset.nonempty_of_ne_empty hbe
    have hba : b ⊆ a := hab
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (K₁.down_closed ha hba hbne))
    · exact Or.inl (Or.inr (K₂.down_closed ha hba hbne))
    · subst ha
      exact absurd (Finset.subset_empty.mp hba) hbe

/-- The cross-gluing hypothesis: every face of `K₁` and every face of `K₂` meet nicely.
This is what makes the union a simplicial complex. -/
def UnionGlues (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ)) : Prop :=
  ∀ s ∈ K₁.faces, ∀ t ∈ K₂.faces,
    convexHull ℝ (s : Set (Fin k → ℝ)) ∩ convexHull ℝ (t : Set (Fin k → ℝ)) ⊆
      convexHull ℝ ((s : Set (Fin k → ℝ)) ∩ (t : Set (Fin k → ℝ)))

lemma unionFaceSet_inter (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ))
    (hglue : UnionGlues K₁ K₂) :
    ∀ s ∈ unionFaceSet K₁ K₂, ∀ t ∈ unionFaceSet K₁ K₂,
      convexHull ℝ (s : Set (Fin k → ℝ)) ∩ convexHull ℝ (t : Set (Fin k → ℝ)) ⊆
        convexHull ℝ ((s : Set (Fin k → ℝ)) ∩ (t : Set (Fin k → ℝ))) := by
  intro s hs t ht
  -- Empty cases are trivial since convexHull of ∅ is ∅.
  rcases hs with (hs | hs) | hs
  · rcases ht with (ht | ht) | ht
    · exact K₁.inter_subset_convexHull hs ht
    · exact hglue s hs t ht
    · simp only [mem_singleton_iff] at ht; subst ht; simp
  · rcases ht with (ht | ht) | ht
    · intro x hx
      have := hglue t ht s hs ⟨hx.2, hx.1⟩
      rw [Set.inter_comm] at this
      exact this
    · exact K₂.inter_subset_convexHull hs ht
    · simp only [mem_singleton_iff] at ht; subst ht; simp
  · simp only [mem_singleton_iff] at hs; subst hs; simp

/-- The **union (gluing) of two simplicial complexes** `K₁`, `K₂`, valid whenever every
cross pair of faces glues nicely (`UnionGlues`). -/
noncomputable def unionComplex (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ))
    (hglue : UnionGlues K₁ K₂) :
    SimplicialComplex ℝ (Fin k → ℝ) :=
  SimplicialComplex.ofErase
    (unionFaceSet K₁ K₂)
    (unionFaceSet_indep K₁ K₂)
    (unionFaceSet_isLowerSet K₁ K₂)
    (unionFaceSet_inter K₁ K₂ hglue)

lemma unionComplex_faces (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ))
    (hglue : UnionGlues K₁ K₂) :
    (unionComplex K₁ K₂ hglue).faces = unionFaceSet K₁ K₂ \ {∅} := by
  rfl

/-
The space of the union is the union of the spaces.
-/
lemma unionComplex_space (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ))
    (hglue : UnionGlues K₁ K₂) :
    (unionComplex K₁ K₂ hglue).space = K₁.space ∪ K₂.space := by
  ext x
  simp [SimplicialComplex.mem_space_iff, unionComplex, unionFaceSet, SimplicialComplex.ofErase];
  constructor;
  · grind;
  · rintro ( ⟨ s, hs₁, hs₂ ⟩ | ⟨ s, hs₁, hs₂ ⟩ ) <;> [ exact ⟨ s, ⟨ Or.inl hs₁, by rintro rfl; simp_all +decide [ SimplicialComplex.empty_notMem ] ⟩, hs₂ ⟩ ; exact ⟨ s, ⟨ Or.inr hs₁, by rintro rfl; simp_all +decide [ SimplicialComplex.empty_notMem ] ⟩, hs₂ ⟩ ]

lemma unionComplex_faces_finite (K₁ K₂ : SimplicialComplex ℝ (Fin k → ℝ))
    (hglue : UnionGlues K₁ K₂)
    (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite) :
    (unionComplex K₁ K₂ hglue).faces.Finite := by
  refine Set.Finite.subset ( h₁.union ( h₂.union ( Set.finite_singleton ∅ ) ) ) ?_;
  simp +decide [ unionComplex_faces ];
  exact fun x hx => by unfold unionFaceSet at hx; aesop;

end FamiliesOfMapsB01
end Submission