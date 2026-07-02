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

The formalization contains five further files: infrastructure developed en
route that the finished proof does not use. They are reproduced here so that
the site carries the complete development.

# Exposed faces of a polytope
%%%
number := false
%%%


From `Facets.lean`: for a finite vertex set $`S` and a linear functional
$`\varphi`, the exposed face $`\{x \in \operatorname{conv}(S) : \varphi x = M\}`
(where $`M` is the maximum of $`\varphi` over the polytope) equals the convex
hull of the maximizing vertices; two exposed faces meet in the exposed face of
the summed functional. This was built toward a *pulling* triangulation, before
the {ref "regular"}[regular triangulation] superseded it.

```lean
open Set
open scoped Topology BigOperators

namespace Submission
namespace FamiliesOfMapsB01Facets

variable {k : ℕ}

/-
A linear functional attains a maximum on the convex hull of a finite nonempty set,
and that maximum is attained at one of the generating points.
-/
lemma exists_max_vertex
    (S : Finset (Fin k → ℝ)) (hS : S.Nonempty) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v ∈ S, ∀ x ∈ convexHull ℝ (S : Set (Fin k → ℝ)), φ x ≤ φ v := by
  -- By definition of convex hull, any point in the convex hull of S can be written as a convex combination of points in S.
  have h_convex_comb : ∀ x ∈ convexHull ℝ (S : Set ((Fin k) → ℝ)), ∃ (w : (Fin k → ℝ) → ℝ), (∀ v ∈ S, 0 ≤ w v) ∧ (∑ v ∈ S, w v = 1) ∧ x = ∑ v ∈ S, w v • v := by
    intro x hx
    rw [convexHull_eq] at hx
    obtain ⟨w, hw⟩ := hx;
    obtain ⟨ t, w, z, hw₁, hw₂, hw₃, rfl ⟩ := hw; use fun v => ∑ i ∈ t.filter ( fun i => z i = v ), w i; simp_all +decide [ Finset.centerMass ] ;
    refine' ⟨ fun v hv => Finset.sum_nonneg fun i hi => hw₁ i <| Finset.mem_filter.mp hi |>.1, _, _ ⟩;
    · rw [ ← hw₂, Finset.sum_fiberwise_of_maps_to ] ; aesop;
    · simp +decide [ Finset.sum_filter, Finset.sum_smul ];
      rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; aesop;
  obtain ⟨ v, hv ⟩ := Finset.exists_max_image S ( fun v => φ v ) hS;
  refine' ⟨ v, hv.1, fun x hx => _ ⟩ ; obtain ⟨ w, hw₁, hw₂, rfl ⟩ := h_convex_comb x hx ; simp_all +decide [ map_sum ];
  exact le_trans ( Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ( hv.2 x hx ) ( hw₁ x hx ) ) ( by simp +decide [ ← Finset.sum_mul, hw₂ ] )
```

```lean
/-
The maximum value of a linear functional over the convex hull of `S` equals its
maximum over the finite generating set `S`.
-/
lemma sSup_image_convexHull
    (S : Finset (Fin k → ℝ)) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (M : ℝ) (hM : ∀ v ∈ S, φ v ≤ M) :
    ∀ x ∈ convexHull ℝ (S : Set (Fin k → ℝ)), φ x ≤ M := by
  intro x hx;
  rw [ @convexHull_eq ] at hx;
  rcases hx with ⟨ ι, t, w, z, hw₀, hw₁, hw₂, rfl ⟩ ; simp_all +decide [ Finset.centerMass ];
  exact le_trans ( Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ( hM _ ( hw₂ i hi ) ) ( hw₀ i hi ) ) ( by simp +decide [ ← Finset.sum_mul, hw₁ ] )
```

```lean
/-
**Exposed face = convex hull of maximizing vertices.**  If `M` is the maximum of the
linear functional `φ` over the polytope `convexHull S`, then the exposed face it cuts out
is exactly the convex hull of the vertices of `S` achieving `φ v = M`.

This gives every facet an explicit finite vertex description (a sub-`Finset` of `S`),
which is what the pulling-triangulation cone step needs.
-/
theorem exposedFace_eq_convexHull_maximizers
    (S : Finset (Fin k → ℝ)) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : ∀ v ∈ S, φ v ≤ M) :
    {x ∈ convexHull ℝ (S : Set (Fin k → ℝ)) | φ x = M}
      = convexHull ℝ ((S.filter (fun v => φ v = M) : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  ext x;
  constructor <;> intro hx;
  · -- By definition of convex hull, we can write x as a convex combination of points in S.
    obtain ⟨w, hw⟩ : ∃ w : (Fin k → ℝ) → ℝ, (∀ v ∈ S, 0 ≤ w v) ∧ (∑ v ∈ S, w v = 1) ∧ x = ∑ v ∈ S, w v • v := by
      have := hx.1;
      rw [ mem_convexHull_iff_exists_fintype ] at this;
      obtain ⟨ ι, _, w, z, hw₁, hw₂, hw₃, rfl ⟩ := this; use fun v => ∑ i ∈ Finset.univ.filter ( fun i => z i = v ), w i; simp_all +decide [ Finset.sum_filter ] ;
      refine' ⟨ fun v hv => Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [ hw₁ i ], _, _ ⟩;
      · rw [ ← hw₂, Finset.sum_comm ] ; aesop;
      · simp +decide [ Finset.sum_comm, Finset.sum_smul ];
        exact Finset.sum_congr rfl fun i hi => by aesop;
    -- Since $\phi(x) = M$, we have $\sum_{v \in S} w(v) \phi(v) = M$.
    have h_sum : ∑ v ∈ S, w v * φ v = M := by
      simp_all +decide [ map_sum ];
    -- Since $\phi(v) \leq M$ for all $v \in S$, and $\sum_{v \in S} w(v) \phi(v) = M$, it follows that $w(v) = 0$ for all $v \in S$ such that $\phi(v) < M$.
    have h_zero : ∀ v ∈ S, φ v < M → w v = 0 := by
      intro v hv hv'; contrapose! h_sum;
      have h_sum_lt : ∑ v ∈ S, w v * φ v < ∑ v ∈ S, w v * M := by
        exact Finset.sum_lt_sum ( fun x hx => mul_le_mul_of_nonneg_left ( hM x hx ) ( hw.1 x hx ) ) ⟨ v, hv, mul_lt_mul_of_pos_left hv' ( lt_of_le_of_ne ( hw.1 v hv ) ( Ne.symm h_sum ) ) ⟩;
      simp_all +decide [ ← Finset.sum_mul _ _ _ ];
    rw [ convexHull_eq ];
    refine' ⟨ _, S.filter fun v => φ v = M, fun v => w v, fun v => v, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.centerMass ];
    · rw [ ← hw.2.1, Finset.sum_filter_of_ne ];
      exact fun v hv hv' => le_antisymm ( hM v hv ) ( le_of_not_gt fun hv'' => hv' <| h_zero v hv hv'' );
    · rw [ Finset.sum_filter_of_ne, Finset.sum_filter_of_ne ] <;> simp_all +decide;
      · exact fun v hv hv' hv'' => le_antisymm ( hM v hv ) ( le_of_not_gt fun hv''' => hv' <| h_zero v hv hv''' );
      · exact fun v hv hv' => le_antisymm ( hM v hv ) ( le_of_not_gt fun hv'' => hv' <| h_zero v hv hv'' );
  · refine' ⟨ convexHull_mono _ hx, _ ⟩;
    · grind;
    · rw [ convexHull_eq ] at hx;
      obtain ⟨ ι, t, w, z, hw₁, hw₂, hw₃, rfl ⟩ := hx; simp_all +decide [ Finset.centerMass ] ;
      rw [ ← Finset.sum_mul, hw₂, one_mul ]
```

```lean
/-
A linear functional that is constant `= M` on a set `T` is also constant `= M` on the
whole affine span of `T` (an affine functional is determined affinely).
-/
lemma eq_on_affineSpan_of_eq_on
    (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (M : ℝ) (T : Set (Fin k → ℝ))
    (hT : ∀ x ∈ T, φ x = M) :
    ∀ y ∈ affineSpan ℝ T, φ y = M := by
  intro y hy; induction hy using affineSpan_induction' ;
  · exact hT _ ‹_›;
  · simp_all +decide
```

```lean
/-
A vertex strictly below the maximum value `M` is **not** in the affine span of the
exposed face `{x | φ x = M}` of the polytope.  This is exactly the hypothesis required by
`coneComplex` / `coneSubdivision` to cone such a vertex over a far facet.
-/
lemma notMem_affineSpan_exposedFace
    (S : Finset (Fin k → ℝ)) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (M : ℝ) (v : Fin k → ℝ)
    (hv : φ v < M) :
    v ∉ affineSpan ℝ {x ∈ convexHull ℝ (S : Set (Fin k → ℝ)) | φ x = M} := by
  intro h;
  have h_affine_span : ∀ y ∈ affineSpan ℝ {x | x ∈ convexHull ℝ (S : Set (Fin k → ℝ)) ∧ φ x = M}, φ y = M := by
    apply eq_on_affineSpan_of_eq_on;
    aesop;
  linarith [ h_affine_span v h ]
```

```lean
/-
**Intersection of two exposed faces = exposed face of the sum.** If `M` (resp. `N`) is the
maximum of `φ` (resp. `ψ`) over the polytope `convexHull S`, then the intersection of the
two exposed faces is the convex hull of the vertices maximizing *both* functionals. This is
the engine for the intersection (glue-nicely) property of a regular triangulation: every
face there is an exposed face, and two exposed faces meet in the exposed face on their
common maximizing vertices.
-/
theorem exposedFace_inter_eq_convexHull_common_maximizers
    (S : Finset (Fin k → ℝ)) (φ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (M N : ℝ)
    (hM : ∀ v ∈ S, φ v ≤ M) (hN : ∀ v ∈ S, ψ v ≤ N) :
    {x ∈ convexHull ℝ (S : Set (Fin k → ℝ)) | φ x = M}
        ∩ {x ∈ convexHull ℝ (S : Set (Fin k → ℝ)) | ψ x = N}
      = convexHull ℝ
          ((S.filter (fun v => φ v = M ∧ ψ v = N) : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  have ineq := ( Submission.FamiliesOfMapsB01Facets.exposedFace_eq_convexHull_maximizers S ( φ + ψ ) ( M + N ) );
  convert ineq ( fun v hv => add_le_add ( hM v hv ) ( hN v hv ) ) using 1;
  · ext x;
    constructor <;> intro hx <;> simp_all +decide [ add_eq_zero_iff_of_nonneg ];
    have h_eq : ∀ x ∈ convexHull ℝ (S : Set (Fin k → ℝ)), φ x ≤ M ∧ ψ x ≤ N := by
      exact fun x hx => ⟨ sSup_image_convexHull S φ M hM x hx, sSup_image_convexHull S ψ N hN x hx ⟩;
    constructor <;> linarith [ h_eq x hx.1 ];
  · congr! 2;
    ext v; simp [hM, hN];
    exact fun hv => ⟨ fun h => by linarith, fun h => ⟨ by linarith [ hM v hv, hN v hv ], by linarith [ hM v hv, hN v hv ] ⟩ ⟩

end FamiliesOfMapsB01Facets
end Submission
```

# Unions of simplicial complexes
%%%
number := false
%%%


From `Union.lean`: the union of two simplicial complexes is again a simplicial
complex provided every cross pair of faces glues nicely — the missing
primitive for assembling a triangulation from triangulated pieces.

```lean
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
```

```lean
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
```

```lean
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
```

```lean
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
```

```lean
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
```

# Continuity of a single affine realization
%%%
number := false
%%%


From `Collapse.lean`: the affine extension over a single simplex, via
barycentric coordinates of an affine basis, is continuous. (The realization
actually used is glued from prescribed-value affine maps instead; see the
{ref "realization"}[realization chapter].)

```lean
open Set Finset
open scoped Topology BigOperators

namespace Submission
namespace FamiliesOfMapsB01Collapse

variable {k : ℕ}

/-
The affine extension over a single affinely-independent simplex is continuous:
for an `AffineBasis` `b` of (the affine span of) a simplex and any target assignment
`g : ι → ℝᵏ`, the map `q ↦ Σ_i (b.coord i q) • g i` is continuous.
-/
lemma continuous_affine_realization
    {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ (Fin k → ℝ)) (g : ι → (Fin k → ℝ)) :
    Continuous (fun q : (Fin k → ℝ) => ∑ i, (b.coord i q) • g i) := by
  convert ( continuous_finset_sum Finset.univ fun i _ => ( b.coord i ).continuous_of_finiteDimensional.smul continuous_const );
  · infer_instance;
  · exact fun _ _ => inferInstance

end FamiliesOfMapsB01Collapse
end Submission
```

# At most one extreme point per barycentric face
%%%
number := false
%%%


From `Fineness.lean`: the centroid of a face with at least two vertices is
never an extreme point, and a barycentric face contains at most one extreme
point of $`P` — a fineness property that the quantile construction's
mesh-based argument ended up not needing.

```lean
open Geometry Set
open scoped BigOperators Classical
open _root_.FamiliesOfMapsB01
open Submission.FamiliesOfMapsB01Bary

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

/-
The centroid of a face with at least two vertices is **not** an extreme point of any
convex set `P` containing the face: it is a convex combination, with strictly positive
weights, of two distinct points of `P`.
-/
lemma centroid_not_extreme_of_card_ge_two
    {P : Set (Fin k → ℝ)} (hPconv : Convex ℝ P)
    {σ : Finset (Fin k → ℝ)} (hσP : (σ : Set (Fin k → ℝ)) ⊆ P)
    (hcard : 2 ≤ σ.card)
    (hindep : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    Finset.centroid ℝ σ id ∉ Set.extremePoints ℝ P := by
  intro h;
  -- Write c = weighted average of q andcentroid(σ.erase q), both ∈ P, with strictly positive weights. Let q be any vertex of σ.
  obtain ⟨q, hq⟩ : ∃ q ∈ σ, q ≠ Finset.centroid ℝ (σ.erase q) id := by
    contrapose! hindep;
    -- If every vertex of σ is equal to the centroid of the rest, then σ is a degenerate simplex.
    have h_degenerate : ∀ q ∈ σ, q = Finset.centroid ℝ σ id := by
      intro q hq
      have h_eq : q = Finset.centroid ℝ (σ.erase q) id := hindep q hq
      have h_eq' : Finset.centroid ℝ σ id = (1 / σ.card : ℝ) • q + ((σ.card - 1) / σ.card : ℝ) • Finset.centroid ℝ (σ.erase q) id := by
        rw [ Finset.centroid_def, Finset.centroid_def ];
        rw [ Finset.affineCombination_eq_linear_combination, Finset.affineCombination_eq_linear_combination ];
        · rw [ ← Finset.insert_erase hq, Finset.sum_insert ( Finset.notMem_erase _ _ ) ] ; norm_num [ Finset.card_erase_of_mem hq, sub_div, ne_of_gt ( zero_lt_two.trans_le hcard ) ] ; ring;
          simp +decide [ Finset.smul_sum, smul_smul, mul_comm, ne_of_gt ( show 0 < σ.card - 1 from Nat.sub_pos_of_lt hcard ) ];
        · simp +decide [ Finset.centroidWeights, Finset.sum_ite, Finset.filter_ne', Finset.filter_eq', hq ];
          rw [ mul_inv_cancel₀ ( Nat.cast_ne_zero.mpr ( Nat.sub_ne_zero_of_lt hcard ) ) ];
        · simp +decide [ Finset.centroidWeights, Finset.sum_const, nsmul_eq_mul, ne_of_gt ( zero_lt_two.trans_le hcard ) ];
      rw [ h_eq', ← h_eq ];
      rw [ ← add_smul ] ; ring_nf ; norm_num [ show σ.card ≠ 0 by linarith ];
    exact absurd ( Finset.card_le_one.mpr fun x hx y hy => by rw [ h_degenerate x hx, h_degenerate y hy ] ) ( by linarith );
  have h_convex_comb : Finset.centroid ℝ σ id = (1 / σ.card : ℝ) • q + ((σ.card - 1) / σ.card : ℝ) • Finset.centroid ℝ (σ.erase q) id := by
    simp +decide [ Finset.centroid, Finset.sum_erase, hq.1 ];
    simp +decide [ Finset.affineCombination, Finset.centroidWeights, hq.1 ];
    simp +decide [ ← Finset.smul_sum, ← Finset.sum_smul, Nat.cast_sub ( show 1 ≤ σ.card from by linarith ), sub_div, ne_of_gt ( show 0 < σ.card from by linarith ) ];
    simp +decide [ sub_smul, smul_sub, ← smul_assoc, ne_of_gt ( show 0 < ( σ.card : ℝ ) from by positivity ), ne_of_gt ( show 0 < ( σ.card - 1 : ℝ ) from by exact sub_pos.mpr ( Nat.one_lt_cast.mpr hcard ) ) ];
    field_simp;
    rw [ show ( σ.card - 1 : ℝ ) / ( σ.card * ( σ.card - 1 ) ) = 1 / σ.card by rw [ div_eq_div_iff ] <;> nlinarith [ show ( σ.card : ℝ ) ≥ 2 by norm_cast ] ] ; ring;
  have h_convex_comb : Finset.centroid ℝ σ id ∈ openSegment ℝ q (Finset.centroid ℝ (σ.erase q) id) := by
    rw [h_convex_comb];
    refine' ⟨ 1 / σ.card, ( σ.card - 1 ) / σ.card, _, _, _ ⟩ <;> norm_num;
    · exact ⟨ q, hq.1 ⟩;
    · exact div_pos ( sub_pos.mpr ( Nat.one_lt_cast.mpr hcard ) ) ( Nat.cast_pos.mpr ( pos_of_gt hcard ) );
    · rw [ inv_eq_one_div, ← add_div, div_eq_iff ] <;> linarith [ show ( σ.card : ℝ ) ≥ 2 by norm_cast ];
  have h_convex_comb : q ∈ P ∧ Finset.centroid ℝ (σ.erase q) id ∈ P := by
    have h_convex_comb : Finset.centroid ℝ (σ.erase q) id ∈ convexHull ℝ (σ.erase q : Set (Fin k → ℝ)) := by
      convert Finset.centroid_mem_convexHull _ _;
      · infer_instance;
      · exact Finset.card_pos.mp ( by rw [ Finset.card_erase_of_mem hq.1 ] ; omega );
    exact ⟨ hσP hq.1, convexHull_min ( fun x hx => hσP <| Finset.mem_of_mem_erase hx ) hPconv h_convex_comb ⟩;
  have := h.2 h_convex_comb.1 h_convex_comb.2 ‹_›;
  norm_num [ ← this ] at *;
  tauto
```

```lean
/-
In a barycentric face, at most one vertex is an extreme point of `P`.
-/
lemma baryFace_extreme_card_le_one
    (K : SimplicialComplex ℝ (Fin k → ℝ))
    {P : Set (Fin k → ℝ)} (hPconv : Convex ℝ P)
    (hsub : ∀ σ ∈ K.faces, (σ : Set (Fin k → ℝ)) ⊆ P)
    {s : Finset (Fin k → ℝ)} (hs : s ∈ baryFaces K) :
    (s.filter (fun v => v ∈ Set.extremePoints ℝ P)).card ≤ 1 := by
  obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs;
  -- A vertex v ∈ s is the centroid of some σ ∈ ch. By centroid_not_extreme_of_card_ge_two (with σ ⊆ P from hsub since σ ∈ K.faces, and σ affinely independent from K.indep), if |σ| ≥ 2 then centroid σ is NOT an extreme point of P.
  have h_extreme_vertex : ∀ v ∈ ch.image (fun σ => Finset.centroid ℝ σ id), v ∈ Set.extremePoints ℝ P → ∃ σ ∈ ch, σ.card = 1 ∧ v = Finset.centroid ℝ σ id := by
    intro v hv hv_extreme
    obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ ∈ ch, v = Finset.centroid ℝ σ id := by
      aesop;
    by_cases hσ_card : 2 ≤ σ.card;
    · exact False.elim <| hv_extreme.2 |> fun h => centroid_not_extreme_of_card_ge_two hPconv ( hsub σ <| hch₁ hσ₁ ) hσ_card ( K.indep <| hch₁ hσ₁ ) <| by aesop;
    · exact ⟨ σ, hσ₁, le_antisymm ( not_lt.mp hσ_card ) ( Finset.card_pos.mpr ( by have := K.nonempty_of_mem_faces ( hch₁ hσ₁ ) ; aesop ) ), hσ₂ ⟩;
  -- Since ch is a chain under ⊆, it contains at most one singleton: two distinct singletons {a}, {b} are ⊆-incomparable, contradicting IsChain.
  have h_singleton_chain : ∀ σ₁ σ₂, σ₁ ∈ ch → σ₂ ∈ ch → σ₁.card = 1 → σ₂.card = 1 → σ₁ = σ₂ := by
    intros σ₁ σ₂ hσ₁ hσ₂ hσ₁_card hσ₂_card
    have h_singleton : ∃ a, σ₁ = {a} := by
      exact Finset.card_eq_one.mp hσ₁_card
    have h_singleton' : ∃ b, σ₂ = {b} := by
      exact Finset.card_eq_one.mp hσ₂_card
    obtain ⟨a, ha⟩ := h_singleton
    obtain ⟨b, hb⟩ := h_singleton';
    cases hch₂.total hσ₁ hσ₂ <;> aesop;
  refine' Finset.card_le_one.mpr _;
  grind

end FamiliesOfMapsB01
end Submission
```

# Helpers
%%%
number := false
%%%


`Helpers.lean` is an empty namespace, reserved by the project scaffolding:

```lean
namespace Submission.Helpers

end Submission.Helpers
```
