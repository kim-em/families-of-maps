import Mathlib
import ChallengeDeps

/-!
# Foundational facet / exposed-face infrastructure for polytope triangulation

Solver-owned reusable infrastructure toward the triangulation-existence blocker
(`polytope_flat_has_subdivision` in `Submission/Triangulation.lean`).

The classical *pulling triangulation* cones a chosen vertex over the facets of a
polytope.  Mathlib lacks any facet/boundary-complex API, so we build the pieces here.

The first, fully classical, building block: for a finite vertex set `S` and a linear
functional `φ`, the exposed face `{x ∈ convexHull S | φ x = M}` (where `M` is the maximum
of `φ` over the polytope) equals the convex hull of the *maximizing vertices*
`{v ∈ S | φ v = M}`.  This is the engine that produces facets (as exposed faces) with an
explicit vertex description, which the cone machinery (`Submission/Cone.lean`) consumes.
-/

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