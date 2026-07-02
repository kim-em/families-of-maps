import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.Handles
import Submission.HandleFamily
import Submission.BiLipSlice
import Submission.LipschitzPOU
import Submission.BiLipReparam

/-!
# Reduction of Morrison–Walker B.0.1 to a reparametrisation existence statement

The benchmark conclusions (`continuous`, `biLipschitz`) ask for a homotopy
`F : I × P × X → T` from `f` to a family adapted to the cover `U` on each cell of a
polyhedral subdivision of the parameter polytope `P`, with support preserved both
globally and along boundary faces.

This file performs the **clean structural reduction**: every such `F` we ever need is of
the form
  `F (t, p, x) = f (u (t, p, x), x)`
for a continuous *reparametrisation of the parameter polytope*
  `u : C(I × P × X, P)`
which (1) starts at the identity, (2) is *face preserving* (maps every boundary
subpolyhedron into itself), and (3) at time `1` makes `f` adapted on each cell of a
subdivision.

Given such a `u`, **all four conjuncts of the continuous case are proved here**
(`continuous_of_reparam`):

* conjunct 1 (`F (0,·) = f`) is immediate from `u (0,·) = id`;
* conjunct 2 (adaptation) is exactly the adaptation hypothesis on `u`;
* conjunct 3 (global support preservation) holds for **any** `u` valued in `P`, because
  outside the support `f` is parameter independent;
* conjunct 4 (boundary support preservation) is exactly where face preservation of `u`
  is used: if `p ∈ Q` then `u (t,p,x) ∈ Q`, so the `Q`-support hypothesis on `f`
  controls `F`.

What remains genuinely hard is the *existence* of `u` (`reparam_exists`), the
Morrison–Walker general-position / handle construction (formula (B.1) in the paper):
choosing, in general position, face-preserving self-maps of `P` whose supports each
top cell meets in at most `k`, and gluing them with the partition of unity.  That is the
single isolated geometric core; it is stated below as `reparam_exists` and is the
remaining `sorry` on the continuous benchmark path.
-/

open Set unitInterval Geometry
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- **Geometric core of the continuous case (the one remaining hard input).**

There is a continuous reparametrisation `u : I × P × X → P` of the parameter polytope
which starts at the identity, makes `f` adapted to `U` on each cell of some polyhedral
subdivision of `P`, and maps every boundary subpolyhedron of `P` into itself.

This is the Morrison–Walker general-position handle construction (formula (B.1)). -/
theorem reparam_exists
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (f : C(P × X, T)) :
    ∃ u : C(I × P × X, P),
      (∀ p : P, ∀ x : X, u (0, p, x) = p) ∧
      (∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
          AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2))) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
          p ∈ Q → u (t, p, x) ∈ Q) := by
  have hPc : Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _
  obtain ⟨K, g, hface, hk⟩ := handle_family_exists hP U hUopen ρ hρ
  exact reparam_of_handles hPc U ρ hρ f K g hface hk

/-- **Structural reduction, continuous case.** Given the geometric core `reparam_exists`,
the four conjuncts of the continuous benchmark conclusion follow. -/
theorem continuous_of_reparam
    {P : Set (Fin k → ℝ)} [CompactSpace X]
    (U : ι → Set X)
    (f : C(P × X, T))
    (u : C(I × P × X, P))
    (hu0 : ∀ p : P, ∀ x : X, u (0, p, x) = p)
    (hadapt : ∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
        AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2)))
    (huface : ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
        p ∈ Q → u (t, p, x) ∈ Q) :
    ∃ F : C(I × P × X, T),
      (∀ p : P, ∀ x : X, F (0, p, x) = f (p, x)) ∧
      (∃ K : Subdivision P,
         ∀ D ∈ K.complex.facets,
            AdaptedTo U k
              (fun q : closedCell P D × X => F (1, q.1.1, q.2))) ∧
      (∀ S : Set X, Supported (f := f.toFun) S →
          Supported (fun q : (I × P) × X => F (q.1.1, q.1.2, q.2)) S) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q →
        ∀ S' : Set X,
          Supported (fun q : Q × X => f (q.1.1, q.2)) S' →
            Supported (fun q : (I × Q) × X => F (q.1.1, q.1.2.1, q.2)) S') := by
  refine ⟨⟨fun z => f (u z, z.2.2), ?_⟩, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro p x; simp [hu0 p x]
  · exact hadapt
  · intro S hS p p' x hx
    simp only [ContinuousMap.coe_mk]
    exact hS _ _ _ hx
  · intro Q hQ S' hS' p p' x hx
    simp only [ContinuousMap.coe_mk]
    have h1 : u (p.1, p.2.1, x) ∈ Q := huface Q hQ p.1 p.2.1 x p.2.2
    have h2 : u (p'.1, p'.2.1, x) ∈ Q := huface Q hQ p'.1 p'.2.1 x p'.2.2
    exact hS' ⟨_, h1⟩ ⟨_, h2⟩ x hx

/-- **Geometric core of the bi-Lipschitz case (the one remaining hard input).**

The same reparametrisation as in `reparam_exists`, but now additionally bundling each
time slice `x ↦ f (u (t,p,x), x)` as a homeomorphism `Slice (t,p) : X ≃ₜ T` that is
bi-Lipschitz with a uniform constant `L'`.  This is the bi-Lipschitz variant of the
Morrison–Walker construction: the slices stay homeomorphisms because the normal
derivative `∂u/∂x` is kept small (the cell decompositions are taken fine enough), so
the chain rule keeps each `F (t,p,·)` a bi-Lipschitz homeomorphism. -/
theorem reparam_biLip_exists
    {X T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace X]
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    {ι : Type*}
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (f : C(P × X, T))
    (slice : P → (X ≃ₜ T))
    (h_slice_eq : ∀ p : P, ∀ x : X, f (p, x) = slice p x)
    (L : NNReal)
    (hf_joint     : LipschitzWith L f.toFun)
    (hf_slice_inv : ∀ p : P, LipschitzWith L (slice p).symm) :
    ∃ u : C(I × P × X, P), ∃ L' : NNReal, ∃ Slice : I × P → (X ≃ₜ T),
      (∀ p : P, ∀ x : X, u (0, p, x) = p) ∧
      (∀ t : I, ∀ p : P, ∀ x : X, f (u (t, p, x), x) = Slice (t, p) x) ∧
      (∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
          AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2))) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
          p ∈ Q → u (t, p, x) ∈ Q) ∧
      (∀ tp : I × P, LipschitzWith L' (Slice tp)) ∧
      (∀ tp : I × P, LipschitzWith L' (Slice tp).symm) := by
  classical
  by_cases hcard : (activeIndices_finite ρ).toFinset.card ≤ k
  · -- Easy regime: at most `k` active cover indices.  The identity reparametrisation
    -- already works: adaptation is vacuous because the active sets cover `X`, and each
    -- slice is exactly `slice p`, which is uniformly bi-Lipschitz with constant `L`.
    have hcover : ∀ x : X, ∃ α ∈ (activeIndices_finite ρ).toFinset, x ∈ U α := by
      intro x
      have hsum : ∑ᶠ α, ρ α x = 1 := ρ.sum_eq_one (Set.mem_univ x)
      have hne : ∃ α, ρ α x ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have hz : ∑ᶠ α, ρ α x = 0 := by simp only [hcon, finsum_zero]
        rw [hsum] at hz
        exact one_ne_zero hz
      obtain ⟨α, hα⟩ := hne
      have hαf : ρ α ≠ 0 := fun h => hα (by simp [h])
      refine ⟨α, (Set.Finite.mem_toFinset _).mpr hαf, ?_⟩
      exact hρ α (subset_closure (Function.mem_support.mpr hα))
    refine ⟨⟨fun z => z.2.1, by fun_prop⟩, L, fun tp => slice tp.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x; rfl
    · intro t p x; exact h_slice_eq p x
    · refine ⟨(isPolyhedron_has_subdivision hP).some, ?_⟩
      intro D hD
      refine ⟨(activeIndices_finite ρ).toFinset, hcard, ?_⟩
      intro q q' x hx
      exfalso
      obtain ⟨α, hαA, hxα⟩ := hcover x
      exact hx (Set.mem_biUnion hαA hxα)
    · intro Q hQ t p x hp; exact hp
    · intro tp
      have hp : LipschitzWith L (fun x => f.toFun (tp.2, x)) := by
        simpa using hf_joint.comp (LipschitzWith.prodMk_left tp.2)
      have hfun : (fun x => f.toFun (tp.2, x)) = (slice tp.2 : X → T) := by
        funext x; exact h_slice_eq tp.2 x
      rw [hfun] at hp
      exact hp
    · intro tp; exact hf_slice_inv tp.2
  · exact reparam_biLip_exists_gt hP U hUopen ρ hρ f slice h_slice_eq L hf_joint hf_slice_inv hcard

/-- **Structural reduction, bi-Lipschitz case.** Given the geometric core
`reparam_biLip_exists`, the seven conjuncts of the bi-Lipschitz benchmark conclusion
follow. -/
theorem biLipschitz_of_reparam
    {X T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace X]
    {P : Set (Fin k → ℝ)} {ι : Type*}
    (U : ι → Set X)
    (f : C(P × X, T))
    (u : C(I × P × X, P))
    (L' : NNReal) (Slice : I × P → (X ≃ₜ T))
    (hu0 : ∀ p : P, ∀ x : X, u (0, p, x) = p)
    (hsliceEq : ∀ t : I, ∀ p : P, ∀ x : X, f (u (t, p, x), x) = Slice (t, p) x)
    (hadapt : ∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
        AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2)))
    (huface : ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
        p ∈ Q → u (t, p, x) ∈ Q)
    (hLip : ∀ tp : I × P, LipschitzWith L' (Slice tp))
    (hLipinv : ∀ tp : I × P, LipschitzWith L' (Slice tp).symm) :
    ∃ F : C(I × P × X, T), ∃ L'' : NNReal, ∃ Slice' : I × P → (X ≃ₜ T),
      (∀ p : P, ∀ x : X, F (0, p, x) = f (p, x)) ∧
      (∀ t : I, ∀ p : P, ∀ x : X, F (t, p, x) = Slice' (t, p) x) ∧
      (∃ K : Subdivision P,
         ∀ D ∈ K.complex.facets,
            AdaptedTo U k
              (fun q : closedCell P D × X => F (1, q.1.1, q.2))) ∧
      (∀ S : Set X, Supported (f := f.toFun) S →
          Supported (fun q : (I × P) × X => F (q.1.1, q.1.2, q.2)) S) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q →
        ∀ S' : Set X,
          Supported (fun q : Q × X => f (q.1.1, q.2)) S' →
            Supported (fun q : (I × Q) × X => F (q.1.1, q.1.2.1, q.2)) S') ∧
      (∀ tp : I × P, LipschitzWith L'' (Slice' tp)) ∧
      (∀ tp : I × P, LipschitzWith L'' (Slice' tp).symm) := by
  refine ⟨⟨fun z => f (u z, z.2.2), by fun_prop⟩, L', Slice, ?_, ?_, hadapt, ?_, ?_, hLip, hLipinv⟩
  · intro p x; simp [hu0 p x]
  · intro t p x; simp only [ContinuousMap.coe_mk]; exact hsliceEq t p x
  · intro S hS p p' x hx; simp only [ContinuousMap.coe_mk]; exact hS _ _ _ hx
  · intro Q hQ S' hS' p p' x hx
    simp only [ContinuousMap.coe_mk]
    exact hS' ⟨_, huface Q hQ p.1 p.2.1 x p.2.2⟩ ⟨_, huface Q hQ p'.1 p'.2.1 x p'.2.2⟩ x hx

end FamiliesOfMapsB01
end Submission
