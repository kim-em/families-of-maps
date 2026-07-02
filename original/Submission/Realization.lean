import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.Regular

/-!
# Affine realization of a vertex labelling over a subdivision

Given a polyhedral subdivision `K` of a convex polytope `P ⊆ ℝᵏ` and a *labelling*
`lbl : ℝᵏ → ℝᵏ` of points (only its values on vertices of `K` matter), the **affine
realization** of `lbl` is the continuous self-map `G : P → P` obtained by extending `lbl`
affinely over each simplex of `K` (linear interpolation in barycentric coordinates) and
gluing the pieces.  The pieces agree on overlaps (affine maps agreeing on the common
vertices agree on the affine span of the overlap), so the glued map is continuous.

The single clean property recorded is the **carrier-hull bound**: whenever `p` lies in the
closed simplex `convexHull σ` of a face `σ`, the value `G p` lies in `convexHull (lbl '' σ)`.
This yields both constancy (if `lbl` is constant on `σ` then `G` is constant on
`convexHull σ`) and face preservation (if `lbl` sends vertices of a face into a convex
boundary subpolyhedron `F` then `G` maps that face into `F`).

This is foundational infrastructure absent from Mathlib.
-/

open Set Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

/-
A real affine functional taking prescribed values on an affinely independent finite set
`σ` (extend the linearly-independent `vsub` family to a functional, then translate).
-/
lemma exists_affineMap_real_eqOn (σ : Finset (Fin k → ℝ))
    (hσ : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    (c : (Fin k → ℝ) → ℝ) :
    ∃ a : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∀ q ∈ σ, a q = c q := by
  by_cases hσ' : σ.Nonempty;
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀ ∈ σ, True := by
      exact ⟨ hσ'.choose, hσ'.choose_spec, trivial ⟩;
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ q ∈ σ, q ≠ p₀ → ψ (q - p₀) = c q - c p₀ := by
      have h_lin_ind : LinearIndependent ℝ (fun i : {x : σ // x ≠ ⟨p₀, hp₀.1⟩} => (i : Fin k → ℝ) - p₀) := by
        have := hσ;
        rw [ affineIndependent_iff_linearIndependent_vsub ] at this;
        convert this;
      have := @FamiliesOfMapsB01Regular.exists_linearMap_eq_on;
      convert this ( fun i : { x : σ // x ≠ ⟨ p₀, hp₀.1 ⟩ } => ( i : Fin k → ℝ ) - p₀ ) h_lin_ind ( fun i => c i - c p₀ ) using 1;
      ext; simp +decide [ Subtype.ext_iff ] ;
    refine' ⟨ ψ.toAffineMap + AffineMap.const ℝ _ ( c p₀ - ψ p₀ ), fun q hq => _ ⟩ ; by_cases hq₀ : q = p₀ <;> simp_all +decide [ sub_eq_iff_eq_add ];
  · exact ⟨ 0, by aesop ⟩

/-- An affine self-map of `ℝᵏ` taking prescribed values `lbl` on an affinely independent
finite set `σ` (apply `exists_affineMap_real_eqOn` coordinatewise and bundle with
`AffineMap.pi`). -/
lemma exists_affineMap_eqOn (σ : Finset (Fin k → ℝ))
    (hσ : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    (lbl : (Fin k → ℝ) → (Fin k → ℝ)) :
    ∃ A : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ), ∀ q ∈ σ, A q = lbl q := by
  choose a ha using fun j : Fin k =>
    exists_affineMap_real_eqOn σ hσ (fun p => lbl p j)
  exact ⟨AffineMap.pi a, fun q hq => funext fun j => ha j q hq⟩

/-
**Affine realization of a vertex labelling.** For a subdivision `K` of a convex
polytope `P` and a labelling `lbl` whose values on every vertex of `K` lie in `P`, there is
a continuous self-map `G : P → P` such that on every closed simplex `convexHull σ` of `K`,
`G` takes values in `convexHull (lbl '' σ)`.
-/
theorem realization_exists
    {P : Set (Fin k → ℝ)} (hP : Convex ℝ P) (K : Subdivision P)
    (lbl : (Fin k → ℝ) → (Fin k → ℝ))
    (hlbl : ∀ σ ∈ K.complex.faces, ∀ q ∈ σ, lbl q ∈ P) :
    ∃ G : C(P, P), ∀ σ ∈ K.complex.faces, ∀ p : P,
      (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) →
      (G p : Fin k → ℝ) ∈ convexHull ℝ (lbl '' (σ : Set (Fin k → ℝ))) := by
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : P → (Fin k → ℝ), (∀ σ ∈ K.complex.faces, ∀ p : P, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) → G₀ p ∈ convexHull ℝ (lbl '' (σ : Set (Fin k → ℝ)))) ∧ Continuous G₀ := by
    have h_affine_maps : ∀ σ ∈ K.complex.faces, ∃ A : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ), ∀ q ∈ σ, A q = lbl q := by
      intro σ hσ;
      apply exists_affineMap_eqOn;
      grind +suggestions;
    choose! A hA using h_affine_maps;
    -- By the properties of the convex hull and the definition of `A`, we have that for any `σ ∈ K.complex.faces` and `p : P`, if `p ∈ convexHull ℝ σ`, then `A σ p ∈ convexHull ℝ (lbl '' σ)`.
    have h_convex_hull : ∀ σ ∈ K.complex.faces, ∀ p : P, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) → (A σ p : Fin k → ℝ) ∈ convexHull ℝ (lbl '' (σ : Set (Fin k → ℝ))) := by
      intros σ hσ p hp
      have h_convex_hull : (A σ p : Fin k → ℝ) ∈ convexHull ℝ (A σ '' (σ : Set (Fin k → ℝ))) := by
        convert AffineMap.image_convexHull ( A σ ) ( σ : Set ( Fin k → ℝ ) ) ▸ Set.mem_image_of_mem _ hp using 1;
      convert h_convex_hull using 1;
      exact congr_arg _ ( Set.image_congr fun x hx => hA σ hσ x hx ▸ rfl );
    obtain ⟨G₀, hG₀⟩ : ∃ G₀ : P → (Fin k → ℝ), (∀ σ ∈ K.complex.faces, ∀ p : P, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) → G₀ p = (A σ p : Fin k → ℝ)) ∧ Continuous G₀ := by
      have h_agree : ∀ σ τ : Finset (Fin k → ℝ), σ ∈ K.complex.faces → τ ∈ K.complex.faces → ∀ p : P, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) → (p : Fin k → ℝ) ∈ convexHull ℝ (τ : Set (Fin k → ℝ)) → (A σ p : Fin k → ℝ) = (A τ p : Fin k → ℝ) := by
        intros σ τ hσ hτ p hpσ hpτ
        have h_eq : Set.EqOn (A σ) (A τ) (σ ∩ τ : Set (Fin k → ℝ)) := by
          intro q hq; aesop;
        have h_eq_affine : Set.EqOn (A σ) (A τ) (affineSpan ℝ (σ ∩ τ : Set (Fin k → ℝ))) := by
          apply_rules [ AffineMap.eqOn_affineSpan ];
        apply h_eq_affine;
        have h_eq_affine : (p : Fin k → ℝ) ∈ convexHull ℝ (σ ∩ τ : Set (Fin k → ℝ)) := by
          apply K.complex.inter_subset_convexHull hσ hτ;
          exact ⟨ hpσ, hpτ ⟩;
        exact convexHull_subset_affineSpan _ h_eq_affine
      have h_cover : ∀ p : P, ∃ σ ∈ K.complex.faces, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
        intro p
        have h_p_in_space : (p : Fin k → ℝ) ∈ K.complex.space := by
          exact K.space_eq.symm ▸ p.2;
        exact Set.mem_iUnion₂.mp h_p_in_space |> fun ⟨ σ, hσ₁, hσ₂ ⟩ => ⟨ σ, hσ₁, hσ₂ ⟩;
      choose! σ hσ₁ hσ₂ using h_cover;
      refine' ⟨ fun p => ( A ( σ p ) p : Fin k → ℝ ), _, _ ⟩;
      · exact fun σ' hσ' p hp => h_agree _ _ ( hσ₁ p ) hσ' p ( hσ₂ p ) hp;
      · have h_locally_finite : LocallyFinite (fun σ : K.complex.faces => {p : P | (p : Fin k → ℝ) ∈ convexHull ℝ (σ.val : Set (Fin k → ℝ))}) := by
          have h_finite : Finite K.complex.faces := by
            exact Set.Finite.to_subtype K.faces_finite;
          grind +suggestions;
        apply_rules [ h_locally_finite.continuous, continuousOn_iff_continuous_restrict.mpr ];
        · exact Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨ ⟨ σ p, hσ₁ p ⟩, hσ₂ p ⟩;
        · intro σ;
          exact IsClosed.preimage ( continuous_subtype_val ) ( show IsClosed ( convexHull ℝ ( σ.val : Set ( Fin k → ℝ ) ) ) from by exact ( IsCompact.isClosed <| by exact ( (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ) ) ) );
        · intro i;
          refine' ContinuousOn.congr _ _;
          use fun p => ( A i.val p : Fin k → ℝ );
          · exact Continuous.continuousOn ( by exact Continuous.comp ( A i |>.continuous_of_finiteDimensional ) continuous_subtype_val );
          · intro p hp; specialize h_agree ( σ p ) i.val ( hσ₁ p ) i.2 p; aesop;
    exact ⟨ G₀, fun σ hσ p hp => hG₀.1 σ hσ p hp ▸ h_convex_hull σ hσ p hp, hG₀.2 ⟩;
  have hG₀_P : ∀ p : P, G₀ p ∈ P := by
    intro p
    obtain ⟨σ, hσ⟩ : ∃ σ ∈ K.complex.faces, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
      have h_space : p.val ∈ K.complex.space := by
        exact K.space_eq.symm ▸ p.2;
      exact Set.mem_iUnion₂.mp h_space |> fun ⟨ σ, hσ₁, hσ₂ ⟩ => ⟨ σ, hσ₁, hσ₂ ⟩;
    exact hG₀.1 σ hσ.1 p hσ.2 |> fun h => convexHull_min ( Set.image_subset_iff.mpr fun q hq => hlbl σ hσ.1 q hq ) hP h;
  exact ⟨ ⟨ fun p => ⟨ G₀ p, hG₀_P p ⟩, by continuity ⟩, hG₀.1 ⟩

end FamiliesOfMapsB01
end Submission