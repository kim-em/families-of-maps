import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.Realization
import Submission.HandleConstruction
import Submission.Fine
import Submission.Quantile

/-!
# Assembly of the cumulative-mass ("quantile") labelling family

This file assembles `labellings_exist` (the remaining geometric core of the continuous case
of Morrison–Walker B.0.1, `> k` regime) from the infrastructure in `Submission/Fine.lean`
(arbitrarily fine subdivisions) and `Submission/Quantile.lean` (the cumulative-mass
labelling core).

Construction (see `PLAN.md`, continuation #32): fix a coarse subdivision `T₀` of `P`.  Each
*active* cover index `α` gets a distinct threshold `t α ∈ (0,1)`.  A point `q` lying in a
coarse simplex `σ` of `T₀` with barycentric weights `w` is labelled by the *quantile vertex*
`quantileV σ w (t α)` — the vertex at which the cumulative weight (in a fixed global order)
first reaches `t α`.  Taking `K` to be a sufficiently fine iterated barycentric refinement of
`T₀` makes each cumulative-weight coordinate oscillate by less than the threshold gap on any
top cell, so at most `k` of the labellings vary on any cell.
-/

open Set Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01
open Submission.Quantile Submission.Fine

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

/-
**Barycentric coordinate affine maps.**  For an affinely independent finset `σ`, there
are affine functionals `W u : ℝᵏ →ᵃ ℝ` (one per `u`) whose values on the convex hull of `σ`
are exactly the (nonnegative, sum-one) barycentric coordinates that reconstruct the point.
-/
lemma exists_baryAffine (σ : Finset (Fin k → ℝ))
    (hσ : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    ∃ W : (Fin k → ℝ) → ((Fin k → ℝ) →ᵃ[ℝ] ℝ),
      ∀ q : Fin k → ℝ, q ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) →
        (∀ u ∈ σ, 0 ≤ W u q) ∧ (∑ u ∈ σ, W u q = 1) ∧ (∑ u ∈ σ, W u q • u = q) := by
  choose! W hW using fun u => exists_affineMap_real_eqOn σ hσ ( fun p => if p = u then 1 else 0 );
  refine' ⟨ W, fun q hq => _ ⟩;
  rw [ mem_convexHull_iff_exists_fintype ] at hq;
  obtain ⟨ ι, x, w, z, hw, hw', hz, rfl ⟩ := hq;
  -- By definition of $W$, we know that $(W u) (∑ i, w i • z i) = ∑ i, w i • (W u) (z i)$.
  have hW_sum : ∀ u ∈ σ, (W u) (∑ i, w i • z i) = ∑ i, w i • (W u) (z i) := by
    intro u hu;
    have hW_sum : ∀ (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (s : Finset ι) (w : ι → ℝ) (z : ι → (Fin k → ℝ)), (∑ i ∈ s, w i = 1) → f (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i • f (z i) := by
      intros f s w z hw; exact (by
      rw [ f.decomp ];
      simp +decide [ mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw ]);
    exact hW_sum _ Finset.univ _ _ hw';
  simp_all +decide [ Finset.sum_ite, Finset.filter_eq', Finset.filter_ne' ];
  refine' ⟨ fun u hu => Finset.sum_nonneg fun i hi => hw i, _, _ ⟩;
  · rw [ ← hw', Finset.sum_fiberwise_of_maps_to ] ; aesop;
  · rw [ Finset.sum_congr rfl fun u hu => by rw [ Finset.sum_filter ] ];
    simp +decide [ Finset.sum_comm, Finset.sum_smul ];
    exact Finset.sum_congr rfl fun _ _ => if_pos ( hz _ )

open Classical in
/-- The chosen barycentric-coordinate affine maps for a face `σ` (junk `0` if `σ` is not
affinely independent). -/
noncomputable def Wf (σ : Finset (Fin k → ℝ)) : (Fin k → ℝ) → ((Fin k → ℝ) →ᵃ[ℝ] ℝ) :=
  if h : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)) then
    Classical.choose (exists_baryAffine σ h)
  else fun _ => 0

lemma Wf_spec (σ : Finset (Fin k → ℝ))
    (hσ : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    {q : Fin k → ℝ} (hq : q ∈ convexHull ℝ (σ : Set (Fin k → ℝ))) :
    (∀ u ∈ σ, 0 ≤ Wf σ u q) ∧ (∑ u ∈ σ, Wf σ u q = 1) ∧ (∑ u ∈ σ, Wf σ u q • u = q) := by
  unfold Wf
  rw [dif_pos hσ]
  exact Classical.choose_spec (exists_baryAffine σ hσ) q hq

/-
An affine functional on `ℝⁿ` is Lipschitz.
-/
lemma affineMap_real_lipschitz (A : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |A x - A y| ≤ C * ‖x - y‖ := by
  -- The linear part of an affine map is Lipschitz.
  have h_linear_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin k → ℝ, |A.linear (x - y)| ≤ C * ‖x - y‖ := by
    have := A.linear.toContinuousLinearMap.bound;
    exact ⟨ this.choose, this.choose_spec.1.le, fun x y => this.choose_spec.2 _ ⟩;
  convert h_linear_lipschitz using 6;
  rw [ A.decomp, A.decomp ] ; norm_num

/-
**Cumulative-weight Lipschitz bound (one face).**  As a function of the evaluation point,
the cumulative weight `cumWeight σ (Wf σ · q) v` is Lipschitz with a constant depending only
on `σ`.
-/
lemma cumWeight_lipschitz (σ : Finset (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin k → ℝ) (x y : Fin k → ℝ),
      |cumWeight σ (fun u => Wf σ u x) v - cumWeight σ (fun u => Wf σ u y) v|
        ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ σ, ∀ x y, |(Wf σ u) x - (Wf σ u) y| ≤ C * ‖x - y‖ := by
    have h_lip : ∀ u ∈ σ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |(Wf σ u) x - (Wf σ u) y| ≤ C * ‖x - y‖ := by
      exact fun u hu => affineMap_real_lipschitz _;
    choose! C hC₁ hC₂ using h_lip;
    exact ⟨ ∑ u ∈ σ, C u, Finset.sum_nonneg fun u hu => hC₁ u hu, fun u hu x y => le_trans ( hC₂ u hu x y ) ( mul_le_mul_of_nonneg_right ( Finset.single_le_sum ( fun u _ => hC₁ u ‹_› ) hu ) ( norm_nonneg _ ) ) ⟩;
  refine' ⟨ ∑ u ∈ σ, C, Finset.sum_nonneg fun u hu => hC.1, fun v x y => _ ⟩;
  rw [ Finset.sum_mul _ _ _ ];
  refine' le_trans _ ( Finset.sum_le_sum fun u hu => hC.2 u hu x y );
  unfold cumWeight; simp +decide [ Finset.sum_ite ] ;
  exact le_trans ( by rw [ ← Finset.sum_sub_distrib ] ) ( Finset.abs_sum_le_sum_abs _ _ |> le_trans <| Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ ) fun _ _ _ => abs_nonneg _ )

/-
**Global cumulative-weight Lipschitz bound.**  Over the finitely many faces of a fixed
subdivision `T₀`, there is a uniform Lipschitz constant for all the cumulative-weight
coordinate functions.
-/
lemma exists_global_cumWeight_lipschitz {P : Set (Fin k → ℝ)} (T₀ : Subdivision P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ T₀.complex.faces, ∀ (v : Fin k → ℝ) (x y : Fin k → ℝ),
      |cumWeight σ (fun u => Wf σ u x) v - cumWeight σ (fun u => Wf σ u y) v|
        ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ σ ∈ T₀.complex.faces, ∀ v x y, |cumWeight σ (fun u => Wf σ u x) v - cumWeight σ (fun u => Wf σ u y) v| ≤ C * ‖x - y‖ := by
    have h_lipschitz : ∀ σ ∈ T₀.complex.faces, ∃ C : ℝ, ∀ v x y, |cumWeight σ (fun u => Wf σ u x) v - cumWeight σ (fun u => Wf σ u y) v| ≤ C * ‖x - y‖ := by
      intro σ hσ
      have := cumWeight_lipschitz σ
      aesop;
    choose! C hC using h_lipschitz;
    use sSup (Set.image C (T₀.faces_finite.toFinset));
    exact fun σ hσ v x y => le_trans ( hC σ hσ v x y ) ( mul_le_mul_of_nonneg_right ( le_csSup ( by exact Set.Finite.bddAbove ( Set.toFinite _ ) ) ( Set.mem_image_of_mem _ ( by simpa using hσ ) ) ) ( norm_nonneg _ ) );
  exact ⟨ Max.max C 0, le_max_right _ _, fun σ hσ v x y => le_trans ( hC σ hσ v x y ) ( mul_le_mul_of_nonneg_right ( le_max_left _ _ ) ( norm_nonneg _ ) ) ⟩

/-
**Iterated refinement.**  Every face of the `r`-fold barycentric subdivision of `S` lies
in the convex hull of a single face of `S`.
-/
lemma face_subset_coarse_hull {P : Set (Fin k → ℝ)} (S : Subdivision P) :
    ∀ (r : ℕ) (s : Finset (Fin k → ℝ)), s ∈ (barySub^[r] S).complex.faces →
      ∃ σ ∈ S.complex.faces, (s : Set (Fin k → ℝ)) ⊆ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
  intro r s hs;
  induction' r with r ih generalizing s <;> simp_all +decide [ Function.iterate_succ_apply' ];
  · exact ⟨ s, hs, subset_convexHull ℝ _ ⟩;
  · obtain ⟨τ, hτ⟩ : ∃ τ ∈ (barySub^[r] S).complex.faces, (s : Set (Fin k → ℝ)) ⊆ convexHull ℝ (τ : Set (Fin k → ℝ)) := by
      have := baryFaces_subset_face_hull (barySub^[r] S).complex hs; aesop;
    obtain ⟨ σ, hσ₁, hσ₂ ⟩ := ih τ hτ.1;
    exact ⟨ σ, hσ₁, hτ.2.trans ( convexHull_min hσ₂ ( convex_convexHull ℝ _ ) ) ⟩

/-
**Quantile depends only on the filter.**  If the two weight functions induce the same
threshold-reaching predicate on `T`, they pick the same quantile vertex.
-/
lemma quantileV_filter_congr (T : Finset (Fin k → ℝ)) (w w' : (Fin k → ℝ) → ℝ) (t : ℝ)
    (h : ∀ v ∈ T, (t ≤ cumWeight T w v) ↔ (t ≤ cumWeight T w' v)) :
    quantileV T w t = quantileV T w' t := by
  unfold quantileV;
  congr! 2;
  congr! 1;
  · exact congr_arg _ ( Finset.filter_congr fun x hx => h x hx );
  · exact Finset.filter_congr h

/-
**Support inside a subface.**  If `q ∈ convexHull δ` for `δ ⊆ σ` (both faces of the same
complex, hence affinely independent), then the barycentric weights of `q` with respect to `σ`
vanish off `δ` and agree with those for `δ` on `δ`.
-/
lemma Wf_eq_on_subface {σ δ : Finset (Fin k → ℝ)}
    (hσ : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    (hδ : AffineIndependent ℝ ((↑) : δ → (Fin k → ℝ)))
    (hδσ : δ ⊆ σ) {q : Fin k → ℝ} (hq : q ∈ convexHull ℝ (δ : Set (Fin k → ℝ))) :
    (∀ u ∈ σ, u ∉ δ → Wf σ u q = 0) ∧ (∀ u ∈ δ, Wf σ u q = Wf δ u q) := by
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : (Fin k → ℝ) → ℝ, (∀ u ∈ σ, 0 ≤ w₁ u) ∧ (∑ u ∈ σ, w₁ u = 1) ∧ (∑ u ∈ σ, w₁ u • u = q) ∧ (∀ u ∈ σ, u ∉ δ → w₁ u = 0) ∧ (∀ u ∈ δ, w₁ u = Wf δ u q) := by
    refine' ⟨ fun u => if u ∈ δ then Wf δ u q else 0, _, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.sum_ite ];
    · intro u hu; split_ifs <;> simp_all +decide [ Wf_spec δ hδ ] ;
    · rw [ Finset.inter_eq_right.mpr hδσ ] ; exact Wf_spec δ hδ hq |>.2.1;
    · rw [ Finset.inter_eq_right.mpr hδσ ];
      exact Wf_spec δ hδ hq |>.2.2;
  have hw₁_eq : ∀ u ∈ σ, w₁ u = Wf σ u q := by
    have hqσ : q ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
      exact convexHull_mono hδσ hq
    apply weights_unique hσ;
    · exact hw₁.2.1;
    · exact Wf_spec σ hσ hqσ |>.2.1;
    · have := Wf_spec σ hσ hqσ; aesop;
  grind

/-
**Consistency of the quantile labelling.**  For `q` lying in the convex hulls of two faces
`σ`, `σ'` of the complex of `T₀`, the quantile vertex computed in `σ` equals the one computed
in `σ'`.  (Both equal the quantile computed in the common subface `σ ∩ σ'`.)
-/
lemma quantile_consistent {P : Set (Fin k → ℝ)} (T₀ : Subdivision P)
    {σ σ' : Finset (Fin k → ℝ)} (hσ : σ ∈ T₀.complex.faces) (hσ' : σ' ∈ T₀.complex.faces)
    {q : Fin k → ℝ} (hqσ : q ∈ convexHull ℝ (σ : Set (Fin k → ℝ)))
    (hqσ' : q ∈ convexHull ℝ (σ' : Set (Fin k → ℝ)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    quantileV σ (fun u => Wf σ u q) t = quantileV σ' (fun u => Wf σ' u q) t := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Finset (Fin k → ℝ), δ ⊆ σ ∧ δ ⊆ σ' ∧ q ∈ convexHull ℝ (δ : Set (Fin k → ℝ)) ∧ δ ∈ T₀.complex.faces := by
    have h_inter : q ∈ convexHull ℝ ((σ ∩ σ' : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
      convert T₀.complex.inter_subset_convexHull hσ hσ' ⟨ hqσ, hqσ' ⟩ using 1;
      norm_num [ Finset.coe_inter ];
    by_cases hδ_empty : (σ ∩ σ' : Finset (Fin k → ℝ)).Nonempty;
    · exact ⟨ _, Finset.inter_subset_left, Finset.inter_subset_right, h_inter, T₀.complex.down_closed hσ ( Finset.inter_subset_left ) hδ_empty ⟩;
    · simp_all +decide [ Finset.not_nonempty_iff_eq_empty.mp hδ_empty ];
  have h_eq : quantileV σ (fun u => Wf σ u q) t = quantileV δ (fun u => Wf σ u q) t := by
    apply quantileV_eq_of_support_subset hδ.1 (fun u => Wf σ u q) t ht0 ht1 (fun u hu => (Wf_spec σ (T₀.complex.indep hσ) hqσ).1 u hu) (by
    exact Wf_spec σ ( T₀.complex.indep hσ ) hqσ |>.2.1) (by
    contrapose! hδ; aesop;) (by
    have := Wf_eq_on_subface ( T₀.complex.indep hσ ) ( T₀.complex.indep hδ.2.2.2 ) hδ.1 hδ.2.2.1; aesop;)
  have h_eq' : quantileV σ' (fun u => Wf σ' u q) t = quantileV δ (fun u => Wf σ' u q) t := by
    apply quantileV_eq_of_support_subset hδ.2.1 (fun u => Wf σ' u q) t ht0 ht1;
    · have := Wf_spec σ' ( T₀.complex.indep hσ' ) hqσ' ; aesop;
    · have := Wf_spec σ' ( T₀.complex.indep hσ' ) hqσ';
      exact this.2.1;
    · contrapose! ht0; aesop;
    · apply (Wf_eq_on_subface (T₀.complex.indep hσ') (T₀.complex.indep hδ.2.2.2) hδ.2.1 hδ.2.2.1).left;
  convert quantileV_filter_congr δ ( fun u => Wf σ u q ) ( fun u => Wf δ u q ) t _ using 1;
  · convert quantileV_filter_congr δ ( fun u => Wf σ' u q ) ( fun u => Wf δ u q ) t _ using 1;
    intro v hv; rw [ cumWeight, cumWeight ] ; simp +decide [ Finset.sum_filter, hv ] ;
    have := Wf_eq_on_subface ( T₀.complex.indep hσ' ) ( T₀.complex.indep hδ.2.2.2 ) hδ.2.1 hδ.2.2.1; aesop;
  · intro v hv; rw [ cumWeight, cumWeight ] ;
    rw [ Finset.sum_congr rfl fun u hu => Wf_eq_on_subface ( T₀.complex.indep hσ ) ( T₀.complex.indep hδ.2.2.2 ) hδ.1 hδ.2.2.1 |>.2 u ( Finset.mem_filter.mp hu |>.1 ) ]

/-- The cumulative weight at the lexicographically greatest vertex of `σ` is the total weight. -/
lemma cumWeight_lex_top {σ : Finset (Fin k → ℝ)} {w : (Fin k → ℝ) → ℝ} {vmax : Fin k → ℝ}
    (hmax : ∀ u ∈ σ, toLex u ≤ toLex vmax) :
    cumWeight σ w vmax = ∑ u ∈ σ, w u := by
  unfold cumWeight
  rw [Finset.filter_true_of_mem]
  exact fun u hu => hmax u hu

/-
**Abstract counting bound (general position of thresholds).**  If each index `α ∈ A`
"straddles" some `v ∈ V` (its threshold `t α` separates the values of `g v` over the finite
set `D`), the values of `g v` over `D` oscillate by less than the threshold gap, and the
thresholds of distinct indices in `A` are at least `gap` apart, then `A` injects into `V`.
-/
lemma straddle_count {κ : Type*} (D V : Finset (Fin k → ℝ)) (A : Finset κ)
    (g : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) (t : κ → ℝ) (gap C ε : ℝ)
    (hCε : C * ε < gap)
    (hosc : ∀ (v : Fin k → ℝ), ∀ q ∈ D, ∀ q' ∈ D, |g v q - g v q'| ≤ C * ε)
    (hstr : ∀ α ∈ A, ∃ v ∈ V, (∃ q ∈ D, g v q < t α) ∧ (∃ q' ∈ D, t α ≤ g v q'))
    (hsep : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → gap ≤ |t α - t β|) :
    A.card ≤ V.card := by
  choose! v hv hv' hv'' using hstr;
  have h_inj : ∀ α β, α ∈ A → β ∈ A → α ≠ β → v α ≠ v β := by
    simp_all +decide [ abs_le ];
    grind;
  exact Finset.card_le_card ( show A.image v ⊆ V from Finset.image_subset_iff.mpr hv ) |> le_trans ( by rw [ Finset.card_image_of_injOn fun α hα β hβ h => by contrapose! h; exact h_inj α β hα hβ h ] )

/-
**Condition (1): the labelling stays in `P`.**
-/
lemma quantile_cond1 {P : Set (Fin k → ℝ)} (T₀ : Subdivision P) (r : ℕ)
    {ι : Type*} (active : Finset ι) (t : ι → ℝ)
    (cf : (Fin k → ℝ) → Finset (Fin k → ℝ))
    (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (hcf : ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)))
    (htrange : ∀ α ∈ active, 0 < t α ∧ t α < 1)
    (hlblA : ∀ α ∈ active, ∀ q ∈ P, lbl α q = quantileV (cf q) (fun u => Wf (cf q) u q) (t α))
    (hlblImem : ∀ α, α ∉ active → ∀ q : Fin k → ℝ, lbl α q ∈ P) :
    ∀ α, ∀ s ∈ (barySub^[r] T₀).complex.faces, ∀ q ∈ s, lbl α q ∈ P := by
  intro α s hs q hq;
  -- First, establish that q is in P. Since q is in s (a face of the r-th barycentric subdivision of T₀), we have q ∈ ((barySub^[r] T₀).complex).space. But ((barySub^[r] T₀).complex).space = P by the space_eq property of the subdivision. So q ∈ P.
  have hqP : q ∈ P := by
    exact (barySub^[r] T₀).complex.subset_space hs hq |> fun h => by simpa [ (barySub^[r] T₀).space_eq ] using h;
  by_cases hα : α ∈ active <;> simp_all +decide;
  revert hqP;
  intro hqP;
  obtain ⟨hσ, hqσ⟩ := hcf q hqP;
  have := Wf_spec ( cf q ) ( T₀.complex.indep hσ ) hqσ;
  convert T₀.complex.subset_space hσ ( quantileV_mem ( cf q ) ( fun u => Wf ( cf q ) u q ) ( t α ) ?_ ) using 1;
  · exact T₀.space_eq.symm;
  · apply quantileV_filter_nonempty;
    · linarith [ htrange α hα ];
    · exact this.1;
    · exact this.2.1;
    · exact Finset.nonempty_of_ne_empty ( by rintro h; simp_all +decide )

/-
**Condition (2): active labellings are face-respecting.**
-/
lemma quantile_cond2 {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P) (T₀ : Subdivision P) (r : ℕ)
    {ι : Type*} (active : Finset ι) (t : ι → ℝ)
    (cf : (Fin k → ℝ) → Finset (Fin k → ℝ))
    (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (hcf : ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)))
    (htrange : ∀ α ∈ active, 0 < t α ∧ t α < 1)
    (hlblA : ∀ α ∈ active, ∀ q ∈ P, lbl α q = quantileV (cf q) (fun u => Wf (cf q) u q) (t α)) :
    ∀ α ∈ active, ∀ Q : Set (Fin k → ℝ), IsExtreme ℝ P Q →
      ∀ s ∈ (barySub^[r] T₀).complex.faces, ∀ q ∈ s, q ∈ Q → lbl α q ∈ Q := by
  intros α hα Q hQ s hs q hq hqQ
  have hqP : q ∈ P := by
    have := ( barySub^[r] T₀ ).complex.subset_space hs;
    convert T₀.space_eq ▸ ( barySub^[r] T₀ ).space_eq ▸ this ( by simpa ) using 1;
    exact T₀.space_eq.symm
  have hcfq : cf q ∈ T₀.complex.faces := by
    exact hcf q hqP |>.1
  have hqcfq : q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)) := by
    exact hcf q hqP |>.2;
  -- Let `s0 := cf q |>.filter (fun v => 0 < Wf (cf q) v q)`.
  set s0 := (cf q).filter (fun v => 0 < Wf (cf q) v q) with hs0_def
  have hs0_subset : (s0 : Set (Fin k → ℝ)) ⊆ Q := by
    apply extreme_convexHull_support hQ hPc s0 (by
    have hs0_subset : (cf q : Set (Fin k → ℝ)) ⊆ P := by
      exact T₀.complex.subset_space hcfq |> fun h => h.trans ( by simp +decide [ T₀.space_eq ] );
    exact fun x hx => hs0_subset <| Finset.mem_filter.mp hx |>.1) (fun v => Wf (cf q) v q) (by
    exact fun v hv => Finset.mem_filter.mp hv |>.2) (by
    have := Wf_spec ( cf q ) ( by
      grind +suggestions ) hqcfq;
    rw [ ← this.2.1, Finset.sum_filter_of_ne ];
    exact fun x hx hx' => lt_of_le_of_ne ( this.1 x hx ) ( Ne.symm hx' )) (by
    have := Wf_spec ( cf q ) ( by
      grind +suggestions ) hqcfq;
    rw [ ← this.2.2, Finset.sum_filter_of_ne ] ; aesop;
    exact fun x hx hx' => lt_of_le_of_ne ( this.1 x hx ) ( Ne.symm <| by aesop ));
  grind +suggestions

/-
**Condition (3): per-facet `≤ k` mixing bound.**
-/
lemma quantile_cond3 {P : Set (Fin k → ℝ)} (T₀ : Subdivision P) (r : ℕ)
    {ι : Type*} (active : Finset ι) (t : ι → ℝ) (gap C ε : ℝ)
    (cf : (Fin k → ℝ) → Finset (Fin k → ℝ))
    (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (hmesh : MeshLE (barySub^[r] T₀) ε)
    (hcf : ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)))
    (hC0 : 0 ≤ C)
    (hClip : ∀ σ ∈ T₀.complex.faces, ∀ (v x y : Fin k → ℝ),
        |cumWeight σ (fun u => Wf σ u x) v - cumWeight σ (fun u => Wf σ u y) v| ≤ C * ‖x - y‖)
    (hCε : C * ε < gap)
    (htrange : ∀ α ∈ active, 0 < t α ∧ t α < 1)
    (htsep : ∀ α ∈ active, ∀ β ∈ active, α ≠ β → gap ≤ |t α - t β|)
    (hlblA : ∀ α ∈ active, ∀ q ∈ P, lbl α q = quantileV (cf q) (fun u => Wf (cf q) u q) (t α))
    (hlblI : ∀ α, α ∉ active → ∀ q q' : Fin k → ℝ, lbl α q = lbl α q') :
    ∀ D ∈ (barySub^[r] T₀).complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ q ∈ D, ∀ q' ∈ D, lbl α q = lbl α q' := by
  intro D hD
  obtain ⟨σ, hσ⟩ : ∃ σ ∈ T₀.complex.faces, (D : Set (Fin k → ℝ)) ⊆ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
    apply face_subset_coarse_hull;
    exact hD.1
  generalize_proofs at *;
  obtain ⟨vmax, hvmax⟩ : ∃ vmax ∈ σ, ∀ u ∈ σ, toLex u ≤ toLex vmax := by
    exact Finset.exists_max_image σ toLex ( Finset.nonempty_of_ne_empty ( by rintro rfl; exact by have := T₀.complex.nonempty_of_mem_faces hσ.1; aesop ) );
  refine' ⟨ active.filter fun α => ∃ q ∈ D, ∃ q' ∈ D, lbl α q ≠ lbl α q', _, _ ⟩;
  · have hA_card : ∀ α ∈ active.filter (fun α => ∃ q ∈ D, ∃ q' ∈ D, lbl α q ≠ lbl α q'), ∃ v ∈ σ.erase vmax, (∃ q ∈ D, cumWeight σ (fun u => Wf σ u q) v < t α) ∧ (∃ q' ∈ D, t α ≤ cumWeight σ (fun u => Wf σ u q') v) := by
      intro α hα
      obtain ⟨q, hqD, q', hq'D, hne⟩ : ∃ q ∈ D, ∃ q' ∈ D, lbl α q ≠ lbl α q' := by
        grind
      have hlblσ : ∀ q ∈ D, lbl α q = quantileV σ (fun u => Wf σ u q) (t α) := by
        intro q hqD
        have hqP : q ∈ P := by
          have hqP : q ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
            exact hσ.2 hqD
          generalize_proofs at *;
          exact T₀.complex.convexHull_subset_space hσ.1 hqP |> fun h => by simpa [ T₀.space_eq ] using h;
        generalize_proofs at *;
        rw [ hlblA α ( Finset.mem_filter.mp hα |>.1 ) q hqP, quantile_consistent T₀ ( hcf q hqP |>.1 ) hσ.1 ( hcf q hqP |>.2 ) ( hσ.2 hqD ) ( htrange α ( Finset.mem_filter.mp hα |>.1 ) |>.1 ) ( htrange α ( Finset.mem_filter.mp hα |>.1 ) |>.2.le ) ]
      generalize_proofs at *;
      contrapose! hne;
      rw [ hlblσ q hqD, hlblσ q' hq'D, quantileV_filter_congr ];
      intro v hv; by_cases hv' : v = vmax <;> simp_all +decide ;
      · rw [ cumWeight_lex_top hvmax.2, cumWeight_lex_top hvmax.2 ];
        rw [ Wf_spec σ ( T₀.complex.indep hσ.1 ) ( hσ.2 hqD ) |>.2.1, Wf_spec σ ( T₀.complex.indep hσ.1 ) ( hσ.2 hq'D ) |>.2.1 ];
      · grind;
    have := straddle_count D ( σ.erase vmax ) ( active.filter fun α => ∃ q ∈ D, ∃ q' ∈ D, lbl α q ≠ lbl α q' ) ( fun v q => cumWeight σ ( fun u => Wf σ u q ) v ) t gap C ε hCε ?_ ?_ ?_;
    · have := T₀.complex.indep ( by tauto ) ; simp_all +decide [ Finset.card_erase_of_mem hvmax.1 ] ;
      have := Submission.Fine.faces_card_le T₀ hσ.1; omega;
    · intro v q hq q' hq'
      have h_dist : ‖q - q'‖ ≤ ε := by
        exact hmesh D ( by exact ( barySub^[r] T₀ ).complex.facets_subset hD ) q hq q' hq'
      generalize_proofs at *;
      exact le_trans ( hClip σ hσ.1 v q q' ) ( mul_le_mul_of_nonneg_left h_dist hC0 );
    · exact hA_card;
    · exact fun α hα β hβ hαβ => htsep α ( Finset.mem_filter.mp hα |>.1 ) β ( Finset.mem_filter.mp hβ |>.1 ) hαβ;
  · grind

/-- A vertex of `σ` is within the mesh bound of any point of `convexHull σ`. -/
lemma dist_le_of_mem_hull_of_mesh {σ : Finset (Fin k → ℝ)} {δ : ℝ}
    (hmesh : ∀ u ∈ σ, ∀ w ∈ σ, ‖u - w‖ ≤ δ) {v : Fin k → ℝ} (hv : v ∈ σ)
    {q : Fin k → ℝ} (hq : q ∈ convexHull ℝ (σ : Set (Fin k → ℝ))) :
    dist v q ≤ δ := by
  rw [Finset.convexHull_eq] at hq
  obtain ⟨w, hw0, hw1, hcomb⟩ := hq
  have hqc : q = ∑ u ∈ σ, w u • u := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp
  rw [dist_eq_norm, hqc]
  have key : v - ∑ u ∈ σ, w u • u = ∑ u ∈ σ, w u • (v - u) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  rw [key]
  calc ‖∑ u ∈ σ, w u • (v - u)‖ ≤ ∑ u ∈ σ, ‖w u • (v - u)‖ := norm_sum_le _ _
    _ = ∑ u ∈ σ, w u * ‖v - u‖ := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw0 u hu)]
    _ ≤ ∑ u ∈ σ, w u * δ := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        exact mul_le_mul_of_nonneg_left (hmesh v hv u hu) (hw0 u hu)
    _ = δ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Closeness of the quantile labelling.**  On a coarse subdivision of mesh `≤ δ`, each
active label of a vertex is within `δ` of that vertex. -/
lemma quantile_cond4 {P : Set (Fin k → ℝ)} (T₀ : Subdivision P) (r : ℕ)
    {ι : Type*} (active : Finset ι) (t : ι → ℝ) (δ : ℝ)
    (cf : (Fin k → ℝ) → Finset (Fin k → ℝ))
    (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (hmesh0 : MeshLE T₀ δ)
    (hcf : ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)))
    (htrange : ∀ α ∈ active, 0 < t α ∧ t α < 1)
    (hlblA : ∀ α ∈ active, ∀ q ∈ P, lbl α q = quantileV (cf q) (fun u => Wf (cf q) u q) (t α)) :
    ∀ α ∈ active, ∀ s ∈ (barySub^[r] T₀).complex.faces, ∀ q ∈ s, dist (lbl α q) q ≤ δ := by
  intro α hα s hs q hq
  have hqP : q ∈ P :=
    (barySub^[r] T₀).complex.subset_space hs hq |> fun h => by
      simpa [(barySub^[r] T₀).space_eq] using h
  obtain ⟨hcf1, hcf2⟩ := hcf q hqP
  rw [hlblA α hα q hqP]
  have hindep := T₀.complex.indep hcf1
  have hne := T₀.complex.nonempty_of_mem_faces hcf1
  have hspec := Wf_spec (cf q) hindep hcf2
  have hmem : quantileV (cf q) (fun u => Wf (cf q) u q) (t α) ∈ cf q :=
    quantileV_mem (cf q) _ (t α)
      (quantileV_filter_nonempty (cf q) _ (t α) (htrange α hα).2.le hspec.1 hspec.2.1 hne)
  exact dist_le_of_mem_hull_of_mesh (hmesh0 (cf q) hcf1) hmem hcf2

/-- An enumeration of a finset by distinct naturals below its cardinality. -/
lemma exists_rank_inj {ι : Type*} (active : Finset ι) :
    ∃ rank : ι → ℕ, (∀ α ∈ active, rank α < active.card) ∧
      (∀ α ∈ active, ∀ β ∈ active, α ≠ β → rank α ≠ rank β) := by
  classical
  refine ⟨fun α => active.toList.idxOf α, ?_, ?_⟩
  · intro α hα
    have : α ∈ active.toList := by simpa using hα
    have h := List.idxOf_lt_length_of_mem this
    simpa [Finset.length_toList] using h
  · intro α hα β hβ hαβ h
    apply hαβ
    have hαl : α ∈ active.toList := by simpa using hα
    exact (List.idxOf_inj hαl).mp h

/-- Distinct thresholds in `(0,1)` for the active indices, with a uniform separation `gap`. -/
lemma exists_thresholds {ι : Type*} (active : Finset ι) :
    ∃ (t : ι → ℝ) (gap : ℝ), 0 < gap ∧
      (∀ α ∈ active, 0 < t α ∧ t α < 1) ∧
      (∀ α ∈ active, ∀ β ∈ active, α ≠ β → gap ≤ |t α - t β|) := by
  obtain ⟨rank, hlt, hinj⟩ := exists_rank_inj active
  refine ⟨fun α => ((rank α : ℝ) + 1)/(active.card + 1), 1/(active.card + 1), by positivity, ?_, ?_⟩
  · intro α hα
    have h : (rank α : ℝ) < active.card := by exact_mod_cast hlt α hα
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  · intro α hα β hβ hαβ
    have hneI : ((rank α : ℤ) - rank β) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hinj α hα β hβ hαβ
    have h1 : (1:ℤ) ≤ |(rank α : ℤ) - rank β| := Int.one_le_abs hneI
    have hdiff : (1:ℝ) ≤ |(rank α : ℝ) - rank β| := by
      have := (Int.cast_le (R := ℝ)).2 h1
      rwa [Int.cast_one, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    have hpos : (0:ℝ) < active.card + 1 := by positivity
    rw [show ((rank α : ℝ) + 1)/(active.card + 1) - ((rank β : ℝ) + 1)/(active.card + 1)
          = ((rank α : ℝ) - rank β)/(active.card + 1) by ring, abs_div,
        abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
    exact hdiff

/-- **The cumulative-mass ("quantile") labelling family.**  When there are more than `k`
active cover indices, a fine iterated barycentric refinement of any coarse subdivision admits
a quantile labelling family with the three properties required by `labellings_exist`. -/
theorem quantile_labellings_exist
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    {ι : Type*} (active : Finset ι) (isActive : ι → Prop)
    (hactive : ∀ α, α ∈ active ↔ isActive α)
    (hcard : ¬ active.card ≤ k) :
    ∃ (K : Subdivision P) (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ)),
      (∀ α, ∀ s ∈ K.complex.faces, ∀ q ∈ s, lbl α q ∈ P) ∧
      (∀ α, isActive α → ∀ Q : Set (Fin k → ℝ), IsExtreme ℝ P Q →
          ∀ s ∈ K.complex.faces, ∀ q ∈ s, q ∈ Q → lbl α q ∈ Q) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
          ∀ α, α ∉ A → ∀ q ∈ D, ∀ q' ∈ D, lbl α q = lbl α q') := by
  classical
  obtain ⟨T₀⟩ := isPolyhedron_has_subdivision hP
  have hPc : Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _
  by_cases hPne : P.Nonempty
  · obtain ⟨p0, hp0⟩ := hPne
    obtain ⟨t, gap, hgap, htrange, htsep⟩ := exists_thresholds active
    obtain ⟨C, hC0, hClip⟩ := exists_global_cumWeight_lipschitz T₀
    obtain ⟨ε, hεpos, hCε⟩ : ∃ ε : ℝ, 0 < ε ∧ C * ε < gap :=
      ⟨gap / (C + 1), by positivity, by
        rw [mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
    obtain ⟨r, hmesh⟩ := exists_fine_subdivision T₀ ε hεpos
    obtain ⟨cf, hcf⟩ : ∃ cf : (Fin k → ℝ) → Finset (Fin k → ℝ),
        ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)) := by
      have h : ∀ q ∈ P, ∃ σ ∈ T₀.complex.faces, q ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
        intro q hq
        exact T₀.complex.mem_space_iff.mp (T₀.space_eq.symm ▸ hq)
      choose! cf hcf using h
      exact ⟨cf, hcf⟩
    set lbl : ι → (Fin k → ℝ) → (Fin k → ℝ) :=
      fun α => if α ∈ active then (fun q => quantileV (cf q) (fun u => Wf (cf q) u q) (t α))
               else (fun _ => p0) with hlbl
    have hlblA : ∀ α ∈ active, ∀ q ∈ P,
        lbl α q = quantileV (cf q) (fun u => Wf (cf q) u q) (t α) := by
      intro α hα q _; rw [hlbl]; simp only [if_pos hα]
    have hlblI : ∀ α, α ∉ active → ∀ q q' : Fin k → ℝ, lbl α q = lbl α q' := by
      intro α hα q q'; rw [hlbl]; simp only [if_neg hα]
    have hlblImem : ∀ α, α ∉ active → ∀ q : Fin k → ℝ, lbl α q ∈ P := by
      intro α hα q; rw [hlbl]; simp only [if_neg hα]; exact hp0
    refine ⟨barySub^[r] T₀, lbl,
      quantile_cond1 T₀ r active t cf lbl hcf htrange hlblA hlblImem, ?_,
      quantile_cond3 T₀ r active t gap C ε cf lbl hmesh hcf hC0 hClip hCε htrange htsep
        hlblA hlblI⟩
    intro α hia Q hQ s hs q hq hqQ
    exact quantile_cond2 hPc T₀ r active t cf lbl hcf htrange hlblA
      α ((hactive α).mpr hia) Q hQ s hs q hq hqQ
  · refine ⟨T₀, fun _ _ => 0, ?_, ?_, ?_⟩
    · intro α s hs q hq
      exfalso
      have hqP : q ∈ P := T₀.space_eq ▸ T₀.complex.subset_space hs hq
      rw [Set.not_nonempty_iff_eq_empty.mp hPne] at hqP
      simp at hqP
    · intro α _ Q _ s hs q hq _
      exfalso
      have hqP : q ∈ P := T₀.space_eq ▸ T₀.complex.subset_space hs hq
      rw [Set.not_nonempty_iff_eq_empty.mp hPne] at hqP
      simp at hqP
    · intro D _
      exact ⟨∅, by simp, fun α _ q _ q' _ => rfl⟩

end FamiliesOfMapsB01
end Submission