import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.Realization

/-!
# Assembling the handle family from a labelling family

Using the affine realization (`realization_exists`), a family of *face-respecting* vertex
labellings with a per-facet `≤ k` "mixing" bound assembles into a Morrison–Walker handle
family.  Each handle is the affine realization of its labelling; constancy on a cell where
the labelling is constant follows from the carrier-hull bound, and boundary-subpolyhedron
preservation follows from the carrier-hull bound together with the *extreme* (face) property
of boundary subpolyhedra: a point `p` of a face `F` is a convex combination of vertices that
must themselves lie in `F`, and a face-respecting labelling keeps those vertices inside `F`.
-/

open Set Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X : Type*} [TopologicalSpace X]

/-
**Support of a convex combination inside an extreme set.** If `F` is an extreme subset
of a convex set `P`, and a point of `F` is written as a convex combination (all weights
strictly positive) of points of `P`, then every point used lies in `F`.  Proof by induction
on the (finite) support, splitting off one point via `openSegment`.
-/
lemma extreme_convexHull_support
    {P F : Set (Fin k → ℝ)} (hF : IsExtreme ℝ P F) (hPc : Convex ℝ P)
    (s : Finset (Fin k → ℝ)) (hsP : (s : Set (Fin k → ℝ)) ⊆ P)
    (w : (Fin k → ℝ) → ℝ) (hw : ∀ q ∈ s, 0 < w q) (hsum : ∑ q ∈ s, w q = 1)
    (hx : (∑ q ∈ s, w q • q) ∈ F) :
    (s : Set (Fin k → ℝ)) ⊆ F := by
  induction' s using Finset.induction with q s hs ih generalizing w;
  · norm_num at hsum;
  · by_cases hs_empty : s.Nonempty;
    · -- Let $a = w q \in (0,1)$ (since $0 < w q$ and $\sum_{s} w = 1$ with other positive terms, $w q < 1$). Let $b = 1 - a > 0$.
      set a := w q
      set b := 1 - a
      have ha_pos : 0 < a := by
        exact hw q ( Finset.mem_insert_self _ _ )
      have hb_pos : 0 < b := by
        simp +zetaDelta at *;
        rw [ ← hsum, Finset.sum_insert hs ] ; linarith [ Finset.sum_pos ( fun x hx => hw.2 x hx ) hs_empty ]
      have ha_lt_one : a < 1 := by
        exact lt_of_sub_pos hb_pos;
      -- Define $y = \sum_{q \in s} (w q / b) • q$; the weights $w q / b$ are positive and sum to $1$ (since $\sum_{s} w = b$), so $y \in P$ ($Convex.sum_mem hPc$) and $y \in convexHull$ of $s$.
      set y := ∑ q ∈ s, (w q / b) • q
      have hyP : y ∈ P := by
        convert hPc.sum_mem _ _ _;
        · exact fun x hx => div_nonneg ( le_of_lt ( hw x ( Finset.mem_insert_of_mem hx ) ) ) hb_pos.le;
        · rw [ ← Finset.sum_div, div_eq_iff ] <;> first | positivity | rw [ Finset.sum_insert hs ] at hsum ; linarith;
        · exact fun x hx => hsP <| Finset.mem_insert_of_mem hx
      have hyF : y ∈ F := by
        have hyF : (a • q + b • y) ∈ F := by
          convert hx using 1;
          rw [ Finset.sum_insert hs, Finset.smul_sum ];
          exact congrArg _ ( Finset.sum_congr rfl fun x hx => by rw [ smul_smul, mul_div_cancel₀ _ ( by linarith ) ] );
        have := hF.2 hyP ( hsP ( Finset.mem_insert_self _ _ ) ) ( show ( 1 - a ) • y + a • q ∈ F from by simpa only [ add_comm ] using hyF );
        exact this ⟨ 1 - a, a, hb_pos, ha_pos, by linarith, by simp +decide [ add_comm ] ⟩;
      have hqF : q ∈ F := by
        have hqF : q ∈ F := by
          have hqF : q ∈ P := hsP (by simp)
          have hqF : y ∈ P := hyP
          have hqF : ∑ q ∈ insert q s, w q • q = a • q + b • y := by
            simp +zetaDelta at *;
            simp +decide [ Finset.sum_insert hs, Finset.smul_sum, smul_smul, div_eq_inv_mul, ne_of_gt ( sub_pos.mpr hb_pos ) ]
          have := hF.2 ‹q ∈ P› ‹y ∈ P›;
          exact this hx ⟨ a, b, ha_pos, hb_pos, by linarith, by aesop ⟩;
        exact hqF;
      simp_all +decide [ Finset.sum_div _ _ _ ];
      exact Set.insert_subset_iff.mpr ⟨ hqF, ih ( fun x hx => hsP ( Set.mem_insert_of_mem _ hx ) ) ( fun x => w x / b ) ( fun x hx => div_pos ( hw.2 x hx ) hb_pos ) ( by rw [ ← Finset.sum_div _ _ _, div_eq_iff hb_pos.ne' ] ; linarith ) hyF ⟩;
    · simp_all +decide [ Finset.not_nonempty_iff_eq_empty.mp hs_empty ]

/-
**Assembly of the handle family from labellings.** Given a subdivision `K` of `P` and a
family of labellings `lbl` such that

* each labelling sends every face-vertex of `K` into `P` (`hlblP`);
* each *active* labelling is *face-respecting*: it keeps every vertex of `K` lying in an
  extreme subset `Q` of `P` inside `Q` (`hface`);
* on every facet `D` of `K`, all but `≤ k` labellings are constant on the vertices of `D`
  (`hcount`),

the affine realizations of the labellings form a handle family with the face-preservation
and per-cell `≤ k` properties required by `handle_family_exists`.
-/
set_option maxHeartbeats 1600000 in
theorem handle_family_of_labellings
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    (ρ : PartitionOfUnity ι X univ)
    (K : Subdivision P)
    (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (hlblP : ∀ α, ∀ σ ∈ K.complex.faces, ∀ q ∈ σ, lbl α q ∈ P)
    (hface : ∀ α, ρ α ≠ 0 → ∀ Q : Set (Fin k → ℝ), IsExtreme ℝ P Q →
        ∀ σ ∈ K.complex.faces, ∀ q ∈ σ, q ∈ Q → lbl α q ∈ Q)
    (hcount : ∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ q ∈ D, ∀ q' ∈ D, lbl α q = lbl α q') :
    ∃ (g : ι → C(P, P)),
      (∀ α, ρ α = 0 ∨
        (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q)) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ p p' : P,
          ((p : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((p' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          g α p = g α p') ∧
      (∀ α, ∀ σ ∈ K.complex.faces, ∀ p : P,
          (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) →
          (g α p : Fin k → ℝ) ∈ convexHull ℝ (lbl α '' (σ : Set (Fin k → ℝ)))) := by
  obtain ⟨g, hg⟩ : ∃ g : ι → C(P, P), ∀ α, ∀ σ ∈ K.complex.faces, ∀ p : P, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) → (g α p : Fin k → ℝ) ∈ convexHull ℝ (lbl α '' (σ : Set (Fin k → ℝ))) := by
    have := @Submission.FamiliesOfMapsB01.realization_exists;
    exact ⟨ fun α => Classical.choose ( this ( show Convex ℝ P from by rcases hP with ⟨ S, rfl ⟩ ; exact convex_convexHull ℝ _ ) K ( lbl α ) ( hlblP α ) ), fun α => Classical.choose_spec ( this ( show Convex ℝ P from by rcases hP with ⟨ S, rfl ⟩ ; exact convex_convexHull ℝ _ ) K ( lbl α ) ( hlblP α ) ) ⟩;
  refine' ⟨ g, _, _, hg ⟩;
  · intro α;
    refine' Classical.or_iff_not_imp_left.2 fun h => _;
    intro Q hQ p hp
    obtain ⟨F, hF⟩ := hQ;
    obtain ⟨σ, hσ⟩ : ∃ σ ∈ K.complex.faces, (p : Fin k → ℝ) ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
      have h_space : p.val ∈ K.complex.space := by
        exact K.space_eq.symm ▸ p.2;
      exact Set.mem_iUnion₂.mp h_space |> fun ⟨ σ, hσ₁, hσ₂ ⟩ => ⟨ σ, hσ₁, hσ₂ ⟩;
    -- Write `(p:_) = ∑_{q∈σ} w q • q` with `w ≥ 0`, `∑ w = 1` (from `Finset.convexHull_eq`).
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ : ∃ w : (Fin k → ℝ) → ℝ, (∀ q ∈ σ, 0 ≤ w q) ∧ (∑ q ∈ σ, w q = 1) ∧ (p : Fin k → ℝ) = ∑ q ∈ σ, w q • q := by
      rw [ mem_convexHull_iff_exists_fintype ] at hσ;
      obtain ⟨ ι, x, w, z, hw, hw', hz, hp ⟩ := hσ.2;
      refine' ⟨ fun q => ∑ i ∈ Finset.univ.filter ( fun i => z i = q ), w i, _, _, _ ⟩;
      · exact fun q hq => Finset.sum_nonneg fun i hi => hw i;
      · rw [ ← hw', Finset.sum_fiberwise_of_maps_to ];
        exact fun i _ => Finset.mem_coe.mp ( hz i );
      · simp +decide [ ← hp, Finset.sum_filter ];
        simp +decide [ Finset.sum_comm, Finset.sum_smul ];
        grind +locals;
    -- Let `τ := σ.filter (fun q => 0 < w q)`; then `(p:_) = ∑_{q∈τ} w q • q` (zero-weight terms drop), the weights on `τ` are strictly positive and sum to 1, `(p:_) ∈ convexHull ℝ ↑τ`, and `τ ∈ faces` (sub-Finset of a face, nonempty, by `isRelLowerSet_faces`).
    set τ := σ.filter (fun q => 0 < w q) with hτ_def
    have hτ_pos : ∀ q ∈ τ, 0 < w q := by
      exact fun q hq => Finset.mem_filter.mp hq |>.2
    have hτ_sum : ∑ q ∈ τ, w q = 1 := by
      rw [ ← hw_sum, Finset.sum_filter_of_ne ];
      exact fun q hq hq' => lt_of_le_of_ne ( hw_nonneg q hq ) ( Ne.symm hq' )
    have hτ_eq : (p : Fin k → ℝ) = ∑ q ∈ τ, w q • q := by
      rw [ hw_eq, Finset.sum_filter_of_ne ];
      exact fun q hq hq' => lt_of_le_of_ne ( hw_nonneg q hq ) ( Ne.symm <| by aesop )
    have hτ_face : τ ∈ K.complex.faces := by
      have hτ_nonempty : τ.Nonempty := by
        exact Finset.nonempty_of_ne_empty ( by rintro h; simp +decide [ h ] at hτ_sum );
      grind +suggestions;
    -- By `extreme_convexHull_support hFext hPc τ (τ⊆σ⊆P) w (positivity) (sum=1) ((p:_)∈F)` we get `↑τ ⊆ F`, i.e. every `q ∈ τ` lies in `F`.
    have hτ_subset_F : (τ : Set (Fin k → ℝ)) ⊆ Subtype.val '' Q := by
      apply extreme_convexHull_support hF.right (by
      obtain ⟨ S, rfl ⟩ := hP; exact convex_convexHull ℝ _;) τ (by
      have := K.space_eq;
      exact this ▸ K.complex.subset_space hτ_face) w (by
      exact hτ_pos) hτ_sum (by
      grind +qlia);
    -- Hence `lbl α '' ↑τ ⊆ F`, so `convexHull ℝ (lbl α '' ↑τ) ⊆ convexHull ℝ F = F` (`convexHull_min`, `F` convex as a convexHull).
    have hlbl_subset_F : lbl α '' (τ : Set (Fin k → ℝ)) ⊆ Subtype.val '' Q := by
      grind +splitImp;
    have hconvexHull_subset_F : convexHull ℝ (lbl α '' (τ : Set (Fin k → ℝ))) ⊆ Subtype.val '' Q := by
      exact convexHull_min hlbl_subset_F ( by rcases F with ⟨ S, hS ⟩ ; exact hS.symm ▸ convex_convexHull ℝ _ );
    have := hg α τ hτ_face p ?_;
    · grind +revert;
    · rw [hτ_eq];
      rw [ convexHull_eq ];
      refine' ⟨ _, τ, w, fun q => q, _, _, _, _ ⟩ <;> simp +decide [ *, Finset.centerMass ];
      · exact fun q hq hq' => le_of_lt hq';
      · exact hτ_sum;
      · rw [ hτ_sum, inv_one, one_smul ];
  · intro D hD;
    obtain ⟨ A, hA₁, hA₂ ⟩ := hcount D hD
    use A, hA₁
    intro α hα p p' hp hp'
    have h_const : lbl α '' (D : Set (Fin k → ℝ)) = {lbl α (Classical.choose (Finset.card_pos.mp (by
    contrapose! hp; aesop; : 0 < D.card)))} := by
      grind
    generalize_proofs at *;
    have h_const : convexHull ℝ (lbl α '' (D : Set (Fin k → ℝ))) = {lbl α (Classical.choose ‹∃ x, x ∈ D›)} := by
      rw [ h_const, convexHull_singleton ];
    grind +suggestions

end FamiliesOfMapsB01
end Submission