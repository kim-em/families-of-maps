import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.Fine
import Submission.Quantile
import Submission.QuantileLabelling
import Submission.HandleConstruction
import Submission.HandleFamily
import Submission.BiLipSlice
import Submission.LipschitzPOU

/-!
# Bi-Lipschitz reparametrisation (the `> k` regime)

This file discharges the last remaining `sorry` of the bi-Lipschitz case of Morrison–Walker
B.0.1 (`Submission/Reduction.lean : reparam_biLip_exists`, `> k` branch).

The construction follows `PLAN.md`:

* a **near-identity** handle family (`handle_family_exists_fine`): a fine quantile labelling on
  a `δ`-fine coarse subdivision (`quantile_labellings_exist_fine`) realised affinely, so each
  active handle moves points by at most `δ`;
* a **Lipschitz** partition of unity `wt` subordinate to `U` (`exists_lipschitz_pou`), supported
  on the indices where `ρ ≠ 0`;
* the reparametrisation `u (t,p,x) = (1-t) p + t ∑_α wt_α(x) g_α(p)`, which is Lipschitz in `x`
  with a small constant (`uvalF_xLip`) because `∑_α (wt_α x - wt_α y) = 0`;
* each time-slice is then a bi-Lipschitz homeomorphism via `exists_slice_homeo`.
-/

open Set unitInterval Geometry
open scoped Topology BigOperators NNReal
open _root_.FamiliesOfMapsB01
open Submission.Fine Submission.Quantile

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X T : Type*} [TopologicalSpace X]

/-! ## Fine quantile labelling family (with displacement control) -/

/-- **Fine quantile labelling family.**  Like `quantile_labellings_exist`, but built over a
`δ`-fine coarse subdivision, so that additionally each active label is within `δ` of the
labelled vertex (`cond4`) and the refined complex `K` itself has mesh `≤ δ`. -/
theorem quantile_labellings_exist_fine
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    {ι : Type*} (active : Finset ι) (isActive : ι → Prop)
    (hactive : ∀ α, α ∈ active ↔ isActive α)
    (hcard : ¬ active.card ≤ k)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Subdivision P) (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ)),
      (∀ α, ∀ s ∈ K.complex.faces, ∀ q ∈ s, lbl α q ∈ P) ∧
      (∀ α, isActive α → ∀ Q : Set (Fin k → ℝ), IsExtreme ℝ P Q →
          ∀ s ∈ K.complex.faces, ∀ q ∈ s, q ∈ Q → lbl α q ∈ Q) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
          ∀ α, α ∉ A → ∀ q ∈ D, ∀ q' ∈ D, lbl α q = lbl α q') ∧
      (∀ α, isActive α → ∀ s ∈ K.complex.faces, ∀ q ∈ s, dist (lbl α q) q ≤ δ) ∧
      MeshLE K δ := by
  classical
  obtain ⟨T_base⟩ := isPolyhedron_has_subdivision hP
  obtain ⟨r0, hr0⟩ := exists_fine_subdivision T_base δ hδ
  set T₀ : Subdivision P := barySub^[r0] T_base with hT₀
  have hmesh0 : MeshLE T₀ δ := hr0
  have hPc : Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _
  by_cases hPne : P.Nonempty
  · obtain ⟨p0, hp0⟩ := hPne
    obtain ⟨t, gap, hgap, htrange, htsep⟩ := exists_thresholds active
    obtain ⟨C, hC0, hClip⟩ := exists_global_cumWeight_lipschitz T₀
    obtain ⟨ε, hεpos, hCε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ C * ε < gap ∧ ε ≤ δ := by
      refine ⟨min (gap / (C + 1)) δ, lt_min (by positivity) hδ, ?_, min_le_right _ _⟩
      have h1 : min (gap / (C + 1)) δ ≤ gap / (C + 1) := min_le_left _ _
      have hle : C * min (gap / (C + 1)) δ ≤ C * (gap / (C + 1)) :=
        mul_le_mul_of_nonneg_left h1 hC0
      have h2 : C * (gap / (C + 1)) < gap := by
        rw [mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    obtain ⟨r, hmesh⟩ := exists_fine_subdivision T₀ ε hεpos
    obtain ⟨cf, hcf⟩ : ∃ cf : (Fin k → ℝ) → Finset (Fin k → ℝ),
        ∀ q ∈ P, cf q ∈ T₀.complex.faces ∧ q ∈ convexHull ℝ (cf q : Set (Fin k → ℝ)) := by
      have h : ∀ q ∈ P, ∃ sf ∈ T₀.complex.faces, q ∈ convexHull ℝ (sf : Set (Fin k → ℝ)) := by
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
        hlblA hlblI, ?_, ?_⟩
    · intro α hia Q hQ s hs q hq hqQ
      exact quantile_cond2 hPc T₀ r active t cf lbl hcf htrange hlblA
        α ((hactive α).mpr hia) Q hQ s hs q hq hqQ
    · intro α hia s hs q hq
      exact quantile_cond4 T₀ r active t δ cf lbl hmesh0 hcf htrange hlblA
        α ((hactive α).mpr hia) s hs q hq
    · intro sf hsf u hu v hv
      exact le_trans (hmesh sf hsf u hu v hv) hεδ
  · refine ⟨T₀, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro α _ s hs q hq
      exfalso
      have hqP : q ∈ P := T₀.space_eq ▸ T₀.complex.subset_space hs hq
      rw [Set.not_nonempty_iff_eq_empty.mp hPne] at hqP
      simp at hqP
    · exact hmesh0

/-! ## Near-identity handle family -/

/-- **Near-identity handle family.**  For any `δ > 0`, there is a polyhedral subdivision `K`
of `P` and a handle family `g` with the face-preservation and per-cell `≤ k` properties of
`handle_family_exists`, but additionally each *active* handle (`ρ α ≠ 0`) moves every point of
`P` by at most `δ`. -/
theorem handle_family_exists_fine
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P) [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (hcard : ¬ (activeIndices_finite ρ).toFinset.card ≤ k)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Subdivision P) (g : ι → C(P, P)),
      (∀ α, ρ α = 0 ∨
        (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q)) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ p p' : P,
          ((p : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((p' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          g α p = g α p') ∧
      (∀ α, ρ α ≠ 0 → ∀ p : P,
          dist ((g α p : P) : Fin k → ℝ) ((p : P) : Fin k → ℝ) ≤ δ) := by
  classical
  set activeR := (activeIndices_finite ρ).toFinset with hAR
  have hactive : ∀ α, α ∈ activeR ↔ ρ α ≠ 0 := by
    intro α; rw [hAR, Set.Finite.mem_toFinset]; rfl
  obtain ⟨K, lbl, hcond1, hcond2, hcond3, hcond4, hmeshK⟩ :=
    quantile_labellings_exist_fine hP activeR (fun α => ρ α ≠ 0) hactive hcard (δ / 2)
      (by linarith)
  obtain ⟨g, hfp, hcnt, hcarrier⟩ :=
    handle_family_of_labellings hP ρ K lbl hcond1 (fun α hα => hcond2 α hα) hcond3
  refine ⟨K, g, hfp, hcnt, ?_⟩
  intro α hα p
  obtain ⟨sff, hsff, hpsf⟩ :
      ∃ sff ∈ K.complex.faces, (p : Fin k → ℝ) ∈ convexHull ℝ (sff : Set (Fin k → ℝ)) :=
    K.complex.mem_space_iff.mp (K.space_eq.symm ▸ p.2)
  have hball : lbl α '' (sff : Set (Fin k → ℝ)) ⊆
      Metric.closedBall ((p : P) : Fin k → ℝ) δ := by
    rintro z ⟨q, hq, rfl⟩
    have h1 : dist (lbl α q) q ≤ δ / 2 := hcond4 α hα sff hsff q hq
    have h2 : dist q ((p : P) : Fin k → ℝ) ≤ δ / 2 :=
      dist_le_of_mem_hull_of_mesh (hmeshK sff hsff) hq hpsf
    have h3 := dist_triangle (lbl α q) q ((p : P) : Fin k → ℝ)
    rw [Metric.mem_closedBall]; linarith
  have hgmem : ((g α p : P) : Fin k → ℝ) ∈ convexHull ℝ (lbl α '' (sff : Set (Fin k → ℝ))) :=
    hcarrier α sff hsff p hpsf
  have hin : ((g α p : P) : Fin k → ℝ) ∈ Metric.closedBall ((p : P) : Fin k → ℝ) δ :=
    convexHull_min hball (convex_closedBall _ _) hgmem
  rwa [Metric.mem_closedBall] at hin

/-! ## The reparametrisation built from a Lipschitz PoU and a handle family -/

/-- The underlying `ℝᵏ`-valued reparametrisation built from a finite Lipschitz partition of
unity `wt` (supported on `sActive`) and a handle family `g`. -/
noncomputable def uvalF {P : Set (Fin k → ℝ)} (sActive : Finset ι) (wt : ι → X → ℝ)
    (g : ι → C(P, P)) (t : I) (p : P) (x : X) : Fin k → ℝ :=
  (1 - (t : ℝ)) • (p : Fin k → ℝ)
    + (t : ℝ) • ∑ α ∈ sActive, wt α x • ((g α p : P) : Fin k → ℝ)

/-
`uvalF` lands in `P`.
-/
omit [TopologicalSpace X] in
lemma uvalF_mem {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtnn : ∀ α x, 0 ≤ wt α x) (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (t : I) (p : P) (x : X) : uvalF sActive wt g t p x ∈ P := by
  convert hPc p.2 _ _ _ _ using 1;
  · convert hPc.sum_mem _ _ _;
    · exact fun α _ => hwtnn α x;
    · exact hwtsum x;
    · exact fun α _ => Subtype.mem _;
  · exact sub_nonneg_of_le t.2.2;
  · exact t.2.1;
  · ring

/-
`uvalF` is jointly continuous.
-/
lemma uvalF_continuous {P : Set (Fin k → ℝ)}
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtcont : ∀ α, Continuous (wt α)) :
    Continuous (fun z : I × P × X => uvalF sActive wt g z.1 z.2.1 z.2.2) := by
  refine' Continuous.add _ _; all_goals fun_prop

omit [TopologicalSpace X] in
/-- `uvalF` at time `0` is the identity. -/
lemma uvalF_zero {P : Set (Fin k → ℝ)}
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P)) (p : P) (x : X) :
    uvalF sActive wt g 0 p x = (p : Fin k → ℝ) := by
  simp [uvalF]

omit [TopologicalSpace X] in
/-- `uvalF` at time `1` is the convex combination of the handle images. -/
lemma uvalF_one {P : Set (Fin k → ℝ)}
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P)) (p : P) (x : X) :
    uvalF sActive wt g 1 p x = ∑ α ∈ sActive, wt α x • ((g α p : P) : Fin k → ℝ) := by
  simp [uvalF]

/-
**Key Lipschitz-in-`x` bound.**  Because the partition weights sum to `1`, the increments
`∑_α (wt_α x - wt_α y)` vanish, so the displacement of `uvalF` in `x` is governed by the small
handle displacements `‖g_α p - p‖ ≤ δ`.
-/
omit [TopologicalSpace X] in
lemma uvalF_xLip {P : Set (Fin k → ℝ)} [PseudoMetricSpace X]
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P)) (M δ : ℝ)
    (hMnn : 0 ≤ M)
    (hMlip : ∀ α x y, |wt α x - wt α y| ≤ M * dist x y)
    (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (t : I) (p : P)
    (hdisp : ∀ α ∈ sActive, ‖((g α p : P) : Fin k → ℝ) - (p : Fin k → ℝ)‖ ≤ δ)
    (x y : X) :
    ‖uvalF sActive wt g t p x - uvalF sActive wt g t p y‖
      ≤ ((sActive.card : ℝ) * M * δ) * dist x y := by
  unfold uvalF;
  -- Apply the triangle inequality to the sum.
  have h_triangle : ‖∑ α ∈ sActive, (wt α x - wt α y) • ((g α p : P) - p : Fin k → ℝ)‖ ≤ ∑ α ∈ sActive, |wt α x - wt α y| * ‖((g α p : P) - p : Fin k → ℝ)‖ := by
    convert norm_sum_le _ _ using 2 ; simp +decide [ norm_smul ];
  -- Apply the Lipschitz condition to each term in the sum.
  have h_lip : ∑ α ∈ sActive, |wt α x - wt α y| * ‖((g α p : P) - p : Fin k → ℝ)‖ ≤ ∑ α ∈ sActive, M * dist x y * δ := by
    exact Finset.sum_le_sum fun α hα => mul_le_mul ( hMlip α x y ) ( hdisp α hα ) ( by positivity ) ( by positivity );
  simp_all +decide [ mul_assoc, mul_comm, mul_left_comm ];
  convert le_trans ( norm_smul_le ( t : ℝ ) _ ) ( mul_le_of_le_one_left ( norm_nonneg _ ) ( abs_le.mpr ⟨ by linarith [ t.2.1 ], by linarith [ t.2.2 ] ⟩ ) ) |> le_trans <| h_triangle.trans h_lip using 1;
  simp +decide [ sub_smul, Finset.sum_sub_distrib, smul_sub ];
  simp +decide [ ← Finset.sum_smul, hwtsum ]

/-- The bundled reparametrisation `C(I × P × X, P)`. -/
noncomputable def uMapF {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtnn : ∀ α x, 0 ≤ wt α x) (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (hwtcont : ∀ α, Continuous (wt α)) : C(I × P × X, P) where
  toFun z := ⟨uvalF sActive wt g z.1 z.2.1 z.2.2,
              uvalF_mem hPc sActive wt g hwtnn hwtsum z.1 z.2.1 z.2.2⟩
  continuous_toFun := (uvalF_continuous sActive wt g hwtcont).subtype_mk _

@[simp] lemma uMapF_coe {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtnn : ∀ α x, 0 ≤ wt α x) (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (hwtcont : ∀ α, Continuous (wt α)) (z : I × P × X) :
    ((uMapF hPc sActive wt g hwtnn hwtsum hwtcont z : P) : Fin k → ℝ)
      = uvalF sActive wt g z.1 z.2.1 z.2.2 := rfl

/-
**Face preservation** of the reparametrisation.
-/
lemma reparam_facepres {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtnn : ∀ α x, 0 ≤ wt α x) (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (hwtcont : ∀ α, Continuous (wt α))
    (hgQ : ∀ α ∈ sActive, ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q) :
    ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
      p ∈ Q → uMapF hPc sActive wt g hwtnn hwtsum hwtcont (t, p, x) ∈ Q := by
  intro Q hQ t p x hp
  have hQc : Convex ℝ (((↑) : P → Fin k → ℝ) '' Q) := by
    obtain ⟨ S, hS ⟩ := hQ.1;
    exact hS.symm ▸ convex_convexHull ℝ _;
  have h_sum_in_Q : ∑ α ∈ sActive, wt α x • ((g α p : P) : Fin k → ℝ) ∈ Set.image (fun q : P => (q : Fin k → ℝ)) Q := by
    convert hQc.sum_mem _ _ _ <;> aesop;
  convert hQc ( Set.mem_image_of_mem _ hp ) h_sum_in_Q ( show 0 ≤ ( 1 - ( t : ℝ ) ) by linarith [ t.2.1, t.2.2 ] ) ( show 0 ≤ ( t : ℝ ) by linarith [ t.2.1, t.2.2 ] ) ( by linarith [ t.2.1, t.2.2 ] ) using 1;
  simp +decide;
  exact ⟨ fun h => ⟨ uvalF_mem hPc sActive wt g hwtnn hwtsum t p x, h ⟩, fun ⟨ _, h ⟩ => h ⟩

/-
**Adaptation** of the reparametrisation on each cell at time `1`.
-/
lemma reparam_adapted {P : Set (Fin k → ℝ)} [CompactSpace X] [TopologicalSpace T] (hPc : Convex ℝ P)
    (U : ι → Set X) (f : C(P × X, T))
    (sActive : Finset ι) (wt : ι → X → ℝ) (g : ι → C(P, P))
    (hwtnn : ∀ α x, 0 ≤ wt α x) (hwtsum : ∀ x, ∑ α ∈ sActive, wt α x = 1)
    (hwtcont : ∀ α, Continuous (wt α))
    (hwtsub : ∀ α x, x ∉ U α → wt α x = 0)
    (K : Subdivision P)
    (hcell : ∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
      ∀ α, α ∉ A → ∀ x : X, ∀ q q' : P,
        ((q : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
        ((q' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
        wt α x • ((g α q : P) : Fin k → ℝ) = wt α x • ((g α q' : P) : Fin k → ℝ)) :
    ∀ D ∈ K.complex.facets,
      AdaptedTo U k (fun q : closedCell P D × X =>
        f (uMapF hPc sActive wt g hwtnn hwtsum hwtcont (1, q.1.1, q.2), q.2)) := by
  intro D hD
  obtain ⟨A, hAcard, hAeq⟩ := hcell D hD
  use A, hAcard
  intro p p' x hx
  simp at *;
  refine' congr_arg ( fun q => f ( q, x ) ) ( Subtype.ext _ );
  rw [ uMapF_coe, uMapF_coe, uvalF_one, uvalF_one ];
  refine' Finset.sum_congr rfl fun α hα => _;
  by_cases hαA : α ∈ A <;> simp_all +decide [ closedCell ];
  exact hAeq α hαA x _ p.1.2 _ p'.1.2 p.2 p'.2

/-! ## Main `> k` construction -/

/-- **The bi-Lipschitz reparametrisation exists (the `> k` regime).**  This is exactly the
remaining branch of `reparam_biLip_exists`. -/
theorem reparam_biLip_exists_gt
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
    (hf_slice_inv : ∀ p : P, LipschitzWith L (slice p).symm)
    (hcard : ¬ (activeIndices_finite ρ).toFinset.card ≤ k) :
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
  have hPc : Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _
  rcases isEmpty_or_nonempty X with hXe | hXne
  · -- `X` empty: the identity reparametrisation works (everything in `x` is vacuous).
    refine ⟨⟨fun z => z.2.1, by fun_prop⟩, L, fun tp => slice tp.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x; rfl
    · intro t p x; exact h_slice_eq p x
    · refine ⟨(isPolyhedron_has_subdivision hP).some, ?_⟩
      intro D hD
      exact ⟨∅, by simp, fun p p' x _ => isEmptyElim x⟩
    · intro Q hQ t p x hp; exact hp
    · intro tp
      have hp : LipschitzWith L (fun x => f.toFun (tp.2, x)) := by
        simpa using hf_joint.comp (LipschitzWith.prodMk_left tp.2)
      have hfun : (fun x => f.toFun (tp.2, x)) = (slice tp.2 : X → T) := by
        funext x; exact h_slice_eq tp.2 x
      rwa [hfun] at hp
    · intro tp; exact hf_slice_inv tp.2
  · -- The genuine construction.
    have hcover : ∀ x : X, ∃ α, x ∈ U α := by
      intro x
      have hsum : ∑ᶠ α, ρ α x = 1 := ρ.sum_eq_one (Set.mem_univ x)
      have hne : ∃ α, ρ α x ≠ 0 := by
        by_contra hcon; push_neg at hcon
        have hz : ∑ᶠ α, ρ α x = 0 := by simp only [hcon, finsum_zero]
        rw [hsum] at hz; exact one_ne_zero hz
      obtain ⟨α, hα⟩ := hne
      exact ⟨α, hρ α (subset_closure (Function.mem_support.mpr hα))⟩
    set Ut : ι → Set X := fun α => if ρ α = 0 then (∅ : Set X) else U α with hUtdef
    have hUtopen : ∀ α, IsOpen (Ut α) := by
      intro α; rw [hUtdef]; dsimp only; split
      · exact isOpen_empty
      · exact hUopen α
    have hUtsubU : ∀ α x, x ∈ Ut α → x ∈ U α := by
      intro α x hx; rw [hUtdef] at hx; dsimp only at hx
      split at hx
      · exact absurd hx (Set.notMem_empty x)
      · exact hx
    have hcoverUt : ∀ x : X, ∃ α, x ∈ Ut α := by
      intro x
      have hsum : ∑ᶠ α, ρ α x = 1 := ρ.sum_eq_one (Set.mem_univ x)
      have hne : ∃ α, ρ α x ≠ 0 := by
        by_contra hcon; push_neg at hcon
        have hz : ∑ᶠ α, ρ α x = 0 := by simp only [hcon, finsum_zero]
        rw [hsum] at hz; exact one_ne_zero hz
      obtain ⟨α, hα⟩ := hne
      have hρα : ρ α ≠ 0 := by intro h; apply hα; rw [h]; rfl
      refine ⟨α, ?_⟩
      rw [hUtdef]; dsimp only; rw [if_neg hρα]
      exact hρ α (subset_closure (Function.mem_support.mpr hα))
    obtain ⟨sActive, wt, M, hwtnn, hwtsum, hwtoff, hwtlip, hwtsub0⟩ :=
      exists_lipschitz_pou Ut hUtopen hcoverUt
    have hwtsub : ∀ α x, x ∉ U α → wt α x = 0 := fun α x hx =>
      hwtsub0 α x (fun h => hx (hUtsubU α x h))
    have hwtzero : ∀ α, ρ α = 0 → ∀ x, wt α x = 0 := by
      intro α hα x; apply hwtsub0 α x
      rw [hUtdef]; dsimp only; rw [if_pos hα]; exact Set.notMem_empty x
    have hwtcont : ∀ α, Continuous (wt α) := fun α => (hwtlip α).continuous
    have hMlip : ∀ α a b, |wt α a - wt α b| ≤ (M : ℝ) * dist a b := by
      intro α a b
      have h := (hwtlip α).dist_le_mul a b
      rwa [Real.dist_eq] at h
    set cM : ℝ := (sActive.card : ℝ) * (M : ℝ) with hcMdef
    have hcMnn : 0 ≤ cM := by positivity
    set δ : ℝ := 1 / ((L : ℝ) * (L : ℝ) * cM + 1) with hδdef
    have hδpos : 0 < δ := by rw [hδdef]; positivity
    have hsmallR : (L : ℝ) * (L : ℝ) * (cM * δ) < 1 := by
      have hden : 0 < (L : ℝ) * (L : ℝ) * cM + 1 := by positivity
      have hcd : cM * δ = cM / ((L : ℝ) * (L : ℝ) * cM + 1) := by rw [hδdef]; ring
      rw [hcd, show (L : ℝ) * (L : ℝ) * (cM / ((L : ℝ) * (L : ℝ) * cM + 1))
            = ((L : ℝ) * (L : ℝ) * cM) / ((L : ℝ) * (L : ℝ) * cM + 1) by ring,
          div_lt_one hden]
      linarith
    obtain ⟨K, g0, hg0face, hg0cell, hg0disp⟩ :=
      handle_family_exists_fine hP U hUopen ρ hρ hcard δ hδpos
    set g : ι → C(P, P) := fun α => if ρ α = 0 then ContinuousMap.id P else g0 α with hgdef
    have hg_disp : ∀ α ∈ sActive, ∀ p : P,
        ‖((g α p : P) : Fin k → ℝ) - (p : Fin k → ℝ)‖ ≤ δ := by
      intro α hα p
      by_cases h : ρ α = 0
      · simp only [hgdef, if_pos h, ContinuousMap.id_apply, sub_self, norm_zero]; exact hδpos.le
      · simp only [hgdef, if_neg h]
        have := hg0disp α h p; rwa [dist_eq_norm] at this
    have hgQ : ∀ α ∈ sActive, ∀ Q : Set P, IsBoundarySubpolyhedron Q →
        ∀ p : P, p ∈ Q → g α p ∈ Q := by
      intro α hα Q hQ p hp
      by_cases h : ρ α = 0
      · simpa only [hgdef, if_pos h, ContinuousMap.id_apply] using hp
      · simp only [hgdef, if_neg h]
        rcases hg0face α with h0 | h0
        · exact absurd h0 h
        · exact h0 Q hQ p hp
    have hcell : ∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ x : X, ∀ q q' : P,
          ((q : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((q' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          wt α x • ((g α q : P) : Fin k → ℝ) = wt α x • ((g α q' : P) : Fin k → ℝ) := by
      intro D hD
      obtain ⟨A, hAcard, hAconst⟩ := hg0cell D hD
      refine ⟨A, hAcard, ?_⟩
      intro α hαA x q q' hq hq'
      by_cases h : ρ α = 0
      · rw [hwtzero α h x]; simp
      · simp only [hgdef, if_neg h]
        rw [hAconst α hαA q q' hq hq']
    set u : C(I × P × X, P) := uMapF hPc sActive wt g hwtnn hwtsum hwtcont with hudef
    set Lg : ℝ≥0 := ⟨cM * δ, by positivity⟩ with hLgdef
    have hLgcoe : (Lg : ℝ) = cM * δ := rfl
    have hsmallNN : (L : ℝ) * (L : ℝ) * (Lg : ℝ) < 1 := by rw [hLgcoe]; exact hsmallR
    have hcpos : 0 < 1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ) := by linarith [hsmallNN]
    set L' : ℝ≥0 := ⟨(L : ℝ) * (1 + (Lg : ℝ)) + (L : ℝ) / (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)),
        add_nonneg (by positivity) (div_nonneg (by positivity) hcpos.le)⟩ with hL'def
    have hL'coe : (L' : ℝ)
        = (L : ℝ) * (1 + (Lg : ℝ)) + (L : ℝ) / (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)) := rfl
    have hL'lip : (L : ℝ) * (1 + (Lg : ℝ)) ≤ (L' : ℝ) := by
      rw [hL'coe]; exact le_add_of_nonneg_right (div_nonneg (by positivity) hcpos.le)
    have hL'inv : (L : ℝ) ≤ (L' : ℝ) * (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)) := by
      rw [hL'coe]
      have h1 : (L : ℝ) / (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)) * (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ))
          = (L : ℝ) := div_mul_cancel₀ _ hcpos.ne'
      have hexp : ((L : ℝ) * (1 + (Lg : ℝ)) + (L : ℝ) / (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)))
            * (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ))
          = (L : ℝ) * (1 + (Lg : ℝ)) * (1 - (L : ℝ) * (L : ℝ) * (Lg : ℝ)) + (L : ℝ) := by
        rw [add_mul, h1]
      rw [hexp]
      nlinarith [mul_nonneg (mul_nonneg (L.coe_nonneg)
        (by positivity : (0 : ℝ) ≤ 1 + (Lg : ℝ))) hcpos.le]
    have hslcLip : ∀ p : P, LipschitzWith L (slice p) := by
      intro p
      have hp : LipschitzWith L (fun x => f.toFun (p, x)) := by
        simpa using hf_joint.comp (LipschitzWith.prodMk_left p)
      have hfun : (fun x => f.toFun (p, x)) = (slice p : X → T) := by
        funext x; exact h_slice_eq p x
      rwa [hfun] at hp
    have hslcInv : ∀ p : P, LipschitzWith L (slice p).symm := hf_slice_inv
    have hjoint : ∀ (x : X) (p p' : P),
        dist (slice p x) (slice p' x) ≤ (L : ℝ) * dist p p' := by
      intro x p p'
      have heq : dist ((p, x) : P × X) (p', x) = dist p p' := by
        rw [Prod.dist_eq, dist_self]; exact max_eq_left dist_nonneg
      rw [← h_slice_eq p x, ← h_slice_eq p' x]
      calc dist (f (p, x)) (f (p', x))
            ≤ (L : ℝ) * dist ((p, x) : P × X) (p', x) := hf_joint.dist_le_mul _ _
        _ = (L : ℝ) * dist p p' := by rw [heq]
    have hslices : ∀ tp : I × P, ∃ Φ : X ≃ₜ T,
        (∀ x, Φ x = slice (u (tp.1, tp.2, x)) x) ∧
        LipschitzWith L' (Φ : X → T) ∧ LipschitzWith L' (Φ.symm : T → X) := by
      intro tp
      have hgxLip : LipschitzWith Lg (fun x => u (tp.1, tp.2, x)) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        have hbound := uvalF_xLip sActive wt g (M : ℝ) δ M.coe_nonneg hMlip hwtsum
          tp.1 tp.2 (fun α hα => hg_disp α hα tp.2) x y
        rw [Subtype.dist_eq, hudef, uMapF_coe, uMapF_coe, dist_eq_norm]
        refine hbound.trans (le_of_eq ?_)
        rw [hLgcoe, hcMdef]
      obtain ⟨Φ, hΦeq, hΦlip, hΦinv⟩ :=
        exists_slice_homeo slice L Lg hslcLip hslcInv hjoint
          (fun x => u (tp.1, tp.2, x)) hgxLip hsmallNN L' hL'lip hL'inv
      exact ⟨Φ, fun x => by simpa using hΦeq x, hΦlip, hΦinv⟩
    choose Slice hSlice using hslices
    refine ⟨u, L', Slice, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x
      apply Subtype.ext
      rw [hudef, uMapF_coe]
      exact uvalF_zero sActive wt g p x
    · intro t p x
      rw [(hSlice (t, p)).1 x]
      exact h_slice_eq _ x
    · refine ⟨K, ?_⟩
      rw [hudef]
      exact reparam_adapted hPc U f sActive wt g hwtnn hwtsum hwtcont hwtsub K hcell
    · intro Q hQ t p x hp
      rw [hudef]
      exact reparam_facepres hPc sActive wt g hwtnn hwtsum hwtcont hgQ Q hQ t p x hp
    · intro tp; exact (hSlice tp).2.1
    · intro tp; exact (hSlice tp).2.2

end FamiliesOfMapsB01
end Submission