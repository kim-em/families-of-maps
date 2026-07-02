import Mathlib

/-!
# Bi-Lipschitz slice homeomorphism via a small Lipschitz reparametrisation

For the bi-Lipschitz case of Morrison–Walker B.0.1 the time-`t` slice of the homotopy is
`x ↦ f (u (t,p,x), x) = slice (u (t,p,x)) x`, i.e. the bundled family `slice : P → (X ≃ₜ T)`
evaluated along an `x`-dependent reparametrisation `g x := u (t,p,x)`.  When `g` is Lipschitz
with a sufficiently small constant, this slice is again a bi-Lipschitz homeomorphism:

* **injective / lower bound**: `dist (slice (g x) x) (slice (g y) y) ≥ (1/L − L·Lg)·dist x y`;
* **surjective**: for any target `τ`, the map `x ↦ (slice (g x)).symm τ` is a contraction
  (constant `L²·Lg < 1`), so it has a (unique) fixed point — a preimage of `τ`;
* hence (X compact, T Hausdorff) the slice is a homeomorphism, bi-Lipschitz with a constant
  depending only on `L` and `Lg`.

This is the analytic core that makes the bi-Lipschitz reparametrisation keep homeomorphism
slices; the geometric input (a face-preserving, per-cell-`≤k`, *near-identity* handle family
making `Lg` small) is supplied separately.
-/

open scoped NNReal Topology

namespace Submission
namespace FamiliesOfMapsB01

variable {X T P : Type*} [MetricSpace X] [MetricSpace T] [PseudoMetricSpace P]

/-
**Surjectivity of the perturbed slice** via the Banach fixed-point theorem.
-/
lemma slice_surjective
    [CompleteSpace X] [Nonempty X]
    (slc : P → (X ≃ₜ T)) (L Lg : ℝ≥0)
    (hslcInv : ∀ p, LipschitzWith L (slc p).symm)
    (hjoint : ∀ (x : X) (p p' : P), dist (slc p x) (slc p' x) ≤ (L : ℝ) * dist p p')
    (g : X → P) (hg : LipschitzWith Lg g)
    (hsmall : (L : ℝ) * L * Lg < 1) :
    Function.Surjective (fun x => slc (g x) x) := by
  intro τ
  set Ψ : X → X := fun x => (slc (g x)).symm τ;
  have h_fixed_point : ∃ x, Ψ x = x := by
    have h_contractive : ContractingWith (L * L * Lg) Ψ := by
      refine' ⟨ hsmall, _ ⟩;
      rw [ lipschitzWith_iff_dist_le_mul ] at *;
      intro x y
      have h_dist : dist ((slc (g y)).symm τ) ((slc (g x)).symm τ) ≤ L * dist ((slc (g y)) ((slc (g y)).symm τ)) ((slc (g x)) ((slc (g y)).symm τ)) := by
        convert hslcInv ( g x ) |> fun h => h.dist_le_mul _ _ using 1;
        simp +decide [ dist_comm ];
      rw [ dist_comm ] at h_dist;
      refine' le_trans h_dist _;
      refine' le_trans ( mul_le_mul_of_nonneg_left ( hjoint _ _ _ ) ( NNReal.coe_nonneg _ ) ) _;
      simpa [ mul_assoc, dist_comm ] using mul_le_mul_of_nonneg_left ( hg y x ) ( by positivity : ( 0 : ℝ ) ≤ L * L );
    have := h_contractive.fixedPoint_isFixedPt; aesop;
  grind +suggestions

/-
**The perturbed slice is a bi-Lipschitz homeomorphism.**
-/
lemma exists_slice_homeo
    [CompactSpace X] [Nonempty X]
    (slc : P → (X ≃ₜ T)) (L Lg : ℝ≥0)
    (hslcLip : ∀ p, LipschitzWith L (slc p))
    (hslcInv : ∀ p, LipschitzWith L (slc p).symm)
    (hjoint : ∀ (x : X) (p p' : P), dist (slc p x) (slc p' x) ≤ (L : ℝ) * dist p p')
    (g : X → P) (hg : LipschitzWith Lg g)
    (hsmall : (L : ℝ) * L * Lg < 1)
    (L' : ℝ≥0)
    (hL'lip : (L : ℝ) * (1 + Lg) ≤ L')
    (hL'inv : (L : ℝ) ≤ L' * (1 - (L : ℝ) * L * Lg)) :
    ∃ Φ : X ≃ₜ T, (∀ x, Φ x = slc (g x) x) ∧
      LipschitzWith L' (Φ : X → T) ∧ LipschitzWith L' (Φ.symm : T → X) := by
  -- Let `Φ₀ : X → T := fun x => slc (g x) x`. We need to show that `Φ₀` is a bi-Lipschitz homeomorphism.
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ (Φ₀ : X ≃ₜ T), (∀ x, Φ₀ x = (slc (g x)) x) := by
    have h_cont : Continuous (fun x => (slc (g x)) x) := by
      refine' continuous_iff_continuousAt.2 fun x => _;
      refine' tendsto_iff_dist_tendsto_zero.mpr _;
      -- By the properties of the Lipschitz functions and the continuity of $g$, we can bound the distance.
      have h_bound : ∀ b, dist ((slc (g b)) b) ((slc (g x)) x) ≤ L * dist b x + L * Lg * dist b x := by
        intro b
        have h_bound : dist ((slc (g b)) b) ((slc (g x)) x) ≤ dist ((slc (g b)) b) ((slc (g b)) x) + dist ((slc (g b)) x) ((slc (g x)) x) := by
          exact dist_triangle _ _ _;
        exact h_bound.trans ( add_le_add ( hslcLip _ |> LipschitzWith.dist_le_mul |> fun h => h _ _ ) ( hjoint _ _ _ |> le_trans <| mul_le_mul_of_nonneg_left ( hg.dist_le_mul _ _ ) <| by positivity ) ) |> le_trans <| by simp +decide [ mul_assoc, mul_comm, mul_left_comm ] ;
      exact squeeze_zero ( fun _ => dist_nonneg ) h_bound ( Continuous.tendsto' ( by continuity ) _ _ ( by simp +decide ) );
    have h_inj : Function.Injective (fun x => (slc (g x)) x) := by
      have h_lower_bound : ∀ x y : X, dist ((slc (g x)) x) ((slc (g y)) y) ≥ ((1 / L : ℝ) - L * Lg) * dist x y := by
        intro x y
        have h_lower_bound_step : dist ((slc (g y)) x) ((slc (g y)) y) ≥ (1 / L : ℝ) * dist x y := by
          have := hslcInv ( g y );
          have := this.dist_le_mul ( ( slc ( g y ) ) x ) ( ( slc ( g y ) ) y ) ; simp_all +decide ;
          by_cases hL : L = 0 <;> simp_all +decide [ mul_comm ];
          rwa [ ← div_eq_mul_inv, div_le_iff₀' ( by positivity ) ];
        have h_lower_bound_step2 : dist ((slc (g x)) x) ((slc (g y)) x) ≤ L * Lg * dist x y := by
          exact le_trans ( hjoint x _ _ ) ( by simpa [ mul_assoc ] using mul_le_mul_of_nonneg_left ( hg.dist_le_mul x y ) ( NNReal.coe_nonneg L ) );
        linarith [ dist_triangle_left ( ( slc ( g y ) ) x ) ( ( slc ( g y ) ) y ) ( ( slc ( g x ) ) x ) ];
      intro x y hxy
      have h_dist : dist x y = 0 := by
        by_cases hL : L = 0 <;> simp_all +decide [ div_eq_mul_inv ];
        · exact hslcLip ( g x ) x y;
        · contrapose! h_lower_bound;
          refine' ⟨ x, y, _ ⟩ ; simp_all +decide;
          rw [ inv_eq_one_div, lt_div_iff₀ ] <;> first | positivity | nlinarith [ show ( L : ℝ ) > 0 from NNReal.coe_pos.mpr ( pos_iff_ne_zero.mpr hL ) ] ;
      exact dist_eq_zero.mp h_dist;
    have h_surj : Function.Surjective (fun x => (slc (g x)) x) := by
      apply slice_surjective slc L Lg hslcInv hjoint g hg hsmall;
    refine' ⟨ _, _ ⟩;
    fapply Homeomorph.mk;
    exact Equiv.ofBijective _ ⟨ h_inj, h_surj ⟩;
    all_goals norm_num;
    · exact h_cont;
    · exact Continuous.continuous_symm_of_equiv_compact_to_t2 h_cont
  refine' ⟨ Φ₀, hΦ₀, _, _ ⟩;
  · rw [ lipschitzWith_iff_dist_le_mul ];
    intro x y
    have h_dist : dist (slc (g x) x) (slc (g y) y) ≤ L * dist x y + L * Lg * dist x y := by
      have h_dist : dist (slc (g x) x) (slc (g y) y) ≤ dist (slc (g x) x) (slc (g x) y) + dist (slc (g x) y) (slc (g y) y) := by
        exact dist_triangle _ _ _;
      exact h_dist.trans ( add_le_add ( hslcLip _ |> fun h => h.dist_le_mul _ _ ) ( hjoint _ _ _ |> le_trans <| mul_le_mul_of_nonneg_left ( hg.dist_le_mul _ _ ) <| NNReal.coe_nonneg _ ) ) |> le_trans <| by ring_nf; norm_num;
    simpa only [ hΦ₀ ] using h_dist.trans ( by nlinarith [ @dist_nonneg _ _ x y ] );
  · -- For any `a b : T`, set `x := Φ.symm a`, `y := Φ.symm b` (so `Φ x = a`, `Φ y = b`). The lower bound gives `dist a b ≥ ((1 - L*L*Lg)/L)*dist x y`, hence `dist (Φ.symm a) (Φ.symm b) = dist x y ≤ (L/(1 - L*L*Lg))*dist a b ≤ L'*dist a b` (from `hL'inv` and `1 - L*L*Lg > 0`).
    have h_lower_bound : ∀ x y : X, dist (Φ₀ x) (Φ₀ y) ≥ ((1 - L * L * Lg) / L) * dist x y := by
      intro x y;
      have h_lower_bound : dist (slc (g y) x) (slc (g y) y) ≥ (1 / L : ℝ) * dist x y := by
        by_cases hL : L = 0 <;> simp_all +decide [ div_eq_inv_mul ];
        rw [ inv_mul_le_iff₀ ( by positivity ) ];
        simpa using hslcInv ( g y ) |> fun h => h.dist_le_mul ( slc ( g y ) x ) ( slc ( g y ) y );
      have h_lower_bound : dist (slc (g x) x) (slc (g y) x) ≤ L * Lg * dist x y := by
        exact le_trans ( hjoint x _ _ ) ( by simpa [ mul_assoc ] using mul_le_mul_of_nonneg_left ( hg.dist_le_mul x y ) ( NNReal.coe_nonneg L ) );
      by_cases hL : L = 0 <;> simp_all +decide [ div_eq_inv_mul, mul_assoc ];
      have := dist_triangle_left ( slc ( g y ) x ) ( slc ( g y ) y ) ( slc ( g x ) x ) ; simp_all +decide [ mul_comm ];
      nlinarith [ show 0 < ( L : ℝ ) by positivity, inv_mul_cancel_left₀ ( show ( L : ℝ ) ≠ 0 by positivity ) ( dist x y ) ];
    rw [ lipschitzWith_iff_dist_le_mul ];
    intro x y; specialize h_lower_bound ( Φ₀.symm x ) ( Φ₀.symm y ) ; simp_all +decide [ div_mul_eq_mul_div ] ;
    by_cases hL : L = 0 <;> simp_all +decide [ mul_assoc, mul_comm ];
    · cases hslcInv ( g ( Classical.arbitrary X ) ) x y ; aesop;
    · rw [ div_le_iff₀ ( by positivity ) ] at h_lower_bound;
      simp_all +decide [ ← hΦ₀ ];
      nlinarith [ show 0 < ( L : ℝ ) by positivity, show 0 ≤ dist x y by positivity, show 0 ≤ dist ( Φ₀.symm x ) ( Φ₀.symm y ) by positivity ]

end FamiliesOfMapsB01
end Submission