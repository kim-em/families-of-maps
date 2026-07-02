import VersoManual
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "9.2. A Lipschitz Partition of Unity" =>
%%%
tag := "lipschitz-pou"
file := some "lipschitz-pou"
number := false
%%%

The given $`r_\alpha` are merely continuous, but the coming estimate (9.4) needs
weights that are Lipschitz in $`x`. We build our own.

First trim the cover: let $`U^\flat_\alpha := U_\alpha` if $`r_\alpha \not\equiv 0` and
$`U^\flat_\alpha := \emptyset` otherwise. The $`U^\flat_\alpha` still cover $`X` (as in
the easy regime, every $`x` has an active $`\alpha` with $`r_\alpha(x) \ne 0`, and then
$`x \in U^\flat_\alpha`).

# Proposition 9.2.1
%%%
number := false
%%%

*Proposition 9.2.1.* _Let $`X` be a compact metric space and $`\{V_\alpha\}` an open
cover. Then there are a finite index set $`A_0`, functions
$`\varpi_\alpha : X \to [0,\infty)`, and a constant $`M`, such that: each
$`\varpi_\alpha` is $`M`-Lipschitz and nonnegative; $`\varpi_\alpha \equiv 0` for
$`\alpha \notin A_0`; $`\sum_{\alpha \in A_0} \varpi_\alpha \equiv 1`; and
$`\varpi_\alpha = 0` outside $`V_\alpha` for every $`\alpha`._

_Proof._ If $`X = \emptyset` there is nothing to prove. If some $`V_{\alpha_0} = X`,
take $`\varpi_{\alpha_0} \equiv 1` and all others $`0`. Otherwise every complement
$`V_\alpha^{\mathrm c}` is nonempty and closed. By compactness choose a finite
subcover, indexed by $`A_0`. For $`\alpha \in A_0` let
$`\varphi_\alpha(x) := \operatorname{dist}(x, V_\alpha^{\mathrm c})`: nonnegative,
$`1`-Lipschitz, vanishing exactly off $`V_\alpha` (the complement is closed), and
positive on $`V_\alpha`. The sum $`\Sigma := \sum_{\alpha \in A_0}\varphi_\alpha` is
continuous and everywhere positive (each point is in some $`V_\alpha`,
$`\alpha \in A_0`), hence on the compact $`X` bounded below by some $`m > 0` and above
by some $`B`. Set $`\varpi_\alpha := \varphi_\alpha / \Sigma` for $`\alpha \in A_0` (and
$`0` otherwise). These are nonnegative, sum to $`1`, vanish off $`V_\alpha`, and are
Lipschitz: a quotient of a bounded Lipschitz function by a Lipschitz function bounded
below is Lipschitz, with constant expressible in terms of the Lipschitz constants,
$`B` and $`m` (numerator:
$`|\varphi(x)\Sigma(y) - \varphi(y)\Sigma(x)| \le (B + B\,|A_0|)\, d(x,y)` by adding
and subtracting $`\varphi(y)\Sigma(y)`; denominator $`\ge m^2`). $`\blacksquare`


In Lean, the finite subcover, the Lipschitz quotient bound, the normalization
step, and the assembled partition of unity are:

```lean
open scoped NNReal Topology
open Metric

namespace Submission
namespace FamiliesOfMapsB01

/-- A finite subcover, in membership form. -/
lemma exists_finite_subcover_mem {ι X : Type*} [TopologicalSpace X] [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α)) (hcover : ∀ x : X, ∃ α, x ∈ U α) :
    ∃ sActive : Finset ι, ∀ x : X, ∃ α ∈ sActive, x ∈ U α := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ α, U α := fun x _ => Set.mem_iUnion.mpr (hcover x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcov
  exact ⟨t, fun x => by have := ht (Set.mem_univ x); simpa using this⟩
```

```lean
/-
Quotient of a bounded Lipschitz function by a Lipschitz function bounded below is
Lipschitz, with an explicit constant.
-/
lemma abs_div_sub_div_le {X : Type*} [PseudoMetricSpace X] {f S : X → ℝ} {Lf LS B m : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ Lf * dist x y) (hS : ∀ x y, |S x - S y| ≤ LS * dist x y)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (hSB : ∀ x, S x ≤ B) (hSm : ∀ x, m ≤ S x)
    (hm : 0 < m) :
    ∀ x y, |f x / S x - f y / S y| ≤ ((Lf * B + B * LS) / m ^ 2) * dist x y := by
  intro x y
  have : f x * S y - f y * S x = (f x - f y) * S y + f y * (S y - S x) := by ring
  have : abs (f x * S y - f y * S x) ≤ (Lf * B + B * LS) * dist x y := by
    exact abs_le.mpr ⟨ by nlinarith [ abs_le.mp ( hf x y ), abs_le.mp ( hS x y ), hf0 x, hf0 y, hfB x, hfB y, hSB x, hSB y, hSm x, hSm y ], by nlinarith [ abs_le.mp ( hf x y ), abs_le.mp ( hS x y ), hf0 x, hf0 y, hfB x, hfB y, hSB x, hSB y, hSm x, hSm y ] ⟩
  generalize_proofs at *;
  rw [ div_sub_div, abs_div ];
  · rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> try positivity;
    · exact mul_le_mul ( by simpa only [ mul_comm ] using this ) ( by rw [ abs_of_nonneg ( mul_nonneg ( by linarith [ hSm x ] ) ( by linarith [ hSm y ] ) ) ] ; nlinarith [ hSm x, hSm y ] ) ( by positivity ) ( by nlinarith [ abs_le.mp this ] );
    · exact abs_pos.mpr ( mul_ne_zero ( by linarith [ hSm x ] ) ( by linarith [ hSm y ] ) );
  · linarith [ hSm x ];
  · linarith [ hSm y ]
```

```lean
/-- Assembly step: from a finite family `φ` of `1`-Lipschitz, nonnegative, `B`-bounded,
subordinate functions whose sum over `sActive` is bounded in `[m, B]` with `m > 0`, normalise
to a Lipschitz partition of unity. -/
lemma lipschitz_pou_of_data {ι X : Type*} [PseudoMetricSpace X] (U : ι → Set X)
    (sActive : Finset ι) (φ : ι → X → ℝ) (m B : ℝ) (hm : 0 < m)
    (hφnn : ∀ α x, 0 ≤ φ α x)
    (hφlip : ∀ α, ∀ x y, |φ α x - φ α y| ≤ dist x y)
    (hφB : ∀ α x, φ α x ≤ B)
    (hφsub : ∀ α x, x ∉ U α → φ α x = 0)
    (hSm : ∀ x, m ≤ ∑ α ∈ sActive, φ α x)
    (hSB : ∀ x, ∑ α ∈ sActive, φ α x ≤ B) :
    ∃ (σ : ι → X → ℝ) (M : ℝ≥0),
      (∀ α x, 0 ≤ σ α x) ∧
      (∀ x, ∑ α ∈ sActive, σ α x = 1) ∧
      (∀ α, α ∉ sActive → ∀ x, σ α x = 0) ∧
      (∀ α, LipschitzWith M (σ α)) ∧
      (∀ α x, x ∉ U α → σ α x = 0) := by
  classical
  set S : X → ℝ := fun x => ∑ α ∈ sActive, φ α x with hSdef
  have hSpos : ∀ x, 0 < S x := fun x => lt_of_lt_of_le hm (hSm x)
  have hSlip : ∀ x y, |S x - S y| ≤ (sActive.card : ℝ) * dist x y := by
    intro x y
    rw [hSdef]; simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun α _ => hφlip α x y)).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun α x => if α ∈ sActive then φ α x / S x else 0,
    Real.toNNReal ((1 * B + B * sActive.card) / m ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro α x; by_cases h : α ∈ sActive
    · simp only [if_pos h]; exact div_nonneg (hφnn α x) (hSpos x).le
    · simp [if_neg h]
  · intro x
    rw [Finset.sum_congr rfl (fun α hα => if_pos hα), ← Finset.sum_div, div_self (hSpos x).ne']
  · intro α hα x; simp [if_neg hα]
  · intro α
    by_cases h : α ∈ sActive
    · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      simp only [if_pos h, Real.dist_eq]
      have hB0 : 0 ≤ B := le_trans (le_trans hm.le (hSm x)) (hSB x)
      rw [Real.coe_toNNReal _ (by positivity)]
      exact abs_div_sub_div_le (fun a b => (one_mul (dist a b)).symm ▸ hφlip α a b)
        hSlip (hφnn α) (hφB α) hSB hSm hm x y
    · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      simp only [if_neg h, dist_self]
      positivity
  · intro α x hx; by_cases h : α ∈ sActive
    · simp only [if_pos h]; rw [hφsub α x hx, zero_div]
    · simp [if_neg h]
```

```lean
/-- **Lipschitz partition of unity subordinate to an open cover.** -/
lemma exists_lipschitz_pou {ι X : Type*} [MetricSpace X] [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (hcover : ∀ x : X, ∃ α, x ∈ U α) :
    ∃ (sActive : Finset ι) (σ : ι → X → ℝ) (M : ℝ≥0),
      (∀ α x, 0 ≤ σ α x) ∧
      (∀ x, ∑ α ∈ sActive, σ α x = 1) ∧
      (∀ α, α ∉ sActive → ∀ x, σ α x = 0) ∧
      (∀ α, LipschitzWith M (σ α)) ∧
      (∀ α x, x ∉ U α → σ α x = 0) := by
  classical
  by_cases huniv : ∃ α₀, U α₀ = Set.univ
  · -- Degenerate case: one set is everything; use the single indicator `1`.
    obtain ⟨α₀, hα₀⟩ := huniv
    refine ⟨{α₀}, fun α => if α = α₀ then (fun _ => 1) else (fun _ => 0), 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro α x; by_cases h : α = α₀ <;> simp [h]
    · intro x; simp
    · intro α hα x; have h : α ≠ α₀ := by rintro rfl; exact hα (Finset.mem_singleton_self _)
      simp [h]
    · intro α; dsimp only; split <;> exact LipschitzWith.const _
    · intro α x hx; by_cases h : α = α₀
      · exact absurd (hα₀ ▸ Set.mem_univ x) (h ▸ hx)
      · simp [h]
  · -- Generic case: every `(U α)ᶜ` is nonempty, so `infDist · (U α)ᶜ` is positive on `U α`.
    push_neg at huniv
    obtain ⟨sActive, hsActive⟩ := exists_finite_subcover_mem U hUopen hcover
    set φ : ι → X → ℝ := fun α x => if α ∈ sActive then Metric.infDist x (U α)ᶜ else 0 with hφdef
    have hsum : ∀ x, ∑ α ∈ sActive, φ α x = ∑ α ∈ sActive, Metric.infDist x (U α)ᶜ :=
      fun x => Finset.sum_congr rfl (fun α hα => if_pos hα)
    have hcont : Continuous (fun x => ∑ α ∈ sActive, Metric.infDist x (U α)ᶜ) := by fun_prop
    have hpos : ∀ x, 0 < ∑ α ∈ sActive, Metric.infDist x (U α)ᶜ := by
      intro x
      obtain ⟨α, hα, hxα⟩ := hsActive x
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun β _ => Metric.infDist_nonneg) hα)
      rw [← (infDist_pos_iff_notMem_closure (Set.nonempty_compl.2 (huniv α))),
        (hUopen α).isClosed_compl.closure_eq]
      exact fun hc => hc hxα
    obtain ⟨m, hm_pos, hm⟩ : ∃ m, 0 < m ∧ ∀ x, m ≤ ∑ α ∈ sActive, Metric.infDist x (U α)ᶜ := by
      rcases isEmpty_or_nonempty X with hX | hX
      · exact ⟨1, one_pos, fun x => (hX.false x).elim⟩
      · obtain ⟨x₀, _, hx₀⟩ :=
          isCompact_univ.exists_isMinOn ⟨hX.some, Set.mem_univ _⟩ hcont.continuousOn
        exact ⟨_, hpos x₀, fun x => hx₀ (Set.mem_univ x)⟩
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ∑ α ∈ sActive, Metric.infDist x (U α)ᶜ ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_range hcont).bddAbove
      exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
    obtain ⟨σ, M, h1, h2, h3, h4, h5⟩ :=
      lipschitz_pou_of_data U sActive φ m B hm_pos
        (fun α x => by by_cases hα : α ∈ sActive <;> simp [hφdef, hα, Metric.infDist_nonneg])
        (fun α x y => by
          by_cases hα : α ∈ sActive
          · simp only [hφdef, if_pos hα]
            have h := (Metric.lipschitz_infDist_pt (U α)ᶜ).dist_le_mul x y
            simpa [Real.dist_eq] using h
          · simp [hφdef, hα])
        (fun α x => by
          by_cases hα : α ∈ sActive
          · simp only [hφdef, if_pos hα]
            exact le_trans (Finset.single_le_sum
              (f := fun β => Metric.infDist x (U β)ᶜ) (fun β _ => Metric.infDist_nonneg) hα) (hB x)
          · simp only [hφdef, if_neg hα]
            exact le_trans (le_trans hm_pos.le (hm x)) (hB x))
        (fun α x hx => by
          by_cases hα : α ∈ sActive
          · simp only [hφdef, if_pos hα]
            exact Metric.infDist_zero_of_mem (by simpa using hx)
          · simp [hφdef, hα])
        (fun x => by rw [hsum]; exact hm x)
        (fun x => by rw [hsum]; exact hB x)
    exact ⟨sActive, σ, M, h1, h2, h3, h4, h5⟩

end FamiliesOfMapsB01
end Submission
```

Apply this to $`\{U^\flat_\alpha\}`, obtaining a finite set $`A_0` of indices, weights
$`\varpi_\alpha`, and a Lipschitz constant $`M`. By construction,
$`\varpi_\alpha \equiv 0` whenever $`r_\alpha \equiv 0` (its trimmed set is empty), and
$`\varpi_\alpha = 0` outside $`U_\alpha`.


(The trimming of the cover — $`U^\flat_\alpha := \emptyset` when
$`r_\alpha \equiv 0` — happens at the call site, in the
{ref "bilip-reparam"}[main construction].)
