import VersoManual
import Mathlib
import FamiliesOfMaps.Statement

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "7.2. The Regular Triangulation" =>
%%%
tag := "regular"
file := some "regular"
number := false
%%%

Fix a *height function* $`w : S \to \mathbb R`. Call an affine function $`\ell` on
$`\mathbb R^k` (i.e. $`\ell = \varphi + b` with $`\varphi` linear, $`b \in \mathbb R`)
*feasible* if $`\ell(v) \le w(v)` for all $`v \in S`. The *contact set* of a
feasible $`\ell` is $`\sigma_\ell := \{v \in S : \ell(v) = w(v)\}`. A subset
$`\sigma \subseteq S` is a *contact set* if it equals $`\sigma_\ell` for some feasible
$`\ell`. The faces of the regular triangulation are the nonempty contact sets.

```lean
open Set Geometry
open scoped Topology BigOperators

namespace Submission
namespace FamiliesOfMapsB01Regular

variable {k : ℕ}

/-- A *contact set* of the height function `w` on `S`: the vertices on which some
supporting affine function `ℓ = φ + b ≤ w` touches `w`. -/
def IsContactSet (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    (σ : Finset (Fin k → ℝ)) : Prop :=
  ∃ (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ v ∈ S, φ v + b ≤ w v) ∧ (∀ v : (Fin k → ℝ), v ∈ σ ↔ (v ∈ S ∧ φ v + b = w v))
```

```lean
/-- A contact set is a subset of `S`. -/
lemma IsContactSet.subset_S {w : (Fin k → ℝ) → ℝ} {S σ : Finset (Fin k → ℝ)}
    (h : IsContactSet w S σ) : σ ⊆ S := by
  obtain ⟨φ, b, _, hσ⟩ := h
  intro v hv
  exact ((hσ v).mp hv).1
```


The Lean development takes the five steps (a)–(e) of the informal proof in a
slightly different order — gluing first, then tilting, genericity, covering,
and assembly — so we follow the code, keeping the informal lettering.

# (7.2.c) Gluing
%%%
number := false
%%%

*(7.2.c) Gluing.* _For contact sets $`\sigma` (of $`\ell_1`) and $`\tau` (of
$`\ell_2`),_
$$`\operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau) \;\subseteq\; \operatorname{conv}(\sigma \cap \tau).`

Let $`x` be in the intersection; write $`x = \sum_{v \in \sigma} a_v v = \sum_{v\in\tau} b_v v` as convex combinations. Consider the _average_
$`\ell := \tfrac12(\ell_1 + \ell_2)`, feasible, with slack
$`g := w - \ell \ge 0` on $`S`, vanishing exactly on $`\sigma \cap \tau` (a point where
$`g=0` must have $`\ell_1 = w` _and_ $`\ell_2 = w`). Integrating the slack against the
two weight systems: since $`\ell_1 = w` on $`\sigma`,
$$`\sum_{v\in\sigma} a_v\, g(v) = \sum_{v \in \sigma} a_v \bigl(\ell_1(v) - \ell(v)\bigr) = \tfrac12\bigl(\ell_1(x) - \ell_2(x)\bigr),`

using that affine functions pass through convex combinations; symmetrically
$`\sum_{v\in\tau} b_v\,g(v) = \tfrac12(\ell_2(x) - \ell_1(x))`. Both left-hand sides
are sums of nonnegative terms and they are negatives of each other, so both vanish;
hence $`a_v\,g(v) = 0` for every $`v \in \sigma`, i.e. the weights $`a` are supported on
$`\{g = 0\} = \sigma\cap\tau`. Thus $`x \in \operatorname{conv}(\sigma\cap\tau)`.

```lean
/-
**Intersection of two contact sets glues nicely.** For contact sets `σ` (of `ℓ₁`) and
`τ` (of `ℓ₂`), a point in `convexHull σ ∩ convexHull τ` already lies in
`convexHull (σ ∩ τ)`.  Proof: the average `ℓ = (ℓ₁+ℓ₂)/2 ≤ w` touches `w` exactly on
`σ ∩ τ`; the slack `g = w - ℓ ≥ 0` integrates to `(ℓ₁(x)-ℓ₂(x))/2` against the `σ`-weights
and to its negative against the `τ`-weights, forcing both to vanish and the `σ`-weights to
be supported on `σ ∩ τ`.
-/
set_option maxHeartbeats 4000000 in
theorem IsContactSet_inter
    (w : (Fin k → ℝ) → ℝ) (S σ τ : Finset (Fin k → ℝ))
    (hσ : IsContactSet w S σ) (hτ : IsContactSet w S τ) :
    convexHull ℝ (σ : Set (Fin k → ℝ)) ∩ convexHull ℝ (τ : Set (Fin k → ℝ))
      ⊆ convexHull ℝ ((σ ∩ τ : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  intro x hx;
  obtain ⟨a, ha⟩ : ∃ a : (Fin k → ℝ) → ℝ, (∑ v ∈ σ, a v = 1) ∧ (∀ v ∈ σ, 0 ≤ a v) ∧ x = ∑ v ∈ σ, a v • v := by
    simp_all +decide [ convexHull_eq ];
    obtain ⟨ ⟨ ι, t, w, hw₁, hw₂, x, hx₁, rfl ⟩, _ ⟩ := hx;
    refine' ⟨ fun v => ∑ i ∈ t.filter ( fun i => x i = v ), w i, _, _, _ ⟩ <;> simp_all +decide [ Finset.centerMass ];
    · rw [ ← hw₂, Finset.sum_fiberwise_of_maps_to ] ; aesop;
    · exact fun v hv => Finset.sum_nonneg fun i hi => hw₁ i <| Finset.mem_filter.mp hi |>.1;
    · simp +decide [ Finset.sum_filter, Finset.sum_smul ];
      rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; aesop;
  obtain ⟨b, hb⟩ : ∃ b : (Fin k → ℝ) → ℝ, (∑ v ∈ τ, b v = 1) ∧ (∀ v ∈ τ, 0 ≤ b v) ∧ x = ∑ v ∈ τ, b v • v := by
    have := hx.2;
    rw [ mem_convexHull_iff_exists_fintype ] at this;
    obtain ⟨ ι, _, w, z, hw, hw', hz, rfl ⟩ := this;
    refine' ⟨ fun v => ∑ i ∈ Finset.univ.filter ( fun i => z i = v ), w i, _, _, _ ⟩ <;> simp_all +decide [ Finset.sum_filter ];
    · rw [ ← hw', Finset.sum_comm ] ; aesop;
    · exact fun v hv => Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [ hw i ] ;
    · simp +decide [ ← ha.2.2, Finset.sum_comm, Finset.sum_smul ];
      exact Finset.sum_congr rfl fun i hi => by aesop;
  obtain ⟨φ₁, b₁, hφ₁, hb₁⟩ := hσ
  obtain ⟨φ₂, b₂, hφ₂, hb₂⟩ := hτ;
  -- Compute the σ-slack and τ-slack.
  have hσ_slack : ∑ v ∈ σ, a v * (w v - (φ₁ v + b₁ + φ₂ v + b₂) / 2) = (φ₁ x + b₁ - φ₂ x - b₂) / 2 := by
    simp +decide [ ← hb₁, ← hb₂, ha.2.2, hb.2.2, Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, mul_sub, sub_mul, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv ];
    rw [ ← Finset.sum_congr rfl fun v hv => by rw [ ← hb₁ v |>.1 hv |>.2 ] ] ; norm_num [ Finset.sum_add_distrib, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, ha.1 ] ; ring;
    norm_num [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul, ha.1 ] ; ring
  have hτ_slack : ∑ v ∈ τ, b v * (w v - (φ₁ v + b₁ + φ₂ v + b₂) / 2) = (φ₂ x + b₂ - φ₁ x - b₁) / 2 := by
    have hτ_slack : ∑ v ∈ τ, b v * w v = φ₂ x + b₂ := by
      rw [ hb.2.2 ];
      rw [ Finset.sum_congr rfl fun v hv => by rw [ ← hb₂ v |>.1 hv |>.2 ] ] ; simp +decide [ mul_add, Finset.sum_add_distrib, ← Finset.sum_mul _ _ _, hb.1 ];
    simp +decide [ mul_sub, ← Finset.sum_mul _ _ _, hb.1, hb.2.1, hb.2.2, hτ_slack ] ; ring;
    norm_num [ Finset.sum_add_distrib, ← Finset.mul_sum _ _ _, ← Finset.sum_mul, hb.1 ] ; ring;
  -- Since $a v * (w v - (φ₁ v + b₁ + φ₂ v + b₂) / 2) \geq 0$ for all $v \in σ$, and their sum is zero, each term must be zero.
  have hσ_zero : ∀ v ∈ σ, a v * (w v - (φ₁ v + b₁ + φ₂ v + b₂) / 2) = 0 := by
    have hσ_zero : ∑ v ∈ σ, a v * (w v - (φ₁ v + b₁ + φ₂ v + b₂) / 2) = 0 := by
      linarith [ show 0 ≤ ∑ v ∈ σ, a v * ( w v - ( φ₁ v + b₁ + φ₂ v + b₂ ) / 2 ) from Finset.sum_nonneg fun v hv => mul_nonneg ( ha.2.1 v hv ) ( by linarith [ hφ₁ v ( hb₁ v |>.1 hv |>.1 ), hφ₂ v ( hb₁ v |>.1 hv |>.1 ) ] ), show 0 ≤ ∑ v ∈ τ, b v * ( w v - ( φ₁ v + b₁ + φ₂ v + b₂ ) / 2 ) from Finset.sum_nonneg fun v hv => mul_nonneg ( hb.2.1 v hv ) ( by linarith [ hφ₁ v ( hb₂ v |>.1 hv |>.1 ), hφ₂ v ( hb₂ v |>.1 hv |>.1 ) ] ) ];
    rw [ Finset.sum_eq_zero_iff_of_nonneg ] at hσ_zero;
    · exact hσ_zero;
    · exact fun v hv => mul_nonneg ( ha.2.1 v hv ) ( by linarith [ hφ₁ v ( hb₁ v |>.1 hv |>.1 ), hφ₂ v ( hb₁ v |>.1 hv |>.1 ) ] );
  rw [ ha.2.2, convexHull_eq ];
  refine' ⟨ _, σ.filter fun v => a v ≠ 0, fun v => a v, fun v => v, _, _, _, _ ⟩ <;> simp +decide [ *, Finset.centerMass ];
  · exact fun v hv₁ hv₂ hv₃ => ha.2.1 v ( hb₁ v |>.2 ⟨ hv₁, hv₂ ⟩ );
  · rw [ ← ha.1, Finset.sum_filter_of_ne ] ; aesop;
  · grind;
  · rw [ Finset.sum_filter_of_ne ] <;> norm_num [ ha.1 ];
    rw [ Finset.sum_filter_of_ne ] ; aesop
```

# (7.2.b) Downward closure (tilting)
%%%
number := false
%%%

*(7.2.b) Downward closure (tilting).* _If $`\sigma` is a contact set (necessarily
affinely independent) and $`\emptyset \ne \tau \subseteq \sigma`, then $`\tau` is a
contact set._ Let $`\ell` be feasible with contact set $`\sigma`. By affine independence
of $`\sigma` there is an affine function $`n` with $`n \equiv 0` on $`\tau` and $`n < 0` on
$`\sigma \smallsetminus \tau` (prescribe values on the affinely independent $`\sigma`,
as in Proposition 4.2). For sufficiently small $`\varepsilon > 0`, the tilted function
$`\ell + \varepsilon n` is still feasible — on $`\sigma` because $`n \le 0` there, and
on $`S \smallsetminus \sigma` because there is positive slack $`w - \ell > 0`, which
dominates $`\varepsilon |n|` for small $`\varepsilon` — and its contact set is exactly
$`\tau`. (The empty set is also a contact set: take $`\ell` constant, far below
$`\min_S w`; this face is discarded when the complex is formed.)


The tilting function is built from a linear functional with prescribed values
on a linearly independent family:

```lean
/-
A linear functional can take prescribed values on a linearly independent family
(extend to a basis and use `Basis.constr`).
-/
lemma exists_linearMap_eq_on {ι : Type*} [Fintype ι] (v : ι → (Fin k → ℝ))
    (h : LinearIndependent ℝ v) (c : ι → ℝ) :
    ∃ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ i, ψ (v i) = c i := by
  have := h;
  have h_dual : ∃ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ψ ∘ₗ (Finsupp.linearCombination ℝ v) = Finsupp.linearCombination ℝ (fun i => c i) := by
    have h_dual : ∀ (f : (ι →₀ ℝ) →ₗ[ℝ] (Fin k → ℝ)), Function.Injective f → ∀ (g : (ι →₀ ℝ) →ₗ[ℝ] ℝ), ∃ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ψ ∘ₗ f = g := by
      intro f hf g;
      have := ( LinearMap.dualMap_surjective_of_injective hf );
      exact this g;
    exact h_dual _ this _;
  obtain ⟨ ψ, hψ ⟩ := h_dual; use ψ; intro i; replace hψ := congr_arg ( fun f => f ( Finsupp.single i 1 ) ) hψ; aesop;

/-
An affine functional vanishing on `τ` and strictly negative on `σ \ τ`, for an
affinely independent `σ ⊇ τ`.  Built from the barycentric coordinates of the affinely
independent family `σ` (sum of the coordinates indexed by `σ \ τ`, negated).
-/
lemma exists_affine_zero_neg (σ τ : Finset (Fin k → ℝ))
    (hindep : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    (hτσ : τ ⊆ σ) :
    ∃ n : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      (∀ v ∈ τ, n v = 0) ∧ (∀ v ∈ σ, v ∉ τ → n v < 0) := by
  by_cases hσ : σ = ∅;
  · aesop;
  · by_cases hτ : τ.Nonempty;
    · obtain ⟨p₀, hp₀⟩ : ∃ p₀ ∈ τ, True := by
        exact ⟨ hτ.choose, hτ.choose_spec, trivial ⟩;
      have h_linear_indep : LinearIndependent ℝ (fun i : {x : σ // x ≠ ⟨p₀, hτσ hp₀.left⟩} => (i : Fin k → ℝ) - p₀) := by
        have := hindep;
        rw [ affineIndependent_iff_linearIndependent_vsub ] at this;
        convert this;
      obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ i : {x : σ // x ≠ ⟨p₀, hτσ hp₀.left⟩}, ψ ((i : Fin k → ℝ) - p₀) = if (i : Fin k → ℝ) ∈ τ then 0 else -1 := by
        convert exists_linearMap_eq_on _ h_linear_indep _;
      refine' ⟨ ψ.toAffineMap + AffineMap.const ℝ ( Fin k → ℝ ) ( -ψ p₀ ), _, _ ⟩ <;> simp_all +decide [ AffineMap ]; all_goals grind;
    · exact ⟨ AffineMap.const ℝ _ ( -1 ), by aesop ⟩
```

```lean
/-
**Downward closure (tilting).** If `σ` is a contact set that is *affinely independent*
and `τ ⊆ σ` is nonempty, then `τ` is also a contact set.  Tilt the supporting function of
`σ` by `ε · n`, where `n` is an affine function vanishing on `τ` and strictly negative on
`σ \ τ` (it exists by affine independence of `σ`), keeping `≤ w` on `S` for small `ε`.
-/
set_option maxHeartbeats 4000000 in
theorem IsContactSet_subset
    (w : (Fin k → ℝ) → ℝ) (S σ τ : Finset (Fin k → ℝ))
    (hσ : IsContactSet w S σ)
    (hindep : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    (hτσ : τ ⊆ σ) :
    IsContactSet w S τ := by
  obtain ⟨φ, b, hφb⟩ := hσ
  obtain ⟨n, hn⟩ := exists_affine_zero_neg σ τ hindep hτσ;
  -- Choose ε > 0 small enough that for every v ∈ S \ σ, ε * |n v| < w v - ℓ v.
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, ∀ v ∈ S \ σ, ε * |n v| < w v - (φ v + b) := by
    by_cases hSσ : S \ σ = ∅;
    · exact ⟨ 1, zero_lt_one, by simp +decide [ hSσ ] ⟩;
    · have hε_pos : ∃ ε > 0, ∀ v ∈ S \ σ, ε < (w v - (φ v + b)) / (|n v| + 1) := by
        have hε_pos : ∃ ε > 0, ∀ v ∈ S \ σ, ε ≤ (w v - (φ v + b)) / (|n v| + 1) := by
          have h_pos : ∀ v ∈ S \ σ, 0 < (w v - (φ v + b)) / (|n v| + 1) := by
            exact fun v hv => div_pos ( sub_pos.mpr ( lt_of_le_of_ne ( hφb.1 v ( Finset.mem_sdiff.mp hv |>.1 ) ) ( Ne.symm ( by specialize hφb; specialize hφb; aesop ) ) ) ) ( by positivity )
          exact ⟨ Finset.min' ( Finset.image ( fun v => ( w v - ( φ v + b ) ) / ( |n v| + 1 ) ) ( S \ σ ) ) ⟨ _, Finset.mem_image_of_mem _ ( Classical.choose_spec ( Finset.nonempty_of_ne_empty hSσ ) ) ⟩, by have := Finset.min'_mem ( Finset.image ( fun v => ( w v - ( φ v + b ) ) / ( |n v| + 1 ) ) ( S \ σ ) ) ⟨ _, Finset.mem_image_of_mem _ ( Classical.choose_spec ( Finset.nonempty_of_ne_empty hSσ ) ) ⟩ ; aesop, fun v hv => Finset.min'_le _ _ ( Finset.mem_image_of_mem _ hv ) ⟩;
        obtain ⟨ ε, hε_pos, hε ⟩ := hε_pos; exact ⟨ ε / 2, half_pos hε_pos, fun v hv => by linarith [ hε v hv ] ⟩ ;
      obtain ⟨ ε, hε_pos, hε ⟩ := hε_pos; exact ⟨ ε, hε_pos, fun v hv => by have := hε v hv; rw [ lt_div_iff₀ ( by positivity ) ] at this; nlinarith [ abs_nonneg ( n v ) ] ⟩ ;
  refine' ⟨ φ + ε • n.linear, b + ε • n 0, _, _ ⟩ <;> simp_all +decide [ mul_comm ε ];
  · intro v hv; specialize hε v hv; by_cases h : φ v + b = w v <;> simp_all +decide [ mul_comm ] ;
    · by_cases hvτ : v ∈ τ <;> simp_all +decide [ ← add_assoc ];
      · have := n.map_vadd 0 v; simp_all +decide [ add_comm, add_left_comm, add_assoc ] ;
        nlinarith;
      · have := n.decomp;
        replace this := congr_fun this v; simp_all +decide [ add_assoc ] ;
        nlinarith [ hn.2 v hv h hvτ ];
    · cases abs_cases ( n v ) <;> nlinarith [ show n v = n.linear v + n 0 from by simpa using n.map_vadd 0 v ];
  · intro v; specialize hn; specialize hε v; by_cases hv : v ∈ S <;> simp_all +decide [ ← add_assoc ] ;
    · by_cases hvσ : v ∈ σ <;> simp_all +decide [ ← add_assoc ];
      · constructor <;> intro hvτ <;> simp_all +decide [ add_assoc, add_left_comm, add_comm ];
        · have := n.map_vadd 0 v; simp_all +decide [ add_assoc, add_left_comm, add_comm ] ;
          grind;
        · contrapose! hn;
          exact fun h => ⟨ v, hv, hvσ, hn, by have := n.map_vadd 0 v; norm_num at this; nlinarith ⟩;
      · constructor <;> intro <;> contrapose! hε;
        · grind;
        · rw [ show n v = n.linear v + n 0 by simpa using n.map_vadd 0 v ] ; cases abs_cases ( n.linear v + n 0 ) <;> nlinarith [ hφb.1 v hv ] ;
    · exact fun h => hv <| hτσ h |> fun h' => hφb.2 v |>.1 h' |>.1
```

```lean
/-
The empty set is a contact set (take any `ℓ` strictly below `w` on `S`, e.g. shift the
zero functional far down).
-/
theorem IsContactSet_empty (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ)) :
    IsContactSet w S (∅ : Finset (Fin k → ℝ)) := by
  by_cases hS : S.Nonempty;
  · refine' ⟨ 0, ( Finset.min' ( S.image w ) _ ) - 1, _, _ ⟩ <;> norm_num;
    exacts [ hS, fun v hv => le_add_of_le_of_nonneg ( Finset.min'_le _ _ ( Finset.mem_image_of_mem _ hv ) ) zero_le_one, fun v hv => by linarith [ Finset.min'_le _ _ ( Finset.mem_image_of_mem w hv ) ] ];
  · exact ⟨ 0, 0, by aesop ⟩
```

# (7.2.a) Genericity
%%%
number := false
%%%

*(7.2.a) Genericity.* _There is a height $`w` for which every contact set is affinely
independent._ For every affinely _dependent_ subset $`E \subseteq S`, fix a nontrivial
affine relation $`\sum_{v \in E} c_v\,v = 0`, $`\sum_v c_v = 0`, some $`c_v \ne 0`. The
heights $`w` with $`\sum_{v\in E} c_v\,w(v) = 0` form a proper linear subspace of the
vector space of functions $`S \to \mathbb R`. There are finitely many subsets $`E`, and
a finite union of proper subspaces of a real vector space cannot be the whole space;
choose $`w` avoiding all of them. If now $`\sigma_\ell` were affinely dependent for some
feasible $`\ell`, then with the chosen relation on $`E := \sigma_\ell`:
$`\sum_v c_v\,w(v) = \sum_v c_v\,\ell(v) = 0` (an affine function applied to an affine
relation with total weight zero), contradicting the choice of $`w`. Fix such a generic
$`w` from now on.

```lean
/-
Over the infinite field `ℝ`, a height function avoiding finitely many kernels of nonzero
linear functionals exists (a finite union of proper subspaces does not cover the space).
-/
lemma exists_avoiding_kernels {ι : Type*} (t : Finset ι)
    (L : ι → ((Fin k → ℝ) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i ∈ t, L i ≠ 0) :
    ∃ w : (Fin k → ℝ) → ℝ, ∀ i ∈ t, L i w ≠ 0 := by
  have h_finite_union : ¬(⋃ i ∈ t, {w : (Fin k → ℝ) → ℝ | (L i) w = 0}) = Set.univ := by
    have h_union_ne_univ : ∀ (s : Finset (Submodule ℝ ((Fin k → ℝ) → ℝ))), (∀ p ∈ s, p ≠ ⊤) → (⋃ p ∈ s, (p : Set ((Fin k → ℝ) → ℝ))) ≠ Set.univ := by
      exact fun s a => Subspace.biUnion_ne_univ_of_top_notMem fun a_1 => a ⊤ a_1 rfl
    convert h_union_ne_univ ( Finset.image ( fun i => LinearMap.ker ( L i ) ) t ) _ using 1 <;> simp_all +decide [ Set.ext_iff ];
    try exact Classical.decEq _;
  exact Set.nonempty_compl.2 h_finite_union |> fun ⟨ w, hw ⟩ => ⟨ w, fun i hi => fun h => hw <| Set.mem_iUnion₂.2 ⟨ i, hi, h ⟩ ⟩

/-
**Genericity.** There is a height function `w` for which every contact set is affinely
independent.  Choose `w` avoiding, for each affinely dependent subset `T ⊆ S`, the proper
linear subspace of heights that are affine on `T`; a finite union of proper subspaces of
the (finite-dimensional, real) height space does not cover it.
-/
theorem exists_generic_height (S : Finset (Fin k → ℝ)) :
    ∃ w : (Fin k → ℝ) → ℝ, ∀ σ : Finset (Fin k → ℝ),
      IsContactSet w S σ → AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)) := by
  by_contra h;
  -- For each subset `σ ⊆ S`, if `σ` is NOT affinely independent, `exists_nontrivial_relation_sum_zero_of_not_affine_ind` gives `f σ : (Fin k → ℝ) → ℝ` with `∑_{v∈σ} f σ v • v = 0`, `∑_{v∈σ} f σ v = 0`, and some `x₀ ∈ σ` with `f σ x₀ ≠ 0` (use `Classical.choose`; for affinely independent `σ` set `f σ = 0`).
  have h_relation : ∀ σ : Finset (Fin k → ℝ), ¬AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)) → ∃ f : (Fin k → ℝ) → ℝ, (∑ v ∈ σ, f v • v = 0) ∧ (∑ v ∈ σ, f v = 0) ∧ (∃ x ∈ σ, f x ≠ 0) := by
    intro σ hσ;
    convert exists_nontrivial_relation_sum_zero_of_not_affine_ind hσ using 1;
  choose! f hf using h_relation;
  -- Define `L σ : ((Fin k → ℝ) → ℝ) →ₗ[ℝ] ℝ := ∑_{v∈σ} f σ v • LinearMap.proj v`, so `L σ w = ∑_{v∈σ} f σ v * w v`.
  set L : Finset (Fin k → ℝ) → ((Fin k → ℝ) → ℝ) →ₗ[ℝ] ℝ := fun σ => ∑ v ∈ σ, f σ v • LinearMap.proj v
  have hL : ∀ σ : Finset (Fin k → ℝ), ¬AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)) → L σ ≠ 0 := by
    intro σ hσ; specialize hf σ hσ; simp_all +decide [ funext_iff, LinearMap.ext_iff ] ;
    obtain ⟨ x, hx₁, hx₂ ⟩ := hf.2.2; use Pi.single x 1; simp_all +decide [ L, LinearMap.proj ] ;
    simp_all +decide [ Pi.single_apply ];
  -- Apply `exists_avoiding_kernels t L` to get `w` with `L σ w ≠ 0` for all `σ ∈ t`, i.e. `∑_{v∈σ} f σ v * w v ≠ 0`.
  obtain ⟨w, hw⟩ : ∃ w : (Fin k → ℝ) → ℝ, ∀ σ : Finset (Fin k → ℝ), σ ⊆ S → ¬AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)) → L σ w ≠ 0 := by
    have h_finite : Set.Finite {σ : Finset (Fin k → ℝ) | σ ⊆ S ∧ ¬AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))} := by
      exact Set.finite_iff_bddAbove.mpr ⟨ S, fun σ hσ => hσ.1 ⟩;
    have := exists_avoiding_kernels h_finite.toFinset ( fun σ => L σ ) ( fun σ hσ => hL σ <| by aesop ) ; aesop;
  refine' h ⟨ w, fun σ hσ => _ ⟩;
  refine' Classical.not_not.1 fun h => hw σ ( IsContactSet.subset_S hσ ) h _;
  obtain ⟨ φ, b, hφ, hb ⟩ := hσ;
  simp +zetaDelta at *;
  rw [ Finset.sum_congr rfl fun x hx => by rw [ ← hb x |>.1 hx |>.2 ] ];
  simp +decide [ mul_add, Finset.sum_add_distrib, ← Finset.mul_sum _ _ _, ← Finset.sum_mul, hf σ ‹_› ];
  convert congr_arg ( fun x : Fin k → ℝ => φ x ) ( hf σ ‹_› |>.1 ) using 1;
  · simp +decide [ map_sum, LinearMap.map_smul ];
  · norm_num
```

# (7.2.d) Covering
%%%
number := false
%%%

*(7.2.d) Covering.* _Every $`x \in \operatorname{conv}(S)` lies in
$`\operatorname{conv}(\sigma_\ell)` for some feasible $`\ell`._ This has two parts.


_Optimal implies covering_ (the Lean development proves this direction first).
Let $`\ell` be feasible and maximize the value at $`x`;
suppose toward a contradiction $`x \notin \operatorname{conv}(\sigma_\ell)`. Separate:
there is a linear $`\psi` and $`u \in \mathbb R` with $`\psi < u` on
$`\operatorname{conv}(\sigma_\ell)` and $`\psi(x) > u`. For small $`s > 0`, the tilted
function $`\ell + s(\psi - u)` is still feasible — on $`\sigma_\ell` because
$`\psi - u < 0` there, and off $`\sigma_\ell` because of positive slack — and its
value at $`x` is $`\ell(x) + s(\psi(x) - u) > \ell(x)`, contradicting optimality.

```lean
/-
**Optimality ⇒ covered.** If the affine function `ℓ = φ + b` is feasible (`≤ w` on `S`)
and maximizes `ℓ x` among all feasible affine functions, then `x` lies in the convex hull
of its contact set.  (If not, separate `x` from `convexHull (contact set)` by a functional
`ψ`; tilting `ℓ` in the `ψ` direction stays feasible for small steps and strictly increases
`ℓ x`, contradicting optimality.)
-/
lemma cover_of_optimal
    (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    {x : Fin k → ℝ} (hx : x ∈ convexHull ℝ (S : Set (Fin k → ℝ)))
    (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (hle : ∀ v ∈ S, φ v + b ≤ w v)
    (hopt : ∀ (φ' : (Fin k → ℝ) →ₗ[ℝ] ℝ) (b' : ℝ),
        (∀ v ∈ S, φ' v + b' ≤ w v) → φ' x + b' ≤ φ x + b) :
    x ∈ convexHull ℝ ((S.filter (fun v => φ v + b = w v) : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  contrapose! hopt;
  -- Let `σ := S.filter (fun v => φ v + b = w v)` (the contact set).
  set σ : Finset (Fin k → ℝ) := S.filter (fun v => φ v + b = w v);
  -- Since `convexHull ℝ σ` is convex and closed, and `x ∉ convexHull ℝ σ`, by the geometric Hahn-Banach theorem, there exists a continuous linear functional `ψ` and a real number `u` such that `ψ z < u` for all `z ∈ convexHull ℝ σ` and `u < ψ x`.
  obtain ⟨ψ, u, hψ⟩ : ∃ ψ : (Fin k → ℝ) →L[ℝ] ℝ, ∃ u : ℝ, (∀ z ∈ convexHull ℝ (σ : Set (Fin k → ℝ)), ψ z < u) ∧ u < ψ x := by
    have := @geometric_hahn_banach_closed_point ( Fin k → ℝ );
    convert this ( convex_convexHull ℝ _ ) ( (Finset.finite_toSet σ).isClosed_convexHull (𝕜 := ℝ) ) hopt;
  -- Choose `s > 0` small enough such that `s * (ψ x - u) > 0` and `s * (ψ v - u) < w v - (φ v + b)` for all `v ∈ S \ σ`.
  obtain ⟨s, hs_pos, hs_small⟩ : ∃ s > 0, ∀ v ∈ S \ σ, s * (ψ v - u) < w v - (φ v + b) := by
    have h_pos : ∀ v ∈ S \ σ, w v - (φ v + b) > 0 := by
      grind;
    have h_pos : ∃ s > 0, ∀ v ∈ S \ σ, s * |ψ v - u| < w v - (φ v + b) := by
      have h_pos : ∃ s > 0, ∀ v ∈ S \ σ, s < (w v - (φ v + b)) / (|ψ v - u| + 1) := by
        by_cases h_empty : S \ σ = ∅;
        · exact ⟨ 1, zero_lt_one, by simp +decide [ h_empty ] ⟩;
        · have h_min : ∃ m ∈ Finset.image (fun v => (w v - (φ v + b)) / (|ψ v - u| + 1)) (S \ σ), ∀ n ∈ Finset.image (fun v => (w v - (φ v + b)) / (|ψ v - u| + 1)) (S \ σ), m ≤ n := by
            exact ⟨ Finset.min' _ ⟨ _, Finset.mem_image_of_mem _ ( Classical.choose_spec ( Finset.nonempty_of_ne_empty h_empty ) ) ⟩, Finset.min'_mem _ _, fun n hn => Finset.min'_le _ _ hn ⟩;
          obtain ⟨ m, hm₁, hm₂ ⟩ := h_min;
          exact ⟨ m / 2, half_pos ( by obtain ⟨ v, hv₁, rfl ⟩ := Finset.mem_image.mp hm₁; exact div_pos ( h_pos v hv₁ ) ( by positivity ) ), fun v hv => by linarith [ hm₂ _ ( Finset.mem_image_of_mem _ hv ), show 0 < ( w v - ( φ v + b ) ) / ( |ψ v - u| + 1 ) from div_pos ( h_pos v hv ) ( by positivity ) ] ⟩;
      obtain ⟨ s, hs₀, hs ⟩ := h_pos; exact ⟨ s, hs₀, fun v hv => by have := hs v hv; rw [ lt_div_iff₀ ( by positivity ) ] at this; nlinarith [ abs_nonneg ( ψ v - u ) ] ⟩ ;
    exact ⟨ h_pos.choose, h_pos.choose_spec.1, fun v hv => lt_of_le_of_lt ( mul_le_mul_of_nonneg_left ( le_abs_self _ ) h_pos.choose_spec.1.le ) ( h_pos.choose_spec.2 v hv ) ⟩;
  refine' ⟨ φ + s • ψ.toLinearMap, b - s * u, _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ];
  · intro v hv; by_cases hvσ : v ∈ σ <;> simp_all +decide [ mul_sub ] ;
    · nlinarith [ hle v hv, Finset.mem_filter.mp hvσ, hψ.1 v ( subset_convexHull ℝ _ <| by aesop ) ];
    · linarith [ hs_small v hv hvσ ];
  · nlinarith
```

_Attainment._ Among feasible affine functions, one maximizes the value at $`x`. Lift
$`S` to $`\mathbb R^{k+1}` by $`v \mapsto (v, w(v))` and let $`T^\uparrow` be the lifted
set. The set of points of $`\operatorname{conv}(T^\uparrow)` lying over $`x` (first $`k`
coordinates equal to $`x`) is nonempty (lift a convex representation of $`x`) and
compact, so it contains a point $`p_0` of minimal last coordinate. Consider the convex
cone
$$`\mathcal C \;:=\; \Bigl\{ \textstyle\sum_{z \in T^\uparrow} \lambda_z\,(z - p_0) \;:\; \lambda_z \ge 0 \Bigr\} \subseteq \mathbb R^{k+1}.`

$`\mathcal C` is _closed_: by a conic Carathéodory argument, every element of the cone
of a finite family is a nonnegative combination supported on a _linearly independent_
subfamily (if the active generators are dependent, slide along a linear relation among
them until one more coefficient hits zero, and repeat), so $`\mathcal C` is a finite
union, over linearly independent subfamilies, of their cones, each of which is closed
(the coefficient-to-point map is an injective linear map between finite-dimensional
spaces, hence a closed embedding, and the nonnegative orthant is closed).


In Lean, closedness of the cone is Weyl's theorem, via conic Carathéodory:

```lean
/-- The conic hull of a *linearly independent* finite family of vectors is closed.
The coefficient map `c ↦ ∑ i, c i • b i` is an injective linear map between
finite-dimensional spaces, hence a closed embedding (antilipschitz); the nonnegative
orthant is closed, so its image (the cone) is closed. -/
lemma isClosed_cone_linearIndep {n : ℕ} {ι : Type*} [Fintype ι] (b : ι → (Fin n → ℝ))
    (hb : LinearIndependent ℝ b) :
    IsClosed {x : Fin n → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i} := by
  classical
  set L : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c => ∑ i, c i • b i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [smul_smul, Finset.smul_sum] } with hLdef
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have := Fintype.linearIndependent_iff.mp hb c hc
    funext i; exact this i
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hLinj)
  have huc : UniformContinuous L := (LinearMap.toContinuousLinearMap L).uniformContinuous
  have hemb : Topology.IsClosedEmbedding L := hK.isClosedEmbedding huc
  have horthant : IsClosed {c : ι → ℝ | ∀ i, 0 ≤ c i} := by
    have : {c : ι → ℝ | ∀ i, 0 ≤ c i} = ⋂ i, {c : ι → ℝ | 0 ≤ c i} := by ext c; simp
    rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have himg := hemb.isClosedMap _ horthant
  convert himg using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
```

```lean
/-- **Carathéodory for conic combinations.** Any element of the conic hull of a finite
family `b` is a nonnegative combination supported on a subset `s` for which the subfamily
`(b · : s → _)` is linearly independent. (If the support is dependent, take a nontrivial
linear relation among the active generators and slide along it until one more coefficient
hits `0`, strictly shrinking the support; iterate.) -/
lemma conicCaratheodory {n : ℕ} {ι : Type*} [Fintype ι] (b : ι → (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i) :
    ∃ s : Finset ι, LinearIndependent ℝ (fun i : s => b i) ∧
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ s → c i = 0) ∧ x = ∑ i, c i • b i := by
  classical
  obtain ⟨c, hc⟩ := hx
  induction' hN : (Finset.univ.filter fun i => c i ≠ 0).card using Nat.strong_induction_on with N ih generalizing c
  by_cases h_lin_ind : LinearIndependent ℝ (fun i : (Finset.univ.filter fun i => c i ≠ 0) => b i)
  · refine ⟨Finset.univ.filter fun i => c i ≠ 0, h_lin_ind, c, hc.1, ?_, hc.2⟩
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
  · set s₀ : Finset ι := Finset.univ.filter (fun i => c i ≠ 0) with hs₀
    rw [Fintype.not_linearIndependent_iff] at h_lin_ind
    obtain ⟨g, hgsum, j₀, hj₀⟩ := h_lin_ind
    set d0 : ι → ℝ := fun i => if hi : i ∈ s₀ then g ⟨i, hi⟩ else 0 with hd0
    have hd0sum : ∑ i, d0 i • b i = 0 := by
      have hsub : ∑ i, d0 i • b i = ∑ i ∈ s₀, d0 i • b i :=
        (Finset.sum_subset (Finset.subset_univ s₀) (fun i _ hi => by simp [hd0, hi])).symm
      rw [hsub, ← Finset.sum_attach s₀ (fun i => d0 i • b i), ← hgsum]
      apply Finset.sum_congr rfl
      intro i _; simp [hd0]
    have hd0supp : ∀ i, d0 i ≠ 0 → c i ≠ 0 := by
      intro i hi
      by_contra hci
      apply hi; simp only [hd0]
      have : i ∉ s₀ := by simp [hs₀, hci]
      simp [this]
    have hd0ne : ∃ i, d0 i ≠ 0 := by
      refine ⟨↑j₀, ?_⟩; simp only [hd0, dif_pos j₀.2]; simpa using hj₀
    obtain ⟨d, hdsum, hdsupp, hdpos⟩ :
        ∃ d : ι → ℝ, (∑ i, d i • b i = 0) ∧ (∀ i, d i ≠ 0 → c i ≠ 0) ∧ (∃ i, d i > 0) := by
      by_cases hp : ∃ i, d0 i > 0
      · exact ⟨d0, hd0sum, hd0supp, hp⟩
      · push_neg at hp
        obtain ⟨i, hi⟩ := hd0ne
        refine ⟨-d0, by simp [hd0sum], fun i h => hd0supp i (by simpa using h), ⟨i, ?_⟩⟩
        have : d0 i < 0 := lt_of_le_of_ne (hp i) hi
        simpa using this
    obtain ⟨i₀, hi₀pos, hi₀min⟩ : ∃ i₀, d i₀ > 0 ∧ ∀ i, d i > 0 → c i₀ / d i₀ ≤ c i / d i := by
      obtain ⟨ip, hip⟩ := hdpos
      obtain ⟨i₀, hi₀mem, hi₀le⟩ := Finset.exists_min_image (Finset.univ.filter fun i => d i > 0)
        (fun i => c i / d i) ⟨ip, by simp [hip]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀mem
      exact ⟨i₀, hi₀mem, fun i hi => hi₀le i (by simp [hi])⟩
    set lam : ℝ := c i₀ / d i₀ with hlam
    have hlam0 : 0 ≤ lam := div_nonneg (hc.1 i₀) hi₀pos.le
    set c' : ι → ℝ := fun i => c i - lam * d i with hc'
    have hc'nonneg : ∀ i, 0 ≤ c' i := by
      intro i
      by_cases hi : d i > 0
      · have hmin := hi₀min i hi
        have h2 : lam * d i ≤ c i := by rw [le_div_iff₀ hi] at hmin; linarith
        simp only [hc']; linarith
      · push_neg at hi
        have : lam * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0 hi
        simp only [hc']; linarith [hc.1 i]
    have hc'i0 : c' i₀ = 0 := by
      simp only [hc']; rw [hlam, div_mul_cancel₀ _ hi₀pos.ne']; ring
    have hc'sum : ∑ i, c' i • b i = x := by
      have heq : ∑ i, c' i • b i = (∑ i, c i • b i) - lam • (∑ i, d i • b i) := by
        simp only [hc', sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
      rw [heq, hdsum, smul_zero, sub_zero, ← hc.2]
    have hsupp : (Finset.univ.filter fun i => c' i ≠ 0).card < N := by
      rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [hs₀]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hci
        apply hi
        have hdi : d i = 0 := by by_contra h; exact (hdsupp i h) hci
        simp [hc', hci, hdi]
      · intro hcontra
        have hi₀in : i₀ ∈ Finset.univ.filter fun i => c i ≠ 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hdsupp i₀ hi₀pos.ne'
        have hi₀out : i₀ ∉ Finset.univ.filter fun i => c' i ≠ 0 := by
          simp [hc'i0]
        rw [hcontra] at hi₀out
        exact hi₀out hi₀in
    exact ih _ hsupp _ ⟨hc'nonneg, hc'sum.symm⟩ rfl
```

```lean
/-- **Weyl: the conic hull of a finite family of vectors is closed.**
It is the finite union, over the (finitely many) linearly independent subsets `s`, of the
conic hulls of the subfamilies, each closed by `isClosed_cone_linearIndep`. -/
lemma isClosed_conicHull {n : ℕ} {ι : Type*} [Fintype ι] (b : ι → (Fin n → ℝ)) :
    IsClosed {x : Fin n → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i} := by
  classical
  have hset : {x : Fin n → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i}
      = ⋃ s ∈ {s : Finset ι | LinearIndependent ℝ (fun i : s => b i)},
          {x : Fin n → ℝ | ∃ c : ↥s → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨s, hs, c, hc, hzero, hsum⟩ := conicCaratheodory b hx
      refine ⟨s, hs, fun i => c i, fun i => hc i, ?_⟩
      rw [hsum, ← Finset.sum_subset (Finset.subset_univ s)]
      · exact (Finset.sum_attach s (fun i => c i • b i)).symm
      · intro i _ hi; rw [hzero i hi, zero_smul]
    · rintro ⟨s, hs, c, hc, rfl⟩
      refine ⟨fun i => if h : i ∈ s then c ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only; split_ifs with h
        · exact hc _
        · exact le_refl 0
      · rw [← Finset.sum_subset (Finset.subset_univ s)
              (f := fun i => (if h : i ∈ s then c ⟨i, h⟩ else 0) • b i)
              (fun i _ hi => by simp [hi])]
        rw [← Finset.sum_attach s (fun i => (if h : i ∈ s then c ⟨i, h⟩ else 0) • b i)]
        apply Finset.sum_congr rfl; intro i _; simp
  rw [hset]
  have hfin : {s : Finset ι | LinearIndependent ℝ (fun i : s => b i)}.Finite := Set.toFinite _
  exact hfin.isClosed_biUnion (fun s hs => isClosed_cone_linearIndep (fun i : ↥s => b i) hs)
```

The downward vertical vector $`-e_{k+1}` does _not_ lie in $`\mathcal C`: if
$`-e_{k+1} = \sum_z \lambda_z (z - p_0)` with $`\lambda \ge 0` and total mass
$`m := \sum_z \lambda_z`, then either $`m = 0`, forcing all $`\lambda_z = 0` and
$`-e_{k+1} = 0`, absurd; or $`m > 0`, and then
$`z_0 := \tfrac1m \sum_z \lambda_z z \in \operatorname{conv}(T^\uparrow)` satisfies
$`z_0 = p_0 - \tfrac1m e_{k+1}`: a point of $`\operatorname{conv}(T^\uparrow)` over $`x`
with strictly smaller last coordinate than $`p_0`, contradicting minimality.

By the separation theorem for a closed convex set and a point, there is a linear
functional $`\Phi` on $`\mathbb R^{k+1}` and $`u \in \mathbb R` with $`\Phi < u` on
$`\mathcal C` and $`\Phi(-e_{k+1}) > u`. Since $`0 \in \mathcal C`, $`u > 0`; and since
$`\mathcal C` is a cone bounded above by $`u` under $`\Phi`, in fact $`\Phi \le 0` on
$`\mathcal C` (a point of the cone with positive $`\Phi`-value could be scaled up until
its value exceeds $`u`). In particular $`c := \Phi(e_{k+1}) < -u < 0`, and
$`\Phi(z - p_0) \le 0` for every lifted vertex $`z`, hence — by linearity and
convexity — $`\Phi \le \Phi(p_0)` on all of $`\operatorname{conv}(T^\uparrow)`.

Write $`\Phi(z) = G(z_1, \dots, z_k) + c\,z_{k+1}` with $`G` linear on $`\mathbb R^k`.
Rescaling by $`-1/c > 0` and rearranging, the affine function
$`\ell^\ast := -\tfrac1c\,\bigl(G - \Phi(p_0)\bigr)` on $`\mathbb R^k` satisfies
$`\ell^\ast(v) \le w(v)` for every $`v \in S` (apply $`\Phi \le \Phi(p_0)` at the lifted
vertex $`(v, w(v))`) and $`\ell^\ast(x) =` (last coordinate of $`p_0`) (apply it at
$`p_0`, whose first $`k` coordinates are $`x`). Moreover _every_ feasible $`\ell`
satisfies $`\ell(x) \le` (last coordinate of $`p_0`): for any convex representation
$`x = \sum_v \mu_v v` with the $`v` in $`S`, feasibility gives
$`\ell(x) = \sum_v \mu_v \ell(v) \le \sum_v \mu_v w(v)`; the sums
$`\sum_v \mu_v w(v)`, over all such representations, are exactly the last coordinates
of the points of $`\operatorname{conv}(T^\uparrow)` over $`x`, and the minimum of those
is the last coordinate of $`p_0`. So $`\ell^\ast` is optimal.

```lean
/-- **Supporting hyperplane at a lower-boundary point.** If `p₀` lies in the convex hull of
a finite set `T ⊆ ℝ^{k+1}` and minimizes the last coordinate among all points of that hull
with the same first-`k` coordinates, then there is a linear functional `F` supported at `p₀`
(`F z ≤ F p₀` on the hull) with strictly negative last component. -/
lemma exists_lower_support (T : Finset (Fin (k+1) → ℝ)) (p₀ : Fin (k+1) → ℝ)
    (hp₀ : p₀ ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)))
    (hmin : ∀ p ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)),
        Fin.init p = Fin.init p₀ → p₀ (Fin.last k) ≤ p (Fin.last k)) :
    ∃ F : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ z ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)), F z ≤ F p₀) ∧
      F (Pi.single (Fin.last k) 1) < 0 := by
  classical
  set b : ↥T → (Fin (k+1) → ℝ) := fun i => (i : Fin (k+1) → ℝ) - p₀ with hb
  set K : Set (Fin (k+1) → ℝ) :=
    {x | ∃ c : ↥T → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i} with hK
  have hKclosed : IsClosed K := isClosed_conicHull b
  have hKconv : Convex ℝ K := by
    rintro x ⟨cx, hcx, rfl⟩ y ⟨cy, hcy, rfl⟩ a c ha hc hac
    refine ⟨fun i => a * cx i + c * cy i, fun i => add_nonneg (mul_nonneg ha (hcx i)) (mul_nonneg hc (hcy i)), ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_smul, smul_smul, add_smul]
  have h0K : (0 : Fin (k+1) → ℝ) ∈ K := ⟨0, fun i => le_refl 0, by simp⟩
  have hgenK : ∀ i : ↥T, b i ∈ K := by
    intro i
    refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  have hscale : ∀ (l : ℝ), 0 ≤ l → ∀ z ∈ K, l • z ∈ K := by
    rintro l hl z ⟨cz, hcz, rfl⟩
    refine ⟨fun i => l * cz i, fun i => mul_nonneg hl (hcz i), ?_⟩
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
  set e : Fin (k+1) → ℝ := Pi.single (Fin.last k) 1 with he
  have heinit : ∀ i : Fin k, e i.castSucc = 0 := by
    intro i; simp [he, Fin.castSucc_ne_last i]
  have helast : e (Fin.last k) = 1 := by simp [he]
  have hne0 : e ≠ 0 := by intro h; have := helast; rw [h] at this; simp at this
  have hneg : -e ∉ K := by
    rintro ⟨c, hc, hsum⟩
    set M : ℝ := ∑ i, c i with hM
    have hMnn : 0 ≤ M := Finset.sum_nonneg fun i _ => hc i
    have hsum' : -e = ∑ i, c i • (i:Fin (k+1)→ℝ) - M • p₀ := by
      rw [hsum]; simp only [hb, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hM]
    have hkey : ∑ i, c i • (i : Fin (k+1) → ℝ) = M • p₀ - e := by
      linear_combination (norm := abel) -hsum'
    rcases eq_or_lt_of_le hMnn with hM0 | hMpos
    · have hczero : ∀ i, c i = 0 := by
        intro i
        by_contra h
        have : 0 < M := by
          rw [hM]; exact Finset.sum_pos' (fun j _ => hc j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hc i) (Ne.symm h)⟩
        linarith [hM0]
      exact hne0 (neg_eq_zero.mp (by rw [hsum]; simp [hczero]))
    · set z : Fin (k+1) → ℝ := (M⁻¹) • (∑ i, c i • (i:Fin (k+1)→ℝ)) with hz
      have hzconv : z ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)) := by
        have h := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ)
            (w := fun i : ↥T => c i) (fun i _ => hc i) (by rw [← hM]; exact hMpos)
            (z := fun i : ↥T => (i : Fin (k+1) → ℝ)) (fun i _ => i.2)
        rw [Finset.centerMass] at h
        rw [← hM] at h
        exact h
      have hzeq : z = p₀ - M⁻¹ • e := by
        rw [hz, hkey, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hMpos), one_smul]
      have hinit : Fin.init z = Fin.init p₀ := by
        funext i
        rw [hzeq]; simp only [Fin.init, Pi.sub_apply, Pi.smul_apply, heinit i, smul_zero, sub_zero]
      have hlast : z (Fin.last k) < p₀ (Fin.last k) := by
        rw [hzeq]; simp only [Pi.sub_apply, Pi.smul_apply, helast, smul_eq_mul, mul_one]
        have : 0 < M⁻¹ := by positivity
        linarith
      have := hmin z hzconv hinit
      linarith
  obtain ⟨f, u, hfK, hfe⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hneg
  have hu0 : 0 < u := by have := hfK 0 h0K; simpa using this
  have hfle : ∀ z ∈ K, f z ≤ 0 := by
    intro z hz
    by_contra h
    push_neg at h
    have hlz : ((u+1)/ f z) • z ∈ K := hscale _ (by positivity) z hz
    have := hfK _ hlz
    rw [map_smul] at this
    simp only [smul_eq_mul] at this
    rw [div_mul_cancel₀ _ (ne_of_gt h)] at this
    linarith
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · intro z hz
    have hzK : z - p₀ ∈ K := by
      have h1 : z - p₀ ∈ convexHull ℝ (Set.range b) := by
        set g : (Fin (k+1) → ℝ) →ᵃ[ℝ] (Fin (k+1) → ℝ) :=
          { toFun := fun y => y - p₀
            linear := LinearMap.id
            map_vadd' := by intro p v; simp [vadd_eq_add]; abel } with hg
        have hh1 : g z ∈ g '' (convexHull ℝ (T : Set (Fin (k+1) → ℝ))) := ⟨z, hz, rfl⟩
        rw [AffineMap.image_convexHull] at hh1
        have h2 : g '' (T : Set (Fin (k+1) → ℝ)) = Set.range b := by
          ext w
          simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, hg, AffineMap.coe_mk, hb]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
        rw [h2] at hh1; exact hh1
      refine convexHull_min ?_ hKconv h1
      rintro w ⟨i, rfl⟩; exact hgenK i
    have := hfle _ hzK
    simp only [ContinuousLinearMap.coe_coe] at this ⊢
    rw [map_sub] at this; linarith
  · have : f (-e) > 0 := by linarith
    rw [map_neg] at this
    simpa using this
```

```lean
/-
**LP attainment.** Among all feasible affine functions `ℓ ≤ w` on `S`, there is one
maximizing `ℓ x`.
-/
lemma exists_optimal_supporting
    (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    {x : Fin k → ℝ} (hx : x ∈ convexHull ℝ (S : Set (Fin k → ℝ))) :
    ∃ (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ v ∈ S, φ v + b ≤ w v) ∧
      (∀ (φ' : (Fin k → ℝ) →ₗ[ℝ] ℝ) (b' : ℝ),
          (∀ v ∈ S, φ' v + b' ≤ w v) → φ' x + b' ≤ φ x + b) := by
  by_contra! h_contra;
  -- Let $T := S.image (fun v => Fin.snoc v (w v))$ in $Fin (k+1) → ℝ$.
  set T : Finset (Fin (k+1) → ℝ) := S.image (fun v => Fin.snoc v (w v)) with hT_def;
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)), Fin.init p₀ = x ∧ ∀ p ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)), Fin.init p = x → p₀ (Fin.last k) ≤ p (Fin.last k) := by
    have h_compact : IsCompact {p ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)) | Fin.init p = x} := by
      refine' IsCompact.inter_right _ _;
      · exact (Finset.finite_toSet T).isCompact_convexHull (𝕜 := ℝ);
      · exact isClosed_eq ( continuous_pi fun _ => continuous_apply _ ) continuous_const;
    have h_nonempty : {p ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)) | Fin.init p = x}.Nonempty := by
      have h_image : Fin.init '' (convexHull ℝ (T : Set (Fin (k+1) → ℝ))) = convexHull ℝ (S : Set (Fin k → ℝ)) := by
        have h_image : Fin.init '' (convexHull ℝ (T : Set (Fin (k+1) → ℝ))) = convexHull ℝ (Fin.init '' (T : Set (Fin (k+1) → ℝ))) := by
          apply Set.eq_of_subset_of_subset;
          · intro p hp
            obtain ⟨q, hq, rfl⟩ := hp
            exact (by
            rw [ convexHull_eq ] at hq ⊢;
            obtain ⟨ ι, t, w, z, hw, hw', hz, rfl ⟩ := hq; use ι, t, w, fun i => Fin.init ( z i ) ; simp_all +decide [ Finset.centerMass ] ;
            exact ⟨ fun i hi => by obtain ⟨ x, hx, hx' ⟩ := hz i hi; simpa [ ← hx' ] using hx, by ext i; simp +decide [ Finset.sum_apply, Fin.init ] ⟩);
          · refine' convexHull_min _ _;
            · exact Set.image_mono ( subset_convexHull ℝ _ );
            · intro x hx y hy a b ha hb hab;
              obtain ⟨ u, hu, rfl ⟩ := hx; obtain ⟨ v, hv, rfl ⟩ := hy; use a • u + b • v; simp_all +decide [ Fin.init ] ;
              exact ⟨ convex_convexHull ℝ _ hu hv ha hb hab, by ext i; simp +decide [ Fin.init ] ⟩;
        convert h_image using 2;
        ext; simp [T];
      exact h_image.symm.subset hx |> fun ⟨ p, hp₁, hp₂ ⟩ => ⟨ p, hp₁, hp₂ ⟩;
    have := h_compact.exists_isMinOn h_nonempty ( show ContinuousOn ( fun p : Fin ( k + 1 ) → ℝ => p ( Fin.last k ) ) _ from Continuous.continuousOn <| by continuity );
    exact ⟨ this.choose, this.choose_spec.1.1, this.choose_spec.1.2, fun p hp hp' => this.choose_spec.2 ⟨ hp, hp' ⟩ ⟩;
  obtain ⟨F, hF⟩ : ∃ F : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ, (∀ z ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)), F z ≤ F p₀) ∧ F (Pi.single (Fin.last k) 1) < 0 := by
    apply exists_lower_support T p₀ hp₀.left;
    aesop;
  -- Define `φ := (1 / (-c)) • G` and `b := F p₀ / c`.
  obtain ⟨G, c, hG⟩ : ∃ G : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∃ c : ℝ, c < 0 ∧ ∀ z : Fin (k+1) → ℝ, F z = G (Fin.init z) + c * z (Fin.last k) := by
    refine' ⟨ _, _, hF.2, _ ⟩;
    exact F.comp ( show ( Fin k → ℝ ) →ₗ[ℝ] Fin ( k + 1 ) → ℝ from { toFun := fun v => Fin.snoc v 0, map_add' := fun v w => by ext i; cases i using Fin.lastCases <;> simp +decide [ Fin.snoc ], map_smul' := fun c v => by ext i; cases i using Fin.lastCases <;> simp +decide [ Fin.snoc ] } );
    intro z; rw [ ← sub_eq_iff_eq_add' ] ; simp +decide [ mul_comm, Fin.snoc ] ;
    rw [ ← map_sub ];
    rw [ ← smul_eq_mul, ← map_smul ] ; congr ; ext i ; cases i using Fin.lastCases <;> simp +decide [ Fin.snoc ] ;
    exact sub_self _;
  obtain ⟨φ, b, hφ⟩ : ∃ φ : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∃ b : ℝ, (∀ v ∈ S, φ v + b ≤ w v) ∧ φ x + b = p₀ (Fin.last k) := by
    refine' ⟨ ( 1 / ( -c ) ) • G, F p₀ / c, _, _ ⟩ <;> simp_all +decide [ div_eq_inv_mul ];
    · intro v hv; specialize hF; have := hF.1 ( Fin.snoc v ( w v ) ) ; simp_all +decide [ Fin.init_snoc ] ;
      field_simp;
      rw [ div_add', div_le_div_right_of_neg ] <;> nlinarith [ this ( subset_convexHull ℝ _ <| Set.mem_image_of_mem _ hv ) ];
    · grind;
  obtain ⟨φ', b', hφ', hlt⟩ := h_contra φ b hφ.1;
  -- Consider the linear functional $z \mapsto \varphi'(Fin.init z) - z (Fin.last k)$ plus constant $b'$.
  have h_linear : ∀ z ∈ convexHull ℝ (T : Set (Fin (k+1) → ℝ)), φ' (Fin.init z) + b' - z (Fin.last k) ≤ 0 := by
    intro z hz;
    rw [ mem_convexHull_iff ] at hz;
    specialize hz { z : Fin ( k + 1 ) → ℝ | φ' ( Fin.init z ) + b' - z ( Fin.last k ) ≤ 0 } ?_ ?_ <;> norm_num at *;
    · simp +zetaDelta at *;
      exact fun x hx => hφ' x hx;
    · intro x hx y hy a b ha hb hab; simp_all +decide [ Fin.init ] ;
      convert add_le_add ( mul_le_mul_of_nonneg_left hx ha ) ( mul_le_mul_of_nonneg_left hy hb ) using 1 ; ring;
      rw [ show Fin.init ( a • x + b • y ) = a • Fin.init x + b • Fin.init y from by ext i; simp +decide [ Fin.init ] ] ; rw [ map_add, map_smul, map_smul ] ; rw [ ← eq_sub_iff_add_eq' ] at hab ; subst_vars ; ring;
    · linarith;
  grind
```

```lean
theorem exists_contactSet_cover
    (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    (hgen : ∀ σ : Finset (Fin k → ℝ),
      IsContactSet w S σ → AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ)))
    {x : Fin k → ℝ} (hx : x ∈ convexHull ℝ (S : Set (Fin k → ℝ))) :
    ∃ σ : Finset (Fin k → ℝ), IsContactSet w S σ ∧
      x ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
  obtain ⟨φ, b, hle, hopt⟩ := exists_optimal_supporting w S hx
  refine ⟨S.filter (fun v => φ v + b = w v), ⟨φ, b, hle, ?_⟩, cover_of_optimal w S hx φ b hle hopt⟩
  intro v
  simp [Finset.mem_filter]
```

# (7.2.e) Assembly
%%%
number := false
%%%

*(7.2.e) Assembly.* The nonempty contact sets of the generic $`w` form a simplicial
complex — affine independence by (a), downward closure by (b), gluing by (c) — with
finitely many faces (all are subsets of $`S`), and underlying space
$`\operatorname{conv}(S)`: each $`\operatorname{conv}(\sigma_\ell) \subseteq \operatorname{conv}(S)`, and conversely by (d). This is the required subdivision,
completing Case 4 and Theorem 7.1. $`\blacksquare`

```lean
/-- The face set of the regular triangulation for height `w`: all contact sets. -/
def regularFaceSet (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ)) :
    Set (Finset (Fin k → ℝ)) :=
  { σ | IsContactSet w S σ }
```

```lean
/-- **The regular triangulation complex** (for a generic height `w`). -/
noncomputable def regularComplex (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    (hgen : ∀ σ : Finset (Fin k → ℝ),
      IsContactSet w S σ → AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    SimplicialComplex ℝ (Fin k → ℝ) :=
  SimplicialComplex.ofErase
    (regularFaceSet w S)
    (by
      intro s hs
      exact hgen s hs)
    (by
      intro a b hab ha
      rcases b.eq_empty_or_nonempty with hb | hb
      · subst hb; exact IsContactSet_empty w S
      · exact IsContactSet_subset w S a b ha (hgen a ha) hab)
    (by
      intro s hs t ht
      rw [← Finset.coe_inter]
      exact IsContactSet_inter w S s t hs ht)
```

```lean
lemma regularComplex_space (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    (hgen : ∀ σ : Finset (Fin k → ℝ),
      IsContactSet w S σ → AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    (regularComplex w S hgen).space = convexHull ℝ (S : Set (Fin k → ℝ)) := by
  refine' Set.Subset.antisymm _ _;
  · intro x hx;
    simp_all +decide [ regularComplex, SimplicialComplex.space ];
    exact convexHull_mono ( IsContactSet.subset_S hx.choose_spec.1.1 ) hx.choose_spec.2;
  · intro x hx; simp_all +decide [ SimplicialComplex.mem_space_iff ] ;
    obtain ⟨ σ, hσ₁, hσ₂ ⟩ := exists_contactSet_cover w S hgen hx;
    by_cases hσ₃ : σ = ∅ <;> simp_all +decide [ regularComplex ];
    exact ⟨ σ, ⟨ hσ₁, hσ₃ ⟩, hσ₂ ⟩
```

```lean
lemma regularComplex_faces_finite (w : (Fin k → ℝ) → ℝ) (S : Finset (Fin k → ℝ))
    (hgen : ∀ σ : Finset (Fin k → ℝ),
      IsContactSet w S σ → AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    (regularComplex w S hgen).faces.Finite := by
  refine Set.Finite.subset ( Set.toFinite ( Finset.powerset S ) ) ?_;
  intro σ hσ;
  simp_all +decide [ regularComplex ];
  exact IsContactSet.subset_S hσ.1
```

```lean
/-- **Triangulation existence.** Every polytope `convexHull ℝ S` admits a polyhedral
subdivision (the regular triangulation for a generic height). -/
theorem regular_subdivision_exists (S : Finset (Fin k → ℝ)) :
    Nonempty (FamiliesOfMapsB01.Subdivision (convexHull ℝ (S : Set (Fin k → ℝ)))) := by
  obtain ⟨w, hgen⟩ := exists_generic_height S
  exact ⟨{
    complex := regularComplex w S hgen
    faces_finite := regularComplex_faces_finite w S hgen
    space_eq := regularComplex_space w S hgen }⟩

end FamiliesOfMapsB01Regular
end Submission
```
