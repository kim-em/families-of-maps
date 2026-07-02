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

#doc (Manual) "8 (continued). Mesh Control" =>
%%%
tag := "mesh"
file := some "mesh"
number := false
%%%

# Theorem 8.5
%%%
number := false
%%%

*Theorem 8.5* (mesh)*.* _Say a subdivision has mesh $`\le M` if any two vertices of
a common face are within distance $`M`. If $`K` has mesh $`\le M` then $`K'` has mesh
$`\le \tfrac{k}{k+1} M`. Consequently, for every $`\varepsilon > 0` there is $`r` with
$`K^{(r)}` of mesh $`\le \varepsilon`._

_Proof._ First, the centroid of a finite set $`s` of diameter $`\le D` is within
$`(1 - 1/|s|)\,D` of each point $`x \in s`: the average of the vectors $`y - x`,
$`y \in s`, has norm at most $`\tfrac{1}{|s|}(|s|-1)D` (the term $`y = x` vanishes). By
convexity of the distance function, the same bound holds for every point of
$`\operatorname{conv}(s)`, not just of $`s`. Now two vertices of a face of $`K'` are
centroids $`b(\tau_a), b(\tau_b)` with (say) $`\tau_a \subseteq \tau_b`, both faces of
$`K`; then $`b(\tau_a) \in \operatorname{conv}(\tau_b)`, and the bound above (with
$`s = \tau_b`, $`D = M`) gives
$`\|b(\tau_b) - b(\tau_a)\| \le (1 - 1/|\tau_b|)\,M \le \tfrac{k}{k+1}M`, since faces
in $`\mathbb R^k` have at most $`k+1` vertices (affine independence). Every subdivision
has _some_ finite mesh bound (finitely many vertices), and $`(k/(k+1))^r \to 0`, so
iterating drives the mesh below any $`\varepsilon`. $`\blacksquare`


In Lean, the centroid contraction estimates come first:

```lean
open scoped BigOperators
open Geometry

namespace Submission
namespace Fine

variable {k : ℕ}
```

```lean
/-- The sum of distances from `x ∈ s` to the points of `s` is at most `(|s|-1)*D`. -/
lemma sum_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (x : E) (hx : x ∈ s)
    (D : ℝ) (hD : ∀ a ∈ s, ∀ b ∈ s, ‖a - b‖ ≤ D) :
    (∑ y ∈ s, ‖y - x‖) ≤ ((s.card : ℝ) - 1) * D := by
  convert Finset.sum_le_sum fun y hy => hD y ( Finset.mem_of_mem_erase hy ) x hx using 1;
  any_goals exact x;
  all_goals try exact Classical.decEq _;
  · simp +decide [ hx ];
  · simp +decide [ hx ];
    exact Or.inl ( by rw [ Nat.cast_pred ( Finset.card_pos.mpr ⟨ x, hx ⟩ ) ] )
```

```lean
/-- Centroid-to-point distance bound: the centroid of a finite nonempty set `s` is within
`(1 - 1/|s|) * D` of any point `x ∈ s`, where `D` bounds pairwise distances in `s`. -/
lemma centroid_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (hs : s.Nonempty) (x : E) (hx : x ∈ s)
    (D : ℝ) (hDnn : 0 ≤ D) (hD : ∀ a ∈ s, ∀ b ∈ s, ‖a - b‖ ≤ D) :
    ‖(s.card : ℝ)⁻¹ • (∑ y ∈ s, y) - x‖ ≤ (1 - (s.card : ℝ)⁻¹) * D := by
  have h1 : ‖(s.card : ℝ)⁻¹ • ∑ y ∈ s, y - x‖ = ‖(s.card : ℝ)⁻¹ • ∑ y ∈ s, (y - x)‖ := by
    simp +decide [ smul_sub, ← Nat.cast_smul_eq_nsmul ℝ ];
    simp +decide [ ← Nat.cast_smul_eq_nsmul ℝ, hs.ne_empty ];
  refine' h1 ▸ le_trans ( norm_smul_le _ _ ) _;
  refine' le_trans ( mul_le_mul_of_nonneg_left ( norm_sum_le _ _ ) ( by positivity ) ) _;
  exact le_trans ( mul_le_mul_of_nonneg_left ( sum_dist_le s x hx D hD ) ( norm_nonneg _ ) ) ( by rw [ Real.norm_of_nonneg ( by positivity ) ] ; nlinarith [ inv_mul_cancel₀ ( show ( s.card : ℝ ) ≠ 0 by exact Nat.cast_ne_zero.mpr hs.card_pos.ne' ) ] )
```

```lean
/-
The centroid `(1/|s|) • ∑ s` is within `(1 - 1/|s|)·D` of **every** point of the convex
hull of `s`, where `D` bounds pairwise distances in `s`.  (The distance-to-centroid
function is convex, so its max over the hull is attained on `s`.)
-/
lemma centroid_dist_convexHull_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (hs : s.Nonempty)
    (D : ℝ) (hDnn : 0 ≤ D) (hD : ∀ a ∈ s, ∀ b ∈ s, ‖a - b‖ ≤ D)
    {y : E} (hy : y ∈ convexHull ℝ (s : Set E)) :
    ‖(s.card : ℝ)⁻¹ • (∑ z ∈ s, z) - y‖ ≤ (1 - (s.card : ℝ)⁻¹) * D := by
  convert convexHull_min ?_ ( convex_closedBall _ _ ) hy using 1;
  rw [ Metric.mem_closedBall, dist_eq_norm' ];
  intro x hx; simp +decide [ dist_eq_norm' ] ; exact centroid_dist_le s hs x hx D hDnn hD;
```

```lean
/-
Bridge: in a vector space, `Finset.centroid ℝ s id` is the average `(1/|s|) • ∑ s`.
-/
lemma centroid_eq_smul_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (hs : s.Nonempty) :
    Finset.centroid ℝ s id = (s.card : ℝ)⁻¹ • (∑ z ∈ s, z) := by
  unfold Finset.centroid; simp +decide [ hs.ne_empty, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_not, Finset.sum_add_distrib ] ;
  rw [ Finset.smul_sum ]
```

```lean
/-
**Per-face barycentric shrinkage.** If `a, b` are centroids of two members `τa ⊆ τb`
of a `⊆`-chain, `τb` is nonempty with `‖u-v‖ ≤ M` for all `u,v ∈ τb` and `τb.card ≤ n+1`,
then `‖a - b‖ ≤ (n/(n+1)) * M`.
-/
lemma centroid_pair_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τa τb : Finset E} (hsub : τa ⊆ τb) (hane : τa.Nonempty) (hbne : τb.Nonempty)
    (n : ℕ) (hcard : τb.card ≤ n + 1)
    (M : ℝ) (hMnn : 0 ≤ M) (hM : ∀ u ∈ τb, ∀ v ∈ τb, ‖u - v‖ ≤ M) :
    ‖Finset.centroid ℝ τa id - Finset.centroid ℝ τb id‖
      ≤ ((n : ℝ) / (n + 1)) * M := by
  -- By definition of centroid, we know that the centroid of a set is within `(1 - 1/|s|) * D` of any point in the convex hull of `s`.
  have h_centroid_dist : ‖Finset.centroid ℝ τb id - Finset.centroid ℝ τa id‖ ≤ (1 - 1 / (τb.card : ℝ)) * M := by
    convert centroid_dist_convexHull_le τb hbne M hMnn hM _ using 1;
    convert centroid_eq_smul_sum τb hbne;
    rotate_left;
    grind +locals;
    exact Finset.centroid ℝ τa id;
    · exact convexHull_mono hsub ( Finset.centroid_mem_convexHull _ hane );
    · rw [ centroid_eq_smul_sum τb hbne ] ; aesop;
  rw [ norm_sub_rev ];
  refine' le_trans h_centroid_dist _;
  field_simp;
  nlinarith [ show ( τb.card : ℝ ) ≤ n + 1 by norm_cast, mul_le_mul_of_nonneg_left ( show ( τb.card : ℝ ) ≤ n + 1 by norm_cast ) hMnn ]
```

```lean
/-
**Barycentric mesh shrinkage (per face).** If every face of `K` has at most `n+1`
vertices and pairwise vertex distances `≤ M`, then any two vertices of a barycentric face
of `K` are within `(n/(n+1))·M`.
-/
lemma baryFaces_pairwise_dist_le
    (K : SimplicialComplex ℝ (Fin k → ℝ))
    (n : ℕ) (hdim : ∀ σ ∈ K.faces, σ.card ≤ n + 1)
    (M : ℝ) (hMnn : 0 ≤ M)
    (hmesh : ∀ σ ∈ K.faces, ∀ u ∈ σ, ∀ v ∈ σ, ‖u - v‖ ≤ M)
    {s : Finset (Fin k → ℝ)}
    (hs : s ∈ Submission.FamiliesOfMapsB01Bary.baryFaces K)
    {a b : Fin k → ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖a - b‖ ≤ ((n : ℝ) / (n + 1)) * M := by
  obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs;
  obtain ⟨ τa, hτa, rfl ⟩ := Finset.mem_image.mp ha
  obtain ⟨ τb, hτb, rfl ⟩ := Finset.mem_image.mp hb
  have h_subset : τa ⊆ τb ∨ τb ⊆ τa := by
    exact hch₂.total hτa hτb
  cases' h_subset with h_subset h_subset <;> simp_all +decide [ norm_sub_rev ];
  · apply centroid_pair_dist_le h_subset (K.nonempty_of_mem_faces (hch₁ hτa)) (K.nonempty_of_mem_faces (hch₁ hτb)) n (hdim τb (hch₁ hτb)) M hMnn (fun u hu v hv => hmesh τb (hch₁ hτb) u hu v hv);
  · convert centroid_pair_dist_le h_subset ( K.nonempty_of_mem_faces ( hch₁ hτb ) ) ( K.nonempty_of_mem_faces ( hch₁ hτa ) ) n ( hdim _ ( hch₁ hτa ) ) M hMnn ( fun u hu v hv => hmesh _ ( hch₁ hτa ) u hu v hv ) using 1;
    rw [ norm_sub_rev ]
```


then the mesh of a subdivision, the $`\le k+1` bound on face sizes, and the
iterated shrinkage:

```lean
open _root_.FamiliesOfMapsB01 (Subdivision)

/-- A subdivision has *mesh `≤ M`* if all pairwise vertex distances within faces are `≤ M`. -/
def MeshLE {P : Set (Fin k → ℝ)} (S : Subdivision P) (M : ℝ) : Prop :=
  ∀ σ ∈ S.complex.faces, ∀ u ∈ σ, ∀ v ∈ σ, ‖u - v‖ ≤ M
```

```lean
/-
Every face of a subdivision of `P ⊆ ℝᵏ` has at most `k+1` vertices (affine independence
in a `k`-dimensional space).
-/
lemma faces_card_le {P : Set (Fin k → ℝ)} (S : Subdivision P)
    {σ : Finset (Fin k → ℝ)} (hσ : σ ∈ S.complex.faces) : σ.card ≤ k + 1 := by
  have := S.complex.indep hσ;
  convert Nat.le_of_lt_succ _;
  rw [ affineIndependent_iff_linearIndependent_vsub ] at this;
  have := this.cardinal_le_rank; simp_all +decide [ Module.finrank_pi ] ;
  exact ⟨ Classical.choose ( Finset.card_pos.mp ( show 0 < Finset.card σ from Finset.card_pos.mpr ( by have := S.complex.nonempty_of_mem_faces hσ; aesop ) ) ), Classical.choose_spec ( Finset.card_pos.mp ( show 0 < Finset.card σ from Finset.card_pos.mpr ( by have := S.complex.nonempty_of_mem_faces hσ; aesop ) ) ) ⟩
```

```lean
/-- The barycentric subdivision of a subdivision, again a subdivision of `P`. -/
noncomputable def barySub {P : Set (Fin k → ℝ)} (S : Subdivision P) : Subdivision P :=
  Submission.FamiliesOfMapsB01Bary.barycentricSubdivision S.complex S.faces_finite S.space_eq
```

```lean
/-
Every subdivision has some finite mesh bound.
-/
lemma exists_meshLE {P : Set (Fin k → ℝ)} (S : Subdivision P) :
    ∃ M : ℝ, 0 ≤ M ∧ MeshLE S M := by
  refine' ⟨ 2 * ( ∑ x ∈ S.faces_finite.toFinset.biUnion id, ‖x‖ ), _, _ ⟩;
  · exact mul_nonneg zero_le_two <| Finset.sum_nonneg fun _ _ => norm_nonneg _;
  · intro σ hσ u hu v hv;
    refine' le_trans ( norm_sub_le _ _ ) _;
    rw [ two_mul ];
    exact add_le_add ( Finset.single_le_sum ( fun x _ => norm_nonneg x ) ( by aesop ) ) ( Finset.single_le_sum ( fun x _ => norm_nonneg x ) ( by aesop ) )
```

```lean
/-
Barycentric subdivision shrinks the mesh by the factor `k/(k+1)`.
-/
lemma barySub_meshLE {P : Set (Fin k → ℝ)} (S : Subdivision P)
    (M : ℝ) (hMnn : 0 ≤ M) (hS : MeshLE S M) :
    MeshLE (barySub S) (((k : ℝ) / (k + 1)) * M) := by
  intro s hs a ha b hb;
  convert baryFaces_pairwise_dist_le S.complex k ( fun σ hσ => faces_card_le S hσ ) M hMnn hS hs ha hb using 1
```

```lean
/-
Iterated barycentric subdivision shrinks the mesh geometrically.
-/
lemma iter_barySub_meshLE {P : Set (Fin k → ℝ)} (S : Subdivision P)
    (M : ℝ) (hMnn : 0 ≤ M) (hS : MeshLE S M) (r : ℕ) :
    MeshLE (barySub^[r] S) ((((k : ℝ) / (k + 1)) ^ r) * M) := by
  induction' r with r ih;
  · simpa using hS;
  · convert barySub_meshLE ( barySub^[r] S ) ( ( k / ( k + 1 ) ) ^ r * M ) ( by positivity ) ih using 1 ; ring;
    · -- By definition of function iteration, we have `barySub^[1 + r] S = barySub (barySub^[r] S)`.
      simp [Function.iterate_add_apply];
    · ring
```

```lean
/-
**Existence of arbitrarily fine subdivisions.** Any subdivision of `P` admits an
iterated barycentric subdivision with mesh `≤ ε`, for any `ε > 0`.
-/
theorem exists_fine_subdivision {P : Set (Fin k → ℝ)} (S : Subdivision P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, MeshLE (barySub^[r] S) ε := by
  obtain ⟨ M, hM_nn, hM ⟩ := exists_meshLE S;
  by_cases hM_pos : 0 < M;
  · obtain ⟨ r, hr ⟩ := exists_pow_lt_of_lt_one ( show 0 < ε / M by positivity ) ( show ( k : ℝ ) / ( k + 1 ) < 1 by rw [ div_lt_iff₀ ] <;> linarith );
    exact ⟨ r, fun σ hσ u hu v hv => le_trans ( iter_barySub_meshLE S M hM_nn hM r σ hσ u hu v hv ) ( by rw [ lt_div_iff₀ hM_pos ] at hr; nlinarith ) ⟩;
  · exact ⟨ 0, fun σ hσ u hu v hv => by simpa [ show M = 0 by linarith ] using hM σ hσ u hu v hv |> le_trans <| by linarith ⟩
```

# Lemma 8.6
%%%
number := false
%%%

*Lemma 8.6* (refinement)*.* _Every face of $`K'` lies in the closed cell of a
single face of $`K`; iterating, every face of $`K^{(r)}` lies in the closed cell of a
single face of $`K`._ (Immediate: the greatest member of the defining chain contains
every member, so all the centroids lie in its closed cell. Used in Step 5.4.)
$`\blacksquare`

```lean
/-
**Refinement (one step).** Every barycentric face of `K` lies in the convex hull of a
single face of `K` (the top element of its defining chain).
-/
lemma baryFaces_subset_face_hull
    (K : SimplicialComplex ℝ (Fin k → ℝ))
    {s : Finset (Fin k → ℝ)}
    (hs : s ∈ Submission.FamiliesOfMapsB01Bary.baryFaces K) :
    ∃ σ ∈ K.faces, ∀ a ∈ s, a ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
  obtain ⟨ch, hch⟩ := hs;
  obtain ⟨σmax, hσmax⟩ : ∃ σmax ∈ ch, ∀ σ ∈ ch, σ ⊆ σmax := by
    exact Submission.FamiliesOfMapsB01Bary.chain_has_max ch hch.2.2.1 hch.2.1;
  refine' ⟨ σmax, hch.1 hσmax.1, _ ⟩ ; simp_all +decide [ Finset.subset_iff ];
  intro a ha; exact (by
  have h_centroid_mem_convexHull : Finset.centroid ℝ a id ∈ convexHull ℝ (a : Set (Fin k → ℝ)) := by
    apply Finset.centroid_mem_convexHull;
    exact K.nonempty_of_mem_faces ( hch.1 ha );
  exact convexHull_mono ( fun x hx => hσmax.2 a ha hx ) h_centroid_mem_convexHull);

end Fine
end Submission
```

This completes Theorem A in full.
