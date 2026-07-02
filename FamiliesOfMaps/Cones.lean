import VersoManual
import Mathlib
import FamiliesOfMaps.Statement

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "Cone Subdivisions (Case 3 of Theorem 7.1)" =>
%%%
tag := "cones"
file := some "cones"
number := false
%%%

Given a simplicial complex and an apex point lying off the affine span of its
underlying space, the *cone* over it is again a simplicial complex, whose
underlying space is the convex join. This is the inductive step of Case 3 of
{ref "triangulation"}[Theorem 7.1]. The verification, from the informal proof:

* _Affine independence_: $`\{v\}\cup\sigma` is affinely independent because $`\sigma`
  is and $`v` lies off the affine span of $`K`'s space (which contains $`\sigma`).
* _Downward closure_: a nonempty subset of $`\{v\}\cup\sigma` either omits $`v` (then it
  is a subset of $`\sigma`, a face of $`K`) or is $`\{v\}\cup\sigma'` for a subset
  $`\sigma' \subseteq \sigma` (a face of $`K` if nonempty, else the face $`\{v\}`).
* _Gluing_: the key observation is *uniqueness of the apex height*: if
  $`(1-a)v + a\,b = (1-a')v + a'\,b'` with $`b, b'` in the affine span of $`P'` and
  $`a \ne a'`, then one can solve for $`v` as an affine combination of $`b` and $`b'`,
  putting $`v` in that span — contradiction; so $`a = a'`. Given this, a point in the
  intersection of two cone cells $`\operatorname{conv}(\{v\}\cup\sigma)` and
  $`\operatorname{conv}(\{v\}\cup\tau)` has a common height $`a`; if $`a = 0` the point
  is $`v`; otherwise the base points agree and lie in
  $`\operatorname{conv}(\sigma)\cap\operatorname{conv}(\tau) \subseteq \operatorname{conv}(\sigma\cap\tau)` (gluing in $`K`), so the point lies in
  $`\operatorname{conv}(\{v\}\cup(\sigma\cap\tau))`. The mixed cases (one cell coned,
  one not) are handled the same way: a point of $`\operatorname{conv}(\sigma)`
  ($`\sigma` a face of $`K`) lies in the affine span of $`P'`, so its height in any cone
  representation is $`1`, reducing again to gluing in $`K`.


In Lean: the face set, its affine independence and downward closure, the
supporting facts for gluing (including the unique apex height), and the
assembled complex with its underlying space:

```lean
open Geometry Set Finset
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}
```

```lean
/-- The face set of the cone with apex `v` over a simplicial complex `K'`:
the faces of `K'`, the cones `insert v σ` over them, the apex `{v}`, and `∅`
(the last removed by `ofErase`). -/
def coneFaceSet (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ)) :
    Set (Finset (Fin k → ℝ)) :=
  K'.faces ∪ (insert v '' K'.faces) ∪ {{v}} ∪ {∅}
```

```lean
/-
Affine independence of every face of the cone face set.
-/
lemma coneFaceSet_indep (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ))
    (hv : v ∉ affineSpan ℝ K'.space) :
    ∀ s ∈ coneFaceSet v K', AffineIndependent ℝ ((↑) : s → (Fin k → ℝ)) := by
  intro s hs
  by_cases h : s = ∅ ∨ s = {v} ∨ s ∈ K'.faces ∨ ∃ σ ∈ K'.faces, s = insert v σ;
  · rcases h with ( rfl | rfl | h | ⟨ σ, hσ, rfl ⟩ );
    · exact affineIndependent_of_subsingleton _ _;
    · exact affineIndependent_of_subsingleton _ _;
    · exact K'.indep h;
    · by_cases h : v ∈ σ;
      · exact False.elim <| hv <| subset_affineSpan ℝ _ <| K'.subset_space hσ h;
      · convert AffineIndependent.affineIndependent_of_notMem_span _ _;
        exact ⟨ v, Finset.mem_insert_self _ _ ⟩;
        · have := K'.indep hσ;
          convert this.comp_embedding _;
          swap;
          refine' ⟨ fun x => ⟨ x.val, _ ⟩, fun x y hxy => _ ⟩;
          grind;
          grind;
          rfl;
        · convert hv using 1;
          simp +decide [ Set.image, Subtype.ext_iff ];
          rw [ show { x : Fin k → ℝ | ¬x = v ∧ ( x = v ∨ x ∈ σ ) } = σ by ext x; by_cases hx : x = v <;> aesop ];
          exact iff_of_false ( fun h' => hv <| affineSpan_mono ℝ ( K'.subset_space hσ ) h' ) hv;
  · grind +locals
```

```lean
/-
The cone face set is a lower set (downward closed under `⊆`).
-/
lemma coneFaceSet_isLowerSet (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ)) :
    IsLowerSet (coneFaceSet v K') := by
  intro a b hab ha;
  simp_all +decide [ coneFaceSet ];
  rcases ha with ( rfl | rfl | ha | ⟨ s, hs, rfl ⟩ );
  · aesop;
  · rw [ Finset.subset_singleton_iff ] at hab ; aesop;
  · grind +suggestions;
  · by_cases hv : v ∈ b;
    · have h_erase : b.erase v ⊆ s := by
        grind;
      by_cases h_erase_empty : b.erase v = ∅;
      · grind;
      · exact Or.inr <| Or.inr <| Or.inr <| ⟨ b.erase v, K'.down_closed hs h_erase <| Finset.nonempty_of_ne_empty h_erase_empty, by rw [ Finset.insert_erase hv ] ⟩;
    · grind +suggestions
```

```lean
/-
The convex hull of a face is contained in the affine span of the whole space.
-/
lemma face_convexHull_subset_affineSpan (K' : SimplicialComplex ℝ (Fin k → ℝ))
    {σ : Finset (Fin k → ℝ)} (hσ : σ ∈ K'.faces) :
    convexHull ℝ (σ : Set (Fin k → ℝ)) ⊆ (affineSpan ℝ K'.space : Set (Fin k → ℝ)) := by
  refine' convexHull_min _ _;
  · exact fun x hx => subset_affineSpan ℝ _ <| K'.subset_space hσ hx;
  · exact (affineSpan ℝ K'.space).convex
```

```lean
/-
**Unique apex height.** If `v` lies off `affineSpan K'.space`, then in any segment
representation `(1-a)•v + a•b` with base `b` in that affine span, the height `a` is
determined: two such representations forcing the same point have the same `a`.
-/
lemma apex_param_unique (K' : SimplicialComplex ℝ (Fin k → ℝ))
    {v : Fin k → ℝ} (hv : v ∉ affineSpan ℝ K'.space)
    {a a' : ℝ} {b b' : Fin k → ℝ}
    (hb : b ∈ affineSpan ℝ K'.space) (hb' : b' ∈ affineSpan ℝ K'.space)
    (h : (1 - a) • v + a • b = (1 - a') • v + a' • b') : a = a' := by
  contrapose! hv;
  -- Rearrange h to get $(a' - a) • v = a' • b' - a • b$.
  have h_rearrange : (a' - a) • v = a' • b' - a • b := by
    exact eq_of_sub_eq_zero ( by ext x; have := congr_fun h x; norm_num at *; linarith );
  convert AffineSubspace.smul_vsub_vadd_mem _ _ hb' hb hb using 1;
  swap;
  exact ( a' - a ) ⁻¹ * a';
  ext i; have := congr_fun h_rearrange i; norm_num at *; rw [ inv_mul_eq_div, div_mul_eq_mul_div, div_add', eq_div_iff ] <;> cases lt_or_gt_of_ne hv <;> nlinarith;
```

```lean
set_option maxHeartbeats 4000000 in
/-- The intersection (glue-nicely) condition for the cone face set. -/
lemma coneFaceSet_inter (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ))
    (hv : v ∉ affineSpan ℝ K'.space) :
    ∀ s ∈ coneFaceSet v K', ∀ t ∈ coneFaceSet v K',
      convexHull ℝ (s : Set (Fin k → ℝ)) ∩ convexHull ℝ (t : Set (Fin k → ℝ)) ⊆
        convexHull ℝ ((s : Set (Fin k → ℝ)) ∩ (t : Set (Fin k → ℝ))) := by
  intro s hs t ht;
  rcases hs with ( ( hs | hs ) | hs | hs ) <;> rcases ht with ( ( ht | ht ) | ht | ht ) <;> simp_all +decide [ Set.subset_def ];
  · rcases hs with ( hs | ⟨ x, hx, rfl ⟩ ) <;> rcases ht with ( ht | ⟨ y, hy, rfl ⟩ );
    · have := K'.convexHull_inter_convexHull hs ht;
      exact fun x hx₁ hx₂ => this ▸ ⟨ hx₁, hx₂ ⟩;
    · intro x hx₁ hx₂;
      -- Since $x \in \text{convexHull}(\text{insert } v y)$, we have $x = (1 - a) • v + a • b$ for some $a \in [0, 1]$ and $b \in \text{convexHull}(y)$.
      obtain ⟨a, ha, b, hb, hx⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ convexHull ℝ (y : Set (Fin k → ℝ)), x = (1 - a) • v + a • b := by
        have h_convex_hull : convexHull ℝ (insert v y : Set (Fin k → ℝ)) = convexJoin ℝ {v} (convexHull ℝ (y : Set (Fin k → ℝ))) := by
          by_cases hy : y.Nonempty <;> simp_all +decide [ convexHull_insert ];
          exact absurd ‹∅ ∈ K'.faces› ( by simpa using K'.empty_notMem );
        simp_all +decide [ convexJoin ];
        rcases hx₂ with ⟨ b, hb, hx₂ ⟩ ; rw [ segment_eq_image ] at hx₂; obtain ⟨ a, ha, rfl ⟩ := hx₂; exact ⟨ a, ⟨ by linarith [ Set.mem_Icc.mp ha ], by linarith [ Set.mem_Icc.mp ha ] ⟩, b, hb, rfl ⟩ ;
      have h_a_one : a = 1 := by
        have h_a_one : a = 1 := by
          have h_b_in_affineSpan : b ∈ affineSpan ℝ K'.space := by
            exact face_convexHull_subset_affineSpan K' hy hb
          have h_x_in_affineSpan : x ∈ affineSpan ℝ K'.space := by
            exact face_convexHull_subset_affineSpan K' hs hx₁
          have h_a_one : (1 - a) • v + a • b ∈ affineSpan ℝ K'.space := by
            aesop;
          contrapose! hv;
          convert AffineSubspace.vadd_mem_of_mem_direction ( show ( 1 / ( 1 - a ) ) • ( ( 1 - a ) • v + a • b - b ) ∈ ( affineSpan ℝ K'.space ).direction from ?_ ) h_b_in_affineSpan using 1;
          · ext i; simp +decide [ hv, sub_ne_zero, smul_smul ] ; ring;
            grind;
          · exact Submodule.smul_mem _ _ ( AffineSubspace.vsub_mem_direction h_a_one h_b_in_affineSpan );
        exact h_a_one;
      simp_all +decide [ convexHull_insert ];
      have h_inter : b ∈ convexHull ℝ (s ∩ y : Set (Fin k → ℝ)) := by
        have := K'.convexHull_inter_convexHull hs hy;
        exact this ▸ ⟨ hx₁, hb ⟩;
      exact convexHull_mono ( by aesop_cat ) h_inter;
    · have h_convexHull_insert : (convexHull ℝ (insert v x : Set (Fin k → ℝ))) = convexJoin ℝ {v} (convexHull ℝ (x : Set (Fin k → ℝ))) := by
        rw [ convexHull_insert ] ; aesop;
        exact Finset.nonempty_of_ne_empty ( by rintro rfl; exact K'.empty_notMem hx );
      simp_all +decide [ convexJoin_singleton_left, segment_eq_image ];
      rintro _ y hy a ha₁ ha₂ rfl hy';
      have h_apex_param_unique : a = 1 := by
        apply apex_param_unique K' hv;
        exact face_convexHull_subset_affineSpan K' hx hy;
        convert face_convexHull_subset_affineSpan K' ht hy' using 1;
        norm_num;
      simp_all +decide [ convexHull_insert ];
      have h_convexHull_inter : (convexHull ℝ (x : Set (Fin k → ℝ))) ∩ (convexHull ℝ (t : Set (Fin k → ℝ))) ⊆ (convexHull ℝ (x ∩ t : Set (Fin k → ℝ))) := by
        grind +suggestions;
      exact h_convexHull_inter ⟨ hy, hy' ⟩ |> fun h => convexHull_mono ( by aesop_cat ) h;
    · intro z hz₁ hz₂
      have hz : z ∈ convexJoin ℝ {v} (convexHull ℝ (x : Set (Fin k → ℝ))) ∧ z ∈ convexJoin ℝ {v} (convexHull ℝ (y : Set (Fin k → ℝ))) := by
        simp_all +decide [ convexHull_insert, convexJoin_singleton_left ];
        rw [ convexHull_insert ] at hz₁ hz₂;
        · simp_all +decide [ convexJoin ];
        · exact Finset.nonempty_of_ne_empty ( by rintro rfl; exact K'.empty_notMem hy );
        · exact Finset.nonempty_of_ne_empty ( by rintro rfl; simp_all +decide [ SimplicialComplex.empty_notMem ] );
      obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ convexHull ℝ (x : Set (Fin k → ℝ)), z = (1 - a) • v + a • b := by
        simp_all +decide [ segment_eq_image ];
        rcases hz.1 with ⟨ b, hb, a, ha, rfl ⟩ ; exact ⟨ a, ha, b, hb, rfl ⟩
      obtain ⟨a', ha', b', hb', hab'⟩ : ∃ a' ∈ Set.Icc (0 : ℝ) 1, ∃ b' ∈ convexHull ℝ (y : Set (Fin k → ℝ)), z = (1 - a') • v + a' • b' := by
        simp_all +decide [ segment_eq_image ];
        rcases hz.2 with ⟨ i, hi, x, hx, hx' ⟩ ; exact ⟨ x, hx, i, hi, hx'.symm ⟩ ;
      have h_eq : a = a' := by
        apply apex_param_unique K' hv;
        exact face_convexHull_subset_affineSpan K' hx hb;
        exact face_convexHull_subset_affineSpan K' hy hb';
        rw [ ← hab, ← hab' ];
      by_cases ha : a = 0 <;> simp_all +decide [ convexHull_insert ];
      · exact subset_convexHull ℝ _ ( by aesop );
      · have h_eq : b ∈ convexHull ℝ (x ∩ y : Set (Fin k → ℝ)) := by
          have := K'.convexHull_inter_convexHull hx hy;
          exact this ▸ ⟨ hb, hb' ⟩;
        have h_eq : (1 - a') • v + a' • b ∈ convexHull ℝ (insert v (x ∩ y : Set (Fin k → ℝ))) := by
          rw [ convexHull_insert ];
          · simp +decide [ convexJoin ];
            exact ⟨ b, h_eq, by rw [ segment_eq_image ] ; exact ⟨ a', ⟨ by linarith, by linarith ⟩, by simp +decide [ add_comm ] ⟩ ⟩;
          · contrapose! h_eq; aesop;
        convert h_eq using 1;
        congr with x ; aesop;
  · contrapose! hv;
    obtain ⟨ x, hx, rfl, hx' ⟩ := hv;
    refine' face_convexHull_subset_affineSpan K' _ |> fun h => h hx;
    aesop;
  · contrapose! hv;
    exact face_convexHull_subset_affineSpan K' ( ht.elim ( fun h => h ) fun ⟨ x, hx, hx' ⟩ => hx' ▸ by aesop ) hv.1
```

```lean
/-- The cone with apex `v` over a simplicial complex `K'` (`v` off `affineSpan K'.space`). -/
noncomputable def coneComplex (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ))
    (hv : v ∉ affineSpan ℝ K'.space) :
    SimplicialComplex ℝ (Fin k → ℝ) :=
  SimplicialComplex.ofErase
    (coneFaceSet v K')
    (coneFaceSet_indep v K' hv)
    (coneFaceSet_isLowerSet v K')
    (coneFaceSet_inter v K' hv)
```

```lean
/-
The underlying space of the cone is the convex join of `{v}` with `K'.space`.
-/
lemma coneComplex_space (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ))
    (hv : v ∉ affineSpan ℝ K'.space) (hne : K'.space.Nonempty) :
    (coneComplex v K' hv).space = convexJoin ℝ {v} K'.space := by
  refine' Set.Subset.antisymm _ _;
  · intro x hx;
    obtain ⟨ s, hs, hx ⟩ := ( coneComplex v K' hv ).mem_space_iff.mp hx;
    -- Since $s$ is a face of the cone complex, it must be of the form $insert v σ$ for some $σ ∈ K'.faces$ or $σ = ∅$.
    by_cases hs_empty : s = ∅ ∨ s = {v};
    · rcases hs_empty with ( rfl | rfl ) <;> simp_all +decide [ convexJoin ];
      exact ⟨ hne.some, hne.choose_spec, left_mem_segment _ _ _ ⟩;
    · -- Since $s$ is not empty and not equal to $\{v\}$, it must be of the form $insert v σ$ for some $σ ∈ K'.faces$.
      obtain ⟨σ, hσ⟩ : ∃ σ ∈ K'.faces, s = insert v σ ∨ s = σ := by
        have := hs;
        unfold coneComplex at this;
        unfold SimplicialComplex.ofErase at this; simp_all +decide [ coneFaceSet ] ;
        grind;
      cases hσ.2 <;> simp_all +decide [ convexJoin_singleton_left ];
      · rw [ convexHull_insert ] at hx;
        · simp_all +decide [ convexJoin_singleton_left, segment_eq_image ];
          exact ⟨ hx.choose, K'.mem_space_iff.mpr ⟨ σ, hσ, hx.choose_spec.1 ⟩, hx.choose_spec.2 ⟩;
        · contrapose! hs_empty; aesop;
      · exact ⟨ x, by
          exact Set.mem_iUnion₂.mpr ⟨ σ, hσ, hx ⟩, by
          exact right_mem_segment _ _ _ ⟩;
  · intro x hx; simp_all +decide [ convexJoin ] ;
    obtain ⟨ y, hy, hx ⟩ := hx; rw [ segment_eq_image ] at hx; obtain ⟨ t, ht, rfl ⟩ := hx; simp_all +decide [ SimplicialComplex.mem_space_iff ] ;
    obtain ⟨ s, hs, hy ⟩ := hy; use insert v s; simp_all +decide [ coneComplex ] ;
    refine' ⟨ _, _ ⟩;
    · exact Set.mem_union_left _ ( Set.mem_union_left _ ( Set.mem_union_right _ ( Set.mem_image_of_mem _ hs ) ) );
    · rw [ convexHull_insert ] <;> norm_num [ hy ];
      · exact ⟨ y, hy, ⟨ 1 - t, t, by linarith, by linarith, by simp +decide [ add_comm ] ⟩ ⟩;
      · contrapose! hv; aesop;
```

```lean
/-
If `K'.faces` is finite, so are the cone's faces.
-/
lemma coneComplex_faces_finite (v : Fin k → ℝ) (K' : SimplicialComplex ℝ (Fin k → ℝ))
    (hv : v ∉ affineSpan ℝ K'.space) (hfin : K'.faces.Finite) :
    (coneComplex v K' hv).faces.Finite := by
  refine' Set.Finite.subset ( hfin.union ( Set.Finite.image ( fun s => insert v s ) hfin ) |> Set.Finite.union <| Set.finite_singleton { v } |> Set.Finite.union <| Set.finite_singleton ∅ ) _;
  intro s hs; simp_all +decide [ coneComplex, coneFaceSet ] ;

end FamiliesOfMapsB01
end Submission
```
