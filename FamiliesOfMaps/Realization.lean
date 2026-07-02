import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Regular

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "4. From Vertex Labellings to Handles" =>
%%%
tag := "realization"
file := some "realization"
number := false
%%%

The handles of Theorem 3.4 are produced in two stages: first a combinatorial *vertex
labelling* family on a suitable subdivision, then its *affine realization* as
continuous self-maps.

# Definition 4.0
%%%
number := false
%%%

*Definition 4.0.* Let $`K` be a subdivision of $`P`. A *labelling* assigns to each
vertex $`q` of $`K` a point $`\ell(q) \in \mathbb R^k`. A family $`\{\ell_\alpha\}` of
labellings is *admissible* if:

  (L1) every value $`\ell_\alpha(q)` lies in $`P`;

  (L2) for every _active_ $`\alpha` and every extreme subset $`Q` of $`P`: every vertex
  $`q` of $`K` lying in $`Q` has $`\ell_\alpha(q) \in Q` ("face-respecting");

  (L3) for every facet $`D` of $`K` there is a set $`A` of at most $`k` indices such that
  for $`\alpha \notin A`, the labelling $`\ell_\alpha` is constant on the vertex set
  $`D`.


(As with Definition 3.0, the labelling family's properties appear in Lean as the
hypotheses of the assembly theorem `handle_family_of_labellings` below.)

We take the two stages in the order the Lean development does: first the affine
realization of a single labelling, then the convexity lemma and the assembly.

# Proposition 4.2
%%%
number := false
%%%

*Proposition 4.2* (realization of one labelling)*.* _Let $`K` be a subdivision of
the convex polytope $`P` and $`\ell` a labelling whose values lie in $`P`. Then there is
a continuous map $`G : P \to P` with the_ *carrier-hull property*: _whenever
$`p \in \operatorname{conv}(\sigma)` for a face $`\sigma` of $`K`, one has
$`G(p) \in \operatorname{conv}(\ell(\sigma))`._

_Proof._ For each face $`\sigma` of $`K`, its vertex set is affinely independent, so
there is an affine map $`A_\sigma : \mathbb R^k \to \mathbb R^k` with
$`A_\sigma(q) = \ell(q)` for every vertex $`q \in \sigma`. (Coordinatewise, one needs an
affine functional with prescribed values on an affinely independent finite set: fix a
base point $`p_0 \in \sigma`; the difference vectors $`q - p_0`,
$`q \in \sigma \smallsetminus \{p_0\}`, are linearly independent, so a linear functional
taking prescribed values on them exists — extend to a basis — and one translates.)

Any two of these agree where they must: if
$`p \in \operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau)`, then by the
complex axiom $`p \in \operatorname{conv}(\sigma \cap \tau)`, which lies in the affine
span of $`\sigma \cap \tau`; the affine maps $`A_\sigma` and $`A_\tau` agree on
$`\sigma \cap \tau` (both equal $`\ell` there), hence on its affine span, hence at $`p`.

Since the underlying space of $`K` is $`P`, every $`p \in P` lies in some closed cell;
define $`G(p) := A_\sigma(p)` for any face $`\sigma` whose closed cell contains $`p`
(well defined by the previous paragraph). The closed cells
$`\operatorname{conv}(\sigma)`, $`\sigma` ranging over the finitely many faces, form a
finite closed cover of $`P` on each member of which $`G` is (affine, hence) continuous,
so $`G` is continuous.

Carrier-hull property: if $`p \in \operatorname{conv}(\sigma)`, then
$`G(p) = A_\sigma(p) \in A_\sigma(\operatorname{conv} \sigma) = \operatorname{conv}(A_\sigma(\sigma)) = \operatorname{conv}(\ell(\sigma))`, as affine
maps commute with convex hulls. Finally $`G` maps into $`P`: each
$`\operatorname{conv}(\ell(\sigma)) \subseteq P` since $`\ell(\sigma) \subseteq P` and
$`P` is convex. $`\blacksquare`


In Lean, the prescribed-values affine maps are built first, then glued:

```lean
open Set Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}
```

```lean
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
```

```lean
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
```

```lean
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
```

We first record the key convexity fact used to transfer (L2) to the realized handles.

# Lemma 4.1
%%%
number := false
%%%

*Lemma 4.1* (support of a convex combination inside a face)*.* _Let $`Q` be an
extreme subset of the convex set $`P`, and suppose a point of $`Q` is written as a
convex combination, with all weights strictly positive, of finitely many points of
$`P`. Then all those points lie in $`Q`._

_Proof._ Induction on the number of points. One point is trivial. Given
$`y_0 = a\,q + b\,z \in Q` with $`a, b > 0`, $`a + b = 1`, $`q \in P`, and $`z` the
renormalized convex combination of the remaining points (which lies in $`P` by
convexity): extremality applied to this expression gives $`q \in Q` and $`z \in Q` (if
$`q = z` this is immediate, since then $`y_0 = q = z`); apply the inductive hypothesis
to $`z` with the renormalized (still strictly positive) weights. $`\blacksquare`

```lean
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
```

# Proposition 4.3
%%%
number := false
%%%

*Proposition 4.3* (handles from labellings)*.* _Let $`K` be a subdivision of $`P`
and $`\{\ell_\alpha\}` an admissible labelling family. Let $`g_\alpha : P \to P` be the
realization of $`\ell_\alpha` from Proposition 4.2. Then $`(K, \{g_\alpha\})` is a
handle family._

_Proof._ *(b), constancy:* Fix a facet $`D` and the set $`A` from (L3). For
$`\alpha \notin A`, $`\ell_\alpha` is constant on $`D`, say with value $`z`; the
carrier-hull property gives, for every $`p \in \operatorname{conv}(D)`,
$`g_\alpha(p) \in \operatorname{conv}(\{z\}) = \{z\}`; so $`g_\alpha` is constant on the
closed cell.

*(a), face preservation:* Let $`\alpha` be active (otherwise there is nothing to
prove), let $`Q` be a boundary subpolyhedron (a polytope, and an extreme subset of
$`P`), and let $`p \in Q`. Choose a face $`\sigma` of $`K` with
$`p \in \operatorname{conv}(\sigma)` and write $`p` as a convex combination of the
vertices of $`\sigma`; discard the vertices of weight zero, leaving a subset
$`\tau \subseteq \sigma` (again a face of $`K`, being a nonempty subset of a face) with
$`p \in \operatorname{conv}(\tau)` and all weights strictly positive. By Lemma 4.1
(applied to the extreme subset $`Q` and this positive combination), every vertex of
$`\tau` lies in $`Q`. By (L2), $`\ell_\alpha` maps every vertex of $`\tau` into $`Q`. By
the carrier-hull property applied to $`\tau`,
$`g_\alpha(p) \in \operatorname{conv}(\ell_\alpha(\tau)) \subseteq \operatorname{conv}(Q) = Q`. $`\blacksquare`

```lean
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
```

So Theorem 3.4 reduces to: _if $`N > k`, an admissible labelling family exists on some
subdivision of $`P`._ This is Step 5.
