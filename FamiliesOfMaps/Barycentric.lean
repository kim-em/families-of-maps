import VersoManual
import Mathlib
import FamiliesOfMaps.Statement

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "8. The Barycentric Subdivision" =>
%%%
tag := "barycentric"
file := some "barycentric"
number := false
%%%

Let $`K` be a finite geometric simplicial complex in $`\mathbb R^k`. For a nonempty
finite $`\sigma`, write $`b(\sigma)` for its *centroid* (average of its elements).

# Definition 8.1
%%%
number := false
%%%

*Definition 8.1.* The *barycentric subdivision* $`K'` of $`K` has as faces the sets
$$`\{\,b(\sigma) : \sigma \in \mathrm{ch}\,\}, \qquad \mathrm{ch} \text{ a nonempty chain (under $\subseteq$) of faces of } K.`

```lean
open Geometry Set Finset
open scoped Topology BigOperators

namespace Submission
namespace FamiliesOfMapsB01Bary

variable {k : ℕ}
```


(In Lean the definition appears below, as `baryFaces`, once the facts needed to
make it a simplicial complex are in place.) A helper expresses a centroid as an
indicator-weighted sum over an ambient vertex set:

```lean
/-
The centroid of a finite nonempty set `s ⊆ t`, written as an indicator-weighted sum
over the ambient set `t`.
-/
lemma centroid_eq_indicator_sum (s t : Finset (Fin k → ℝ)) (hst : s ⊆ t)
    (hs : s.Nonempty) :
    Finset.centroid ℝ s id
      = ∑ x ∈ t, (if x ∈ s then (1 / s.card : ℝ) else 0) • x := by
  simp +decide [ Finset.sum_ite, centroid ];
  rw [ Finset.inter_eq_right.mpr hst, affineCombination_eq_linear_combination ]; all_goals simp +decide [ centroidWeights, hs.ne_empty ]
```

# Lemma 8.2
%%%
number := false
%%%

*Lemma 8.2* (centroids of a chain are affinely independent)*.* _If
$`c_0 \subsetneq c_1 \subsetneq \dots \subsetneq c_n` are nonempty subsets of an
affinely independent finite set $`t`, then $`b(c_0), \dots, b(c_n)` are affinely
independent._

_Proof._ Suppose $`\sum_i \lambda_i\, b(c_i) = 0` with $`\sum_i \lambda_i = 0`; we show
all $`\lambda_i = 0`. Expanding each centroid, the left side is a combination of the
points of $`t` with coefficient at $`u \in t` equal to
$`a(u) := \sum_{i:\, u \in c_i} \lambda_i / |c_i|`; the total $`\sum_{u} a(u) = \sum_i \lambda_i = 0`, so affine independence of $`t` forces $`a(u) = 0` for every $`u`.
If some $`\lambda_i \ne 0`, take $`i_0` maximal with $`\lambda_{i_0} \ne 0` and pick a
vertex $`u \in c_{i_0}` not in $`c_{i_0 - 1}` (strictness of the chain; for $`i_0 = 0`
any $`u \in c_0`). Then $`u \notin c_j` for all $`j < i_0` (the chain is increasing), so
$`a(u) = \sum_{j \ge i_0,\, u \in c_j} \lambda_j / |c_j| = \lambda_{i_0}/|c_{i_0}| \ne 0` (terms with $`j > i_0` vanish by maximality), a contradiction. $`\blacksquare`

```lean
/-
**Keystone: centroids of a strict chain are affinely independent.**
If `t` is an affinely independent finite set and `c : Fin (n+1) → Finset _` is a strictly
monotone chain of *nonempty* subsets of `t`, then the map sending `i` to the centroid of
`c i` is affinely independent.
-/
set_option maxHeartbeats 1600000 in
lemma affineIndependent_centroid_chain
    {n : ℕ} (t : Finset (Fin k → ℝ))
    (ht : AffineIndependent ℝ ((↑) : t → (Fin k → ℝ)))
    (c : Fin (n + 1) → Finset (Fin k → ℝ))
    (hsub : ∀ i, c i ⊆ t)
    (hne : ∀ i, (c i).Nonempty)
    (hmono : StrictMono c) :
    AffineIndependent ℝ (fun i : Fin (n + 1) => Finset.centroid ℝ (c i) id) := by
  by_contra h_contra;
  -- Suppose weights `w : Fin (n+1) → ℝ` with `∑ i, w i = 0`, `∑ i, w i • centroid ℝ (c i) id = 0`, and some `w i ≠ 0`.
  obtain ⟨w, hw_sum_zero, hw_weighted_sum_zero, hw_nonzero⟩ : ∃ w : Fin (n + 1) → ℝ, ∑ i, w i = 0 ∧ ∑ i, w i • Finset.centroid ℝ (c i) id = 0 ∧ ∃ i, w i ≠ 0 := by
    simp_all +decide [ affineIndependent_iff_of_fintype ];
  -- For each `i`, pick a "new" vertex `v i ∈ c i` with `v i ∉ c j` for all `j < i`.
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → (Fin k → ℝ), ∀ i, v i ∈ c i ∧ ∀ j < i, v i ∉ c j := by
    have hv_exists : ∀ i, ∃ v ∈ c i, ∀ j < i, v ∉ c j := by
      intro i
      by_cases hi : i = 0;
      · exact Exists.elim ( hne i ) fun x hx => ⟨ x, hx, by simp +decide [ hi ] ⟩;
      · have hv_exists : ∃ v ∈ c i, v ∉ c (i - 1) := by
          exact Finset.not_subset.mp fun h => not_le_of_gt ( hmono ( show i - 1 < i from by
                                                                      rcases i with ⟨ _ | i, hi ⟩ <;> norm_num [ Fin.ext_iff, Fin.coe_sub_one ] at *;
                                                                      norm_num [ Fin.lt_def, Fin.ext_iff, Fin.coe_sub_one ] ) ) h;
        obtain ⟨ v, hv₁, hv₂ ⟩ := hv_exists;
        refine' ⟨ v, hv₁, fun j hj => _ ⟩;
        exact fun h => hv₂ <| hmono.monotone ( show j ≤ i - 1 from by
                                                convert Nat.le_sub_one_of_lt hj;
                                                rw [ Fin.le_iff_val_le_val, Fin.coe_sub_one ] ; aesop ) h;
    exact ⟨ fun i => Classical.choose ( hv_exists i ), fun i => Classical.choose_spec ( hv_exists i ) ⟩;
  -- Using the helper, `∑ j, w j • centroid ℝ (c j) id = ∑ x ∈ t, (∑ j, w j • (if x ∈ c j then 1/(c j).card else 0)) • x = 0`.
  have h_sum_zero : ∑ x ∈ t, (∑ j, w j • (if x ∈ c j then (1 / (c j).card : ℝ) else 0)) • x = 0 := by
    convert hw_weighted_sum_zero using 1;
    simp +decide [ Finset.sum_smul, centroid_eq_indicator_sum _ _ ( hsub _ ) ( hne _ ) ];
    rw [ Finset.sum_comm ];
    simp +decide [ Finset.sum_ite, Finset.smul_sum, smul_smul ];
  -- Since `t` is affinely independent and the weights `(fun x => ∑ j, w j • (if x ∈ c j then 1/(c j).card else 0))` sum (over t) to `∑ j w j = 0`, affine independence of `t` (via `affineIndependent_iff_of_fintype` applied to the subtype `t`) forces every coordinate weight to be `0`: for all `x ∈ t`, `∑ j, w j • (if x ∈ c j then 1/(c j).card else 0) = 0`.
  have h_coord_zero : ∀ x ∈ t, ∑ j, w j • (if x ∈ c j then (1 / (c j).card : ℝ) else 0) = 0 := by
    have h_coord_zero : ∑ x ∈ t, (∑ j, w j • (if x ∈ c j then (1 / (c j).card : ℝ) else 0)) = 0 := by
      rw [ Finset.sum_comm ];
      simp +decide [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul, hw_sum_zero ];
      simp_all +decide [ Finset.inter_eq_right.mpr ( hsub _ ) ];
      exact Eq.trans ( Finset.sum_congr rfl fun _ _ => by rw [ mul_inv_cancel₀ ( Nat.cast_ne_zero.mpr <| ne_of_gt <| Finset.card_pos.mpr <| hne _ ) ] ; ring ) hw_sum_zero;
    rw [ affineIndependent_iff_of_fintype ] at ht;
    specialize ht ( fun x => ∑ j, w j • if x.val ∈ c j then 1 / ( c j |> Finset.card : ℝ ) else 0 ) ; simp_all +decide [ Finset.sum_ite ];
    convert ht _ _ using 1;
    · convert h_coord_zero using 1;
      conv_rhs => rw [ ← Finset.sum_attach ] ;
    · convert h_sum_zero using 1;
      conv_rhs => rw [ ← Finset.sum_attach ] ;
  -- Now downward induction: take `i₀ = max {i | w i ≠ 0}` (exists since some `w i ≠ 0`). For `j > i₀`, `w j = 0`, so the RHS sum over `Ioi i₀` vanishes, giving `w i₀ • (1/(c i₀).card) = 0`, hence `w i₀ = 0` (since `(c i₀).card > 0`), contradicting `w i₀ ≠ 0`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 ∧ ∀ j > i₀, w j = 0 := by
    exact ⟨ Finset.max' ( Finset.univ.filter fun i => w i ≠ 0 ) ⟨ hw_nonzero.choose, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, hw_nonzero.choose_spec ⟩ ⟩, Finset.mem_filter.mp ( Finset.max'_mem ( Finset.univ.filter fun i => w i ≠ 0 ) ⟨ hw_nonzero.choose, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, hw_nonzero.choose_spec ⟩ ⟩ ) |>.2, fun j hj => Classical.not_not.1 fun hj' => hj.not_ge ( Finset.le_max' _ _ <| by aesop ) ⟩;
  specialize h_coord_zero ( v i₀ ) ( hsub i₀ ( hv i₀ |>.1 ) );
  rw [ Finset.sum_eq_single i₀ ] at h_coord_zero <;> simp_all +decide [ Finset.sum_ite ];
  · exact absurd h_coord_zero ( Finset.Nonempty.ne_empty ( hne i₀ ) );
  · grind
```

In particular the faces of $`K'` are affinely independent (a chain in a complex is a
chain of subsets of its greatest member, which is a face of $`K`, hence affinely
independent). Also, _the centroid map is injective on the faces of $`K`_ (if
$`b(\sigma) = b(\tau)`, then this common point lies in
$`\operatorname{conv}(\sigma)\cap\operatorname{conv}(\tau) \subseteq \operatorname{conv}(\sigma\cap\tau)`; expressing the centroid of $`\sigma` — whose
$`\sigma`-barycentric weights are all $`1/|\sigma|`, in particular positive — as a
combination supported on $`\sigma \cap \tau` forces, by uniqueness of barycentric
coordinates, $`\sigma \subseteq \tau`; symmetrically $`\tau \subseteq \sigma`). Hence a
nonempty subset of a face of $`K'` is the centroid image of a nonempty subchain, so the
faces of $`K'` are downward closed.

```lean
/-
**Centroid is injective on the faces of a simplicial complex.**
If two faces have the same centroid, they are equal.  (The centroid of `σ` lies in the
relative interior of `conv σ`; being also in `conv τ = conv(σ ∩ τ)` via the complex gluing
forces, by uniqueness of barycentric coordinates, `σ ⊆ τ`, and symmetrically.)
-/
set_option maxHeartbeats 1600000 in
lemma centroid_injOn_faces (K : SimplicialComplex ℝ (Fin k → ℝ)) :
    Set.InjOn (fun σ => Finset.centroid ℝ σ id) K.faces := by
  intro σ hσ τ hτ h_eq;
  -- By the properties of the centroid, if `centroid ℝ σ id = centroid ℝ τ id`, then `σ` and `τ` must be the same face.
  have h_eq_faces : σ ⊆ τ ∧ τ ⊆ σ := by
    have h_subset : centroid ℝ σ id ∈ convexHull ℝ (σ ∩ τ : Set (Fin k → ℝ)) ∧ centroid ℝ τ id ∈ convexHull ℝ (σ ∩ τ : Set (Fin k → ℝ)) := by
      have h_subset : centroid ℝ σ id ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) ∧ centroid ℝ τ id ∈ convexHull ℝ (τ : Set (Fin k → ℝ)) := by
        grind +suggestions;
      have h_subset : convexHull ℝ (σ : Set (Fin k → ℝ)) ∩ convexHull ℝ (τ : Set (Fin k → ℝ)) = convexHull ℝ (σ ∩ τ : Set (Fin k → ℝ)) := by
        grind +suggestions;
      grind;
    have h_subset : ∀ {s t : Finset (Fin k → ℝ)}, s ∈ K.faces → t ⊆ s → centroid ℝ s id ∈ convexHull ℝ (t : Set (Fin k → ℝ)) → s ⊆ t := by
      intros s t hs ht h_subset
      have h_eq_weights : ∃ w : (Fin k → ℝ) → ℝ, (∑ x ∈ s, w x = 1) ∧ (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x • x = centroid ℝ s id) ∧ (∀ x ∈ s, x ∉ t → w x = 0) := by
        have h_eq_weights : ∃ w : (Fin k → ℝ) → ℝ, (∑ x ∈ t, w x = 1) ∧ (∀ x ∈ t, 0 ≤ w x) ∧ (∑ x ∈ t, w x • x = centroid ℝ s id) := by
          rw [ mem_convexHull_iff_exists_fintype ] at h_subset;
          obtain ⟨ ι, x, w, z, hw₁, hw₂, hw₃, hw₄ ⟩ := h_subset;
          refine' ⟨ fun x => ∑ i ∈ Finset.univ.filter ( fun i => z i = x ), w i, _, _, _ ⟩ <;> simp_all +decide [ Finset.sum_filter ];
          · rw [ ← hw₂, Finset.sum_comm ] ; aesop;
          · exact fun x hx => Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [ hw₁ i ] ;
          · simp +decide [ ← hw₄, Finset.sum_comm, Finset.sum_smul ];
            exact Finset.sum_congr rfl fun i hi => if_pos ( hw₃ i );
        obtain ⟨ w, hw₁, hw₂, hw₃ ⟩ := h_eq_weights; use fun x => if x ∈ t then w x else 0; simp_all +decide [ Finset.sum_ite ] ;
        simp_all +decide [ Finset.inter_eq_right.mpr ht ];
        grind;
      obtain ⟨ w, hw₁, hw₂, hw₃, hw₄ ⟩ := h_eq_weights;
      have h_eq_weights : ∀ x ∈ s, w x = 1 / s.card := by
        have h_eq_weights : AffineIndependent ℝ ((↑) : s → (Fin k → ℝ)) := by
          exact K.indep hs;
        have h_eq_weights : ∀ (v : (Fin k → ℝ) → ℝ), (∑ x ∈ s, v x = 0) → (∑ x ∈ s, v x • x = 0) → ∀ x ∈ s, v x = 0 := by
          rw [ affineIndependent_iff_of_fintype ] at h_eq_weights;
          intro v hv₁ hv₂ x hx; specialize h_eq_weights ( fun i => v i ) ; simp_all +decide [ Finset.sum_attach ] ;
          convert h_eq_weights _ x hx;
          convert hv₂ using 1;
          conv_rhs => rw [ ← Finset.sum_attach ] ;
        specialize h_eq_weights ( fun x => w x - 1 / s.card ) ; simp_all +decide [ sub_eq_iff_eq_add ];
        by_cases hs : s = ∅ <;> simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
        simp_all +decide [ sub_smul, Finset.sum_sub_distrib, centroid ];
      intro x hx; specialize hw₄ x hx; by_cases hx' : x ∈ t <;> simp_all +decide ;
    apply And.intro;
    · contrapose! h_subset;
      use σ, σ ∩ τ;
      simp_all +decide [ Finset.subset_iff ];
    · contrapose! h_subset;
      use τ, σ ∩ τ;
      simp_all +decide [ Finset.subset_iff ];
  exact subset_antisymm h_eq_faces.1 h_eq_faces.2
```

The gluing axiom for $`K'` rests on the following recovery principle.

# Lemma 8.3.0
%%%
number := false
%%%

*Lemma 8.3.0* (superlevel-set recovery)*.* _Let $`\mathrm{ch}` be a chain of
nonempty subsets of a finite set $`M`, with nonnegative weights $`\lambda(\sigma)`,
$`\sigma \in \mathrm{ch}`, and define $`a : M \to [0,\infty)` by
$`a(u) := \sum_{\sigma \in \mathrm{ch},\, \sigma \ni u} \lambda(\sigma)/|\sigma|`. Then
the positively weighted members of $`\mathrm{ch}` are recoverable from the function
$`a` alone:_
$$`\{\sigma \in \mathrm{ch} : \lambda(\sigma) > 0\} \;=\; \bigl\{\, \{u \in M : a(v) \le a(u)\} \;:\; v \in M,\ a(v) > 0 \,\bigr\}.`

_Proof._ Because $`\mathrm{ch}` is a chain, for each $`u` the collection
$`\mathrm{ch}(u) := \{\tau \in \mathrm{ch} : u \in \tau\}` is upward closed in
$`\mathrm{ch}`: if $`u \in \tau \subseteq \tau'` then $`u \in \tau'`.

($`\subseteq`) Let $`\sigma \in \mathrm{ch}` with $`\lambda(\sigma) > 0`, and pick
$`v \in \sigma` minimizing $`a` on $`\sigma`; then $`a(v) \ge \lambda(\sigma)/|\sigma| > 0`. We claim $`\sigma = \{u \in M : a(v) \le a(u)\}`. For $`u \in \sigma`:
$`a(u) \ge a(v)` by the choice of $`v`. For $`u \in M \smallsetminus \sigma`: every
$`\tau \in \mathrm{ch}(u)` is comparable with $`\sigma` and is not contained in $`\sigma`
(it contains $`u`), so $`\sigma \subseteq \tau` and hence $`v \in \tau`; thus
$`\mathrm{ch}(u) \subseteq \mathrm{ch}(v)`, and moreover $`\sigma \in \mathrm{ch}(v) \smallsetminus \mathrm{ch}(u)`, so
$$`a(v) - a(u) \;=\; \sum_{\tau \in \mathrm{ch}(v)\smallsetminus\mathrm{ch}(u)} \lambda(\tau)/|\tau| \;\ge\; \lambda(\sigma)/|\sigma| \;>\; 0,`

i.e. $`u` is not in the superlevel set.

($`\supseteq`) Let $`v \in M` with $`a(v) > 0`. Some positively weighted member contains
$`v`; let $`\sigma_0` be the smallest such (they are totally ordered). We claim
$`\{u \in M : a(v) \le a(u)\} = \sigma_0`. For $`u \in \sigma_0`: every positively
weighted $`\tau \ni v` contains $`\sigma_0` (comparability plus minimality), hence
contains $`u`; so every positively weighted term of $`a(v)` appears in $`a(u)` (and
zero-weight terms contribute nothing), giving $`a(u) \ge a(v)`. For
$`u \notin \sigma_0`: every positively weighted $`\tau \ni u` strictly contains
$`\sigma_0` (comparability; containment in $`\sigma_0` is impossible as $`u \notin \sigma_0`), hence contains $`v`; so, as before,
$`a(v) - a(u) \ge \lambda(\sigma_0)/|\sigma_0| > 0`. $`\blacksquare`


The Lean counterpart is `positiveSupport_eq_superlevel_image` below; it is
preceded by a run of helper lemmas (the greatest element of a chain, hull
bounds, superlevel recovery of a single face, weight extraction, and uniqueness
of affine coordinates):

```lean
/-
A nonempty finite `⊆`-chain has a greatest element.
-/
lemma chain_has_max (ch : Finset (Finset (Fin k → ℝ)))
    (hne : ch.Nonempty) (hc : IsChain (· ⊆ ·) (↑ch : Set (Finset (Fin k → ℝ)))) :
    ∃ M ∈ ch, ∀ σ ∈ ch, σ ⊆ M := by
  obtain ⟨M, hM⟩ : ∃ M ∈ ch, ∀ σ ∈ ch, M.card ≥ σ.card := by
    exact Finset.exists_max_image _ _ hne;
  use M;
  exact ⟨ hM.1, fun σ hσ => by have := hc.total hσ hM.1; cases this <;> [ tauto; exact Finset.eq_of_subset_of_card_le ‹_› ( by linarith [ hM.2 σ hσ ] ) ▸ Finset.Subset.refl _ ] ⟩
```

```lean
/-
The convex hull of the centroid-image of a chain whose members are all `⊆ M` is
contained in the convex hull of `M`.
-/
lemma centroid_image_subset_face_hull (ch : Finset (Finset (Fin k → ℝ)))
    (M : Finset (Fin k → ℝ)) (hM : ∀ σ ∈ ch, σ ⊆ M) (hne : ∀ σ ∈ ch, σ.Nonempty) :
    convexHull ℝ ((ch.image (fun σ => Finset.centroid ℝ σ id) : Finset _) : Set (Fin k → ℝ))
      ⊆ convexHull ℝ (M : Set (Fin k → ℝ)) := by
  refine' convexHull_min _ ( convex_convexHull ℝ M );
  -- The centroid of a nonempty subset is contained in its convex hull.
  have h_centroid_subset : ∀ σ ∈ ch, Finset.centroid ℝ σ id ∈ convexHull ℝ (σ : Set (Fin k → ℝ)) := by
    exact fun σ hσ => Finset.centroid_mem_convexHull (R := ℝ) σ (hne σ hσ);
  exact fun x hx => by rcases Finset.mem_image.mp hx with ⟨ σ, hσ, rfl ⟩ ; exact convexHull_mono ( Finset.coe_subset.mpr ( hM σ hσ ) ) ( h_centroid_subset σ hσ ) ;
```

```lean
/-
The partial sums `S j = ∑_{i ≥ j} λ i / (c i).card` of a strictly-positive weight
family are strictly decreasing in `j`.
-/
lemma chain_partialSum_strictAnti {m : ℕ}
    (c : Fin (m + 1) → Finset (Fin k → ℝ)) (hne : ∀ i, (c i).Nonempty)
    (lam : Fin (m + 1) → ℝ) (hlam : ∀ i, 0 < lam i) :
    StrictAnti (fun j : Fin (m + 1) => ∑ i ∈ Finset.Ici j, lam i / (c i).card) := by
  refine' fun i j hij => _;
  simp +zetaDelta at *;
  rw [ ← Finset.sum_sdiff ( Finset.Ici_subset_Ici.mpr hij.le ) ];
  exact lt_add_of_pos_left _ ( Finset.sum_pos ( fun x hx => div_pos ( hlam x ) ( Nat.cast_pos.mpr ( Finset.card_pos.mpr ( hne x ) ) ) ) ⟨ i, by aesop ⟩ )
```

```lean
/-
**Superlevel recovery.** For a monotone chain `c` of nonempty faces with strictly
positive weights `λ`, the coordinate function `a v = ∑_i [v ∈ c i] λ i / (c i).card` recovers
the chain: `a v ≥ S j ↔ v ∈ c j`, where `S j = ∑_{i ≥ j} λ i / (c i).card`.
-/
lemma chain_coord_superlevel {m : ℕ}
    (c : Fin (m + 1) → Finset (Fin k → ℝ)) (hmono : Monotone c) (hne : ∀ i, (c i).Nonempty)
    (lam : Fin (m + 1) → ℝ) (hlam : ∀ i, 0 < lam i)
    (j : Fin (m + 1)) (v : Fin k → ℝ) :
    ((∑ i, (if v ∈ c i then lam i / (c i).card else 0))
       ≥ ∑ i ∈ Finset.Ici j, lam i / (c i).card) ↔ v ∈ c j := by
  constructor;
  · intro hv
    by_contra h_contra
    have h_not_in_cj : ∀ i ≤ j, v ∉ c i := by
      exact fun i hi => fun hi' => h_contra <| hmono hi hi';
    have h_sum_le : ∑ i, (if v ∈ c i then lam i / (c i).card else 0) ≤ ∑ i ∈ Finset.Ioi j, lam i / (c i).card := by
      rw [ ← Finset.sum_filter ];
      exact Finset.sum_le_sum_of_subset_of_nonneg ( fun i hi => Finset.mem_Ioi.mpr <| lt_of_not_ge fun hi' => h_not_in_cj i hi' <| by aesop ) fun _ _ _ => div_nonneg ( le_of_lt ( hlam _ ) ) ( Nat.cast_nonneg _ );
    rw [ Finset.Ici_eq_cons_Ioi, Finset.sum_cons ] at hv;
    linarith [ div_pos ( hlam j ) ( Nat.cast_pos.mpr ( Finset.card_pos.mpr ( hne j ) ) ) ];
  · intro hv;
    rw [ ← Finset.sum_filter ];
    exact Finset.sum_le_sum_of_subset_of_nonneg ( fun i hi => by aesop ) fun _ _ _ => div_nonneg ( le_of_lt ( hlam _ ) ) ( Nat.cast_nonneg _ )
```

```lean
/-
Extract index-indexed convex weights from membership in the convex hull of an injective
image.
-/
lemma exists_weights_of_mem_convexHull_image {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → (Fin k → ℝ)) (hinj : Set.InjOn f s)
    (x : Fin k → ℝ)
    (hx : x ∈ convexHull ℝ ((s.image f : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))) :
    ∃ w : α → ℝ, (∀ a ∈ s, 0 ≤ w a) ∧ (∑ a ∈ s, w a = 1) ∧ x = ∑ a ∈ s, w a • f a := by
  simp +zetaDelta at *;
  rw [ mem_convexHull_iff_exists_fintype ] at hx;
  obtain ⟨ ι, _, w, z, hw, hw', hz, rfl ⟩ := hx;
  choose g hg using hz;
  refine' ⟨ fun a => ∑ i ∈ Finset.univ.filter ( fun i => g i = a ), w i, _, _, _ ⟩ <;> simp_all +decide [ Finset.sum_filter ];
  · exact fun a ha => Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [ hw i ] ;
  · rw [ ← hw', Finset.sum_comm ] ; aesop;
  · simp +decide [ Finset.sum_comm, Finset.sum_smul, hg ]
```

```lean
/-
A convex combination of points of a finite set `F` lies in `convexHull ℝ F`.
-/
lemma sum_smul_mem_convexHull {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → (Fin k → ℝ)) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1)
    (F : Set (Fin k → ℝ)) (hF : ∀ a ∈ s, g a ∈ F) :
    (∑ a ∈ s, w a • g a) ∈ convexHull ℝ F := by
  by_contra h_contra;
  refine' h_contra ( mem_convexHull_iff.mpr _ );
  intro t ht ht_convex; exact ht_convex.sum_mem ( fun i hi => hw i hi ) ( by aesop ) ( by aesop ) ;
```

```lean
/-
**Uniqueness of affine coordinates.** Over an affinely independent finite set `M`, two
weightings with equal total mass and equal weighted sum agree on `M`.
-/
lemma affineIndep_coord_unique (M : Finset (Fin k → ℝ))
    (hM : AffineIndependent ℝ ((↑) : M → (Fin k → ℝ)))
    (w w' : (Fin k → ℝ) → ℝ)
    (hsum : ∑ v ∈ M, w v = ∑ v ∈ M, w' v)
    (hcomb : ∑ v ∈ M, w v • v = ∑ v ∈ M, w' v • v) :
    ∀ v ∈ M, w v = w' v := by
  contrapose! hM; simp_all +decide [ Finset.sum_comm, Finset.mul_sum _ _ _, Finset.sum_mul, Finset.sum_sub_distrib, sub_eq_zero ] ;
  rw [ affineIndependent_iff_of_fintype ];
  simp_all +decide [ Finset.weightedVSub_apply, sub_eq_zero ];
  refine' ⟨ fun i => w i - w' i, _, _, _ ⟩ <;> simp_all +decide [ Finset.sum_sub_distrib, sub_eq_zero ];
  · convert hsum using 1; all_goals conv_rhs => rw [ ← Finset.sum_attach ] ;
  · convert sub_eq_zero.mpr hcomb using 1;
    simp +decide [ sub_smul, Finset.sum_sub_distrib ];
    refine' congr_arg₂ _ ( Finset.sum_bij ( fun x _ => x ) _ _ _ _ ) ( Finset.sum_bij ( fun x _ => x ) _ _ _ _ ) <;> aesop
```

```lean
/-
**Positive-support chain is an `a`-determined superlevel family.**
For a `⊆`-chain `ch` of nonempty subsets of `M` with nonnegative weights `lam`, the
coordinate function `a v = ∑_{σ} lam σ · [v∈σ]/σ.card` recovers the positive-weight faces:
they are exactly the superlevel sets `{u ∈ M | a v ≤ a u}` for `v ∈ M` with `a v > 0`.
Hence the positive-support chain depends only on `a`.
-/
lemma positiveSupport_eq_superlevel_image
    (M : Finset (Fin k → ℝ)) (ch : Finset (Finset (Fin k → ℝ)))
    (hsub : ∀ σ ∈ ch, σ ⊆ M) (hchain : IsChain (· ⊆ ·) (↑ch : Set (Finset (Fin k → ℝ))))
    (hne : ∀ σ ∈ ch, σ.Nonempty)
    (lam : Finset (Fin k → ℝ) → ℝ) (hlam : ∀ σ ∈ ch, 0 ≤ lam σ)
    (a : (Fin k → ℝ) → ℝ)
    (ha : ∀ v, a v = ∑ σ ∈ ch, lam σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0)) :
    ch.filter (fun σ => 0 < lam σ)
      = (M.filter (fun v => 0 < a v)).image (fun v => M.filter (fun u => a v ≤ a u)) := by
  ext σ; simp [ha];
  constructor;
  · intro hσ
    obtain ⟨v0, hv0⟩ : ∃ v0 ∈ σ, ∀ v ∈ σ, a v0 ≤ a v := by
      exact Finset.exists_min_image _ _ ( hne σ hσ.1 );
    refine' ⟨ v0, _, _ ⟩;
    · refine' ⟨ hsub σ hσ.1 hv0.1, _ ⟩;
      refine' lt_of_lt_of_le _ ( Finset.single_le_sum ( fun x _ => _ ) hσ.1 ) <;> aesop;
    · ext u; simp [hv0];
      constructor <;> intro hu <;> simp_all +decide [ Finset.sum_ite ];
      · contrapose! hu;
        intro huM
        have h_chain : ∀ τ ∈ ch, u ∈ τ → σ ⊆ τ := by
          intros τ hτ huτ; exact (by
          exact hchain.total hσ.1 hτ |> Or.rec ( fun h => h ) fun h => False.elim <| hu <| h huτ);
        rw [ ← Finset.sum_sdiff ( show Finset.filter ( fun x => u ∈ x ) ch ⊆ Finset.filter ( fun x => v0 ∈ x ) ch from fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hx |>.1, h_chain x ( Finset.mem_filter.mp hx |>.1 ) ( Finset.mem_filter.mp hx |>.2 ) hv0.1 ⟩ ) ];
        refine' lt_add_of_pos_left _ _;
        refine' lt_of_lt_of_le _ ( Finset.single_le_sum ( fun x _ => mul_nonneg ( hlam x ( by aesop ) ) ( inv_nonneg.mpr ( Nat.cast_nonneg _ ) ) ) ( show σ ∈ _ from _ ) ) <;> aesop;
      · exact hsub σ hσ.1 hu;
  · rintro ⟨ v, ⟨ hv₁, hv₂ ⟩, rfl ⟩;
    -- Let `σ` be the smallest element of `P v`.
    obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ ∈ ch, v ∈ σ ∧ 0 < lam σ ∧ ∀ τ ∈ ch, v ∈ τ → 0 < lam τ → σ ⊆ τ := by
      obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ ∈ ch, v ∈ σ ∧ 0 < lam σ := by
        contrapose! hv₂; simp_all +decide [ Finset.sum_ite ] ;
        exact Finset.sum_nonpos fun x hx => mul_nonpos_of_nonpos_of_nonneg ( hv₂ x ( Finset.mem_filter.mp hx |>.1 ) ( Finset.mem_filter.mp hx |>.2 ) ) ( inv_nonneg.mpr ( Nat.cast_nonneg _ ) );
      have h_finite : Set.Finite {τ ∈ ch | v ∈ τ ∧ 0 < lam τ} := by
        exact Set.Finite.subset ( Finset.finite_toSet ch ) fun x hx => hx.1;
      have := h_finite.toFinset.exists_minimal;
      obtain ⟨ σ, hσ ⟩ := this ⟨ σ, by aesop ⟩;
      use σ;
      simp_all +decide [ Minimal ];
      intro τ hτ₁ hτ₂ hτ₃; cases hchain.total hσ.1.1 hτ₁ <;> simp_all +decide [ Finset.subset_iff ] ;
    -- By definition of $P$, we know that $P v = \{ \tau \in ch \mid v \in \tau \land 0 < lam \tau \}$.
    have hPv : ∀ u ∈ M, (∑ x ∈ ch, if v ∈ x then lam x * (↑(#x))⁻¹ else 0) ≤ (∑ x ∈ ch, if u ∈ x then lam x * (↑(#x))⁻¹ else 0) ↔ ∀ τ ∈ ch, v ∈ τ → 0 < lam τ → u ∈ τ := by
      intro u hu; constructor <;> intro h <;> contrapose! h;
      · refine' Finset.sum_lt_sum _ _;
        · intro τ hτ; split_ifs <;> norm_num ;
          · obtain ⟨ ρ, hρ₁, hρ₂, hρ₃, hρ₄ ⟩ := h; have := hchain.total hτ hρ₁; simp_all +decide [ Finset.subset_iff ] ;
            grind;
          · exact mul_nonneg ( hlam τ hτ ) ( inv_nonneg.2 ( Nat.cast_nonneg _ ) );
        · obtain ⟨ τ, hτ₁, hτ₂, hτ₃, hτ₄ ⟩ := h; use τ; aesop;
      · contrapose! h;
        refine' Finset.sum_le_sum fun τ hτ => _;
        split_ifs <;> norm_num;
        · exact mul_nonpos_of_nonpos_of_nonneg ( le_of_not_gt fun h' => by have := h τ hτ ‹_› h'; contradiction ) ( inv_nonneg.mpr ( Nat.cast_nonneg _ ) );
        · exact mul_nonneg ( hlam τ hτ ) ( inv_nonneg.2 ( Nat.cast_nonneg _ ) );
    -- By definition of $P$, we know that $P v = \{ \tau \in ch \mid v \in \tau \land 0 < lam \tau \}$, so $\sigma = \{ u \in M \mid a v \leq a u \}$.
    have hσ_eq : σ = Finset.filter (fun u => (∑ x ∈ ch, if v ∈ x then lam x * (↑(#x))⁻¹ else 0) ≤ ∑ x ∈ ch, if u ∈ x then lam x * (↑(#x))⁻¹ else 0) M := by
      grind;
    exact ⟨ hσ_eq ▸ hσ₁, hσ_eq ▸ hσ₂.2.1 ⟩
```

# Lemma 8.3
%%%
number := false
%%%

*Lemma 8.3* (gluing for $`K'`)*.* _For two nonempty chains $`\mathrm{ch}_1, \mathrm{ch}_2` of faces of $`K`, with $`s_i := \{b(\sigma) : \sigma \in \mathrm{ch}_i\}`,_
$$`\operatorname{conv}(s_1) \cap \operatorname{conv}(s_2) \subseteq \operatorname{conv}(s_1 \cap s_2).`

_Proof._ Let $`x` be in the intersection, and let $`M_i := \max \mathrm{ch}_i` (a
finite chain has a greatest element). Since every member of $`\mathrm{ch}_i` is
$`\subseteq M_i`, all centroids of $`\mathrm{ch}_i` lie in $`\operatorname{conv}(M_i)`,
so $`x \in \operatorname{conv}(M_1) \cap \operatorname{conv}(M_2) \subseteq \operatorname{conv}(M_1 \cap M_2)` (gluing in $`K`). Write $`x` with weights
$`w_i \ge 0` (summing to 1) on the centroids of $`\mathrm{ch}_i`, and expand into
coordinates on the vertex set $`M_i`: the coefficient of the vertex $`u \in M_i` is
$$`a_i(u) \;=\; \sum_{\sigma \in \mathrm{ch}_i,\; u \in \sigma} w_i(\sigma)/|\sigma|.`

By uniqueness of affine coordinates on the affinely independent $`M_i`, and since $`x`
also has a representation supported on $`M_1 \cap M_2`, we get: $`a_1 = a_2` on
$`M_1 \cap M_2`, and $`a_i = 0` on $`M_i \smallsetminus (M_1 \cap M_2)`. Write $`a` for
the common function.

Now apply Lemma 8.3.0 to each chain. For $`v` with $`a(v) > 0` we have
$`v \in M_1 \cap M_2` (as $`a` vanishes elsewhere), and the two superlevel sets
$`\{u \in M_i : a(v) \le a(u)\}`, $`i = 1, 2`, coincide: any $`u` with
$`a(u) \ge a(v) > 0` lies in $`M_1 \cap M_2`, so both sets equal
$`\{u \in M_1 \cap M_2 : a(v) \le a(u)\}`. Hence the two recovered collections
coincide:
$$`\{\sigma \in \mathrm{ch}_1 : w_1(\sigma) > 0\} \;=\; \{\sigma \in \mathrm{ch}_2 : w_2(\sigma) > 0\}.`

In particular, every centroid $`b(\sigma)` with $`w_1(\sigma) > 0` is also the centroid
of a member of $`\mathrm{ch}_2`, i.e. lies in $`s_1 \cap s_2`. Dropping the zero-weight
terms,
$$`x \;=\; \sum_{\sigma \in \mathrm{ch}_1,\; w_1(\sigma) > 0} w_1(\sigma)\, b(\sigma) \;\in\; \operatorname{conv}(s_1 \cap s_2). \qquad \blacksquare`

```lean
/-- Expand a weighted sum of centroids of faces `⊆ M` into `M`-coordinates. -/
lemma chain_centroid_expand (M : Finset (Fin k → ℝ)) (ch : Finset (Finset (Fin k → ℝ)))
    (hsub : ∀ σ ∈ ch, σ ⊆ M) (hne : ∀ σ ∈ ch, σ.Nonempty) (w : Finset (Fin k → ℝ) → ℝ) :
    ∑ σ ∈ ch, w σ • Finset.centroid ℝ σ id
      = ∑ v ∈ M, (∑ σ ∈ ch, w σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0)) • v := by
  have step1 : ∀ σ ∈ ch, w σ • Finset.centroid ℝ σ id
      = ∑ v ∈ M, (w σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0)) • v := by
    intro σ hσ
    rw [centroid_eq_indicator_sum σ M (hsub σ hσ) (hne σ hσ), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [smul_smul]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.sum_smul]
```

```lean
/-- The total `M`-coordinate mass of a weighted sum of centroids equals the total weight. -/
lemma chain_coord_sum (M : Finset (Fin k → ℝ)) (ch : Finset (Finset (Fin k → ℝ)))
    (hsub : ∀ σ ∈ ch, σ ⊆ M) (hne : ∀ σ ∈ ch, σ.Nonempty) (w : Finset (Fin k → ℝ) → ℝ) :
    ∑ v ∈ M, (∑ σ ∈ ch, w σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0)) = ∑ σ ∈ ch, w σ := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [← Finset.mul_sum]
  have hcard : (σ.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (hne σ hσ)).ne'
  have hone : ∑ v ∈ M, (if v ∈ σ then (1 / σ.card : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub σ hσ), Finset.sum_const,
      nsmul_eq_mul]
    field_simp
  rw [hone, mul_one]
```

```lean
/-- A point of `conv(ch.image b)` for a nonempty chain `ch ⊆ K.faces` lies in
`conv ↑M` for the (greatest) face `M = max ch`, with every member `⊆ M`. -/
lemma bary_mem_face_hull (K : SimplicialComplex ℝ (Fin k → ℝ))
    (ch : Finset (Finset (Fin k → ℝ)))
    (hch : (↑ch : Set (Finset (Fin k → ℝ))) ⊆ K.faces)
    (hc : IsChain (· ⊆ ·) (↑ch : Set (Finset (Fin k → ℝ))))
    (hchne : ch.Nonempty)
    (x : Fin k → ℝ)
    (hx : x ∈ convexHull ℝ ((ch.image (fun σ => Finset.centroid ℝ σ id) : Finset _) :
            Set (Fin k → ℝ))) :
    ∃ M ∈ K.faces, (∀ σ ∈ ch, σ ⊆ M) ∧ x ∈ convexHull ℝ (M : Set (Fin k → ℝ)) := by
  obtain ⟨M, hMch, hMmax⟩ := chain_has_max ch hchne hc
  refine ⟨M, hch hMch, hMmax, ?_⟩
  exact centroid_image_subset_face_hull ch M hMmax
    (fun σ hσ => K.nonempty_of_mem_faces (hch hσ)) hx
```

```lean
/-
**Gluing condition for the barycentric subdivision.**
For two chains `ch1`, `ch2` of faces of `K`, the convex hulls of their centroid-images meet
only in the convex hull of the common centroids.  This is the key `ofErase` intersection
hypothesis making the barycentric subdivision a genuine simplicial complex.
-/
set_option maxHeartbeats 1600000 in
lemma bary_glue (K : SimplicialComplex ℝ (Fin k → ℝ))
    (ch1 ch2 : Finset (Finset (Fin k → ℝ)))
    (h1 : (↑ch1 : Set (Finset (Fin k → ℝ))) ⊆ K.faces)
    (hc1 : IsChain (· ⊆ ·) (↑ch1 : Set (Finset (Fin k → ℝ))))
    (h2 : (↑ch2 : Set (Finset (Fin k → ℝ))) ⊆ K.faces)
    (hc2 : IsChain (· ⊆ ·) (↑ch2 : Set (Finset (Fin k → ℝ)))) :
    convexHull ℝ ((ch1.image (fun σ => Finset.centroid ℝ σ id) : Finset _) : Set (Fin k → ℝ))
        ∩ convexHull ℝ ((ch2.image (fun σ => Finset.centroid ℝ σ id) : Finset _) : Set (Fin k → ℝ))
      ⊆ convexHull ℝ (((ch1.image (fun σ => Finset.centroid ℝ σ id))
            ∩ (ch2.image (fun σ => Finset.centroid ℝ σ id)) : Finset _) : Set (Fin k → ℝ)) := by
  by_cases h1 : ch1.Nonempty <;> by_cases h2 : ch2.Nonempty <;> simp_all +decide [ Finset.image_eq_empty ];
  intro x hx; simp_all +decide [ Set.subset_def ] ;
  -- By `bary_mem_face_hull`, we get `M1 ∈ K.faces`, `∀σ∈ch1, σ⊆M1`, `x ∈ conv ↑M1`, and similarly `M2` for `ch2`.
  obtain ⟨M1, hM1, hM1_sub⟩ : ∃ M1 ∈ K.faces, (∀ σ ∈ ch1, σ ⊆ M1) ∧ x ∈ convexHull ℝ (M1 : Set (Fin k → ℝ)) := by
    apply bary_mem_face_hull K ch1 ‹_› hc1 h1 x;
    aesop
  obtain ⟨M2, hM2, hM2_sub⟩ : ∃ M2 ∈ K.faces, (∀ σ ∈ ch2, σ ⊆ M2) ∧ x ∈ convexHull ℝ (M2 : Set (Fin k → ℝ)) := by
    apply bary_mem_face_hull K ch2 (by
    assumption) (by
    assumption) (by
    assumption) x (by
    aesop);
  obtain ⟨c, hc⟩ : ∃ c : (Fin k → ℝ) → ℝ, (∀ v ∈ M1 ∩ M2, 0 ≤ c v) ∧ (∑ v ∈ M1 ∩ M2, c v = 1) ∧ x = ∑ v ∈ M1 ∩ M2, c v • v := by
    have h_convex_hull : x ∈ convexHull ℝ (M1 ∩ M2 : Set (Fin k → ℝ)) := by
      have h_convex_hull : convexHull ℝ (M1 : Set (Fin k → ℝ)) ∩ convexHull ℝ (M2 : Set (Fin k → ℝ)) = convexHull ℝ (M1 ∩ M2 : Set (Fin k → ℝ)) := by
        convert K.convexHull_inter_convexHull hM1 hM2 using 1;
      exact h_convex_hull ▸ ⟨ hM1_sub.2, hM2_sub.2 ⟩;
    convert exists_weights_of_mem_convexHull_image ( M1 ∩ M2 ) ( fun v => v ) _ x _ using 1;
    · exact fun x hx y hy hxy => hxy;
    · aesop;
  -- By `exists_weights_of_mem_convexHull_image`, we get weights `w1` and `w2` for `ch1` and `ch2` respectively.
  obtain ⟨w1, hw1⟩ : ∃ w1 : Finset (Fin k → ℝ) → ℝ, (∀ σ ∈ ch1, 0 ≤ w1 σ) ∧ (∑ σ ∈ ch1, w1 σ = 1) ∧ x = ∑ σ ∈ ch1, w1 σ • Finset.centroid ℝ σ id := by
    have := exists_weights_of_mem_convexHull_image ch1 ( fun σ => Finset.centroid ℝ σ id ) ?_ x ?_;
    · exact this;
    · exact centroid_injOn_faces K |>.mono ‹_›;
    · aesop
  obtain ⟨w2, hw2⟩ : ∃ w2 : Finset (Fin k → ℝ) → ℝ, (∀ σ ∈ ch2, 0 ≤ w2 σ) ∧ (∑ σ ∈ ch2, w2 σ = 1) ∧ x = ∑ σ ∈ ch2, w2 σ • Finset.centroid ℝ σ id := by
    convert exists_weights_of_mem_convexHull_image ch2 ( fun σ => Finset.centroid ℝ σ id ) _ x _ using 1;
    · exact centroid_injOn_faces K |>.mono ‹_›;
    · simpa using hx.2;
  -- By `chain_centroid_expand`, we have `x = ∑_{v∈M1} a1 v • v` and `x = ∑_{v∈M2} a2 v • v`.
  set a1 : (Fin k → ℝ) → ℝ := fun v => ∑ σ ∈ ch1, w1 σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0)
  set a2 : (Fin k → ℝ) → ℝ := fun v => ∑ σ ∈ ch2, w2 σ * (if v ∈ σ then (1 / σ.card : ℝ) else 0);
  -- By `affineIndep_coord_unique`, we have `a1 v = c v` for `v ∈ M1 ∩ M2` and `a1 v = 0` for `v ∈ M1 \ M2`.
  have ha1 : ∀ v ∈ M1, a1 v = if v ∈ M1 ∩ M2 then c v else 0 := by
    have ha1 : ∑ v ∈ M1, a1 v • v = ∑ v ∈ M1, (if v ∈ M1 ∩ M2 then c v else 0) • v := by
      have ha1 : ∑ v ∈ M1, a1 v • v = x := by
        rw [ hw1.2.2, chain_centroid_expand ];
        · exact hM1_sub.1;
        · exact fun σ hσ => K.nonempty_of_mem_faces ( by solve_by_elim );
      simp_all +decide [ Finset.sum_ite ];
    have ha1_sum : ∑ v ∈ M1, a1 v = 1 := by
      convert chain_coord_sum M1 ch1 hM1_sub.1 ( fun σ hσ => K.nonempty_of_mem_faces ( ‹∀ x ∈ ch1, x ∈ K.faces› σ hσ ) ) w1 using 1;
      linarith;
    have := affineIndep_coord_unique M1 ( K.indep hM1 ) a1 ( fun v => if v ∈ M1 ∩ M2 then c v else 0 ) ?_ ?_ <;> simp_all +decide [ Finset.sum_ite ]
  have ha2 : ∀ v ∈ M2, a2 v = if v ∈ M1 ∩ M2 then c v else 0 := by
    have ha2 : ∑ v ∈ M2, a2 v • v = ∑ v ∈ M2, (if v ∈ M1 ∩ M2 then c v else 0) • v := by
      have ha2 : ∑ v ∈ M2, a2 v • v = x := by
        rw [ hw2.2.2, chain_centroid_expand ];
        · exact hM2_sub.1;
        · exact fun σ hσ => K.nonempty_of_mem_faces ( by solve_by_elim );
      rw [ha2, hc.right.right];
      simp +decide [ Finset.sum_ite, Finset.filter_mem_eq_inter ];
      refine' Finset.sum_bij ( fun v hv => v ) _ _ _ _ <;> simp +contextual [ Finset.mem_inter ];
    have ha2_sum : ∑ v ∈ M2, a2 v = ∑ v ∈ M2, (if v ∈ M1 ∩ M2 then c v else 0) := by
      convert hw2.2.1 using 1;
      · convert chain_coord_sum M2 ch2 hM2_sub.1 (fun σ hσ => K.nonempty_of_mem_faces (by tauto)) w2 using 1;
      · rw [ ← hc.2.1, ← Finset.sum_filter ];
        refine' Finset.sum_subset _ _ <;> simp +contextual [ Finset.subset_iff ];
    apply affineIndep_coord_unique M2 (K.indep hM2) a2 (fun v => if v ∈ M1 ∩ M2 then c v else 0) ha2_sum ha2;
  -- By `positiveSupport_eq_superlevel_image`, we have `ch1.filter (0 < w1 ·) = (M1.filter (0 < a1 ·)).image (fun v => M1.filter (a1 v ≤ a1 ·))` and similarly for `ch2`.
  have hch1p : ch1.filter (fun σ => 0 < w1 σ) = (M1.filter (fun v => 0 < a1 v)).image (fun v => M1.filter (fun u => a1 v ≤ a1 u)) := by
    apply positiveSupport_eq_superlevel_image M1 ch1 hM1_sub.left hc1 (fun σ hσ => Finset.nonempty_of_ne_empty (by
    exact Finset.Nonempty.ne_empty ( K.nonempty_of_mem_faces ( by solve_by_elim ) ))) w1 (fun σ hσ => hw1.left σ hσ) a1 (fun v => rfl)
  have hch2p : ch2.filter (fun σ => 0 < w2 σ) = (M2.filter (fun v => 0 < a2 v)).image (fun v => M2.filter (fun u => a2 v ≤ a2 u)) := by
    apply positiveSupport_eq_superlevel_image M2 ch2 hM2_sub.left hc2 (fun σ hσ => Finset.nonempty_of_ne_empty (by
    exact Finset.Nonempty.ne_empty ( K.nonempty_of_mem_faces ( by solve_by_elim ) ))) w2 (fun σ hσ => hw2.left σ hσ) a2 (fun v => rfl);
  -- Since `a1 = a2` on `M1 ∩ M2`, the images of the superlevel sets are equal.
  have h_image_eq : (M1.filter (fun v => 0 < a1 v)).image (fun v => M1.filter (fun u => a1 v ≤ a1 u)) = (M2.filter (fun v => 0 < a2 v)).image (fun v => M2.filter (fun u => a2 v ≤ a2 u)) := by
    ext; simp [ha1, ha2];
    constructor <;> rintro ⟨ v, hv, rfl ⟩;
    ·
      have hvM1M2 : v ∈ M1 ∩ M2 := by
        grind;
      use v;
      refine' ⟨ ⟨ Finset.mem_of_mem_inter_right hvM1M2, _ ⟩, _ ⟩; all_goals grind +splitImp
    ·
      have hvM1M2 : v ∈ M1 ∩ M2 := by
        grind;
      use v;
      refine' ⟨ ⟨ Finset.mem_of_mem_inter_left hvM1M2, _ ⟩, _ ⟩; all_goals grind +splitImp
  -- Since `ch1.filter (0 < w1 ·) = ch2.filter (0 < w2 ·)`, we have `x = ∑_{σ∈ch1} w1 σ • b σ = ∑_{σ∈C} w1 σ • b σ` where `C = ch1.filter (0 < w1 ·)`.
  have hx_eq : x = ∑ σ ∈ ch1.filter (fun σ => 0 < w1 σ), w1 σ • Finset.centroid ℝ σ id := by
    rw [ hw1.2.2, Finset.sum_filter_of_ne ];
    exact fun σ hσ hσ' => lt_of_le_of_ne ( hw1.1 σ hσ ) ( Ne.symm <| by aesop_cat );
  refine' hx_eq ▸ sum_smul_mem_convexHull _ _ _ _ _ _ _;
  · exact fun σ hσ => hw1.1 σ <| Finset.mem_filter.mp hσ |>.1;
  · rw [ ← hw1.2.1, Finset.sum_filter_of_ne ];
    exact fun σ hσ hσ' => lt_of_le_of_ne ( hw1.1 σ hσ ) ( Ne.symm hσ' );
  · grind
```


With affine independence (Lemma 8.2), downward closure, and gluing (Lemma 8.3)
in hand, the barycentric subdivision is a simplicial complex:

```lean
/-- The faces of the **barycentric subdivision** of `K`: centroid-images of nonempty
`⊆`-chains of faces of `K`. -/
def baryFaces (K : SimplicialComplex ℝ (Fin k → ℝ)) :
    Set (Finset (Fin k → ℝ)) :=
  { s | ∃ ch : Finset (Finset (Fin k → ℝ)),
      (↑ch : Set (Finset (Fin k → ℝ))) ⊆ K.faces ∧
      IsChain (· ⊆ ·) (↑ch : Set (Finset (Fin k → ℝ))) ∧ ch.Nonempty ∧
      s = ch.image (fun σ => Finset.centroid ℝ σ id) }
```

```lean
set_option maxHeartbeats 1600000 in
/-- Every barycentric face is affinely independent (its vertices are the centroids of a
strict chain of faces of `K`). -/
lemma baryFaces_indep (K : SimplicialComplex ℝ (Fin k → ℝ))
    {s : Finset (Fin k → ℝ)} (hs : s ∈ baryFaces K) :
    AffineIndependent ℝ ((↑) : s → (Fin k → ℝ)) := by
  obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs;
  -- By `chain_has_max ch ch.Nonempty hc`, get `M ∈ ch` with `∀ σ ∈ ch, σ ⊆ M`.
  obtain ⟨M, hM₁, hM₂⟩ : ∃ M ∈ ch, ∀ σ ∈ ch, σ ⊆ M := chain_has_max ch hch₃ hch₂;
  obtain ⟨c, hc⟩ : ∃ c : Fin (ch.card) → Finset (Fin k → ℝ), StrictMono c ∧ (∀ i, c i ∈ ch) ∧ (∀ σ ∈ ch, ∃ i, c i = σ) := by
    have h_sorted : ∃ c : Fin ch.card → Finset (Fin k → ℝ), StrictMono c ∧ (∀ i, c i ∈ ch) := by
      have h_sorted : ∃ c : Fin ch.card → Finset (Fin k → ℝ), StrictMono c ∧ ∀ i, c i ∈ ch := by
        have h_card : ch.card = Finset.card (Finset.image (fun σ => Finset.card σ) ch) := by
          rw [ Finset.card_image_of_injOn ];
          intros σ hσ τ hτ h_eq;
          cases hch₂.total hσ hτ <;> simp_all +decide [ Finset.card_le_card ];
          · exact Finset.eq_of_subset_of_card_le ‹_› ( by linarith );
          · exact Finset.eq_of_subset_of_card_le ‹_› ( by linarith ) ▸ rfl
        have h_sorted : ∃ c : Fin ch.card → ℕ, StrictMono c ∧ ∀ i, c i ∈ Finset.image (fun σ => Finset.card σ) ch := by
          exact ⟨ fun i => Finset.orderEmbOfFin _ ( by aesop ) i, by aesop_cat, fun i => Finset.orderEmbOfFin_mem _ ( by aesop ) _ ⟩;
        obtain ⟨ c, hc₁, hc₂ ⟩ := h_sorted;
        choose f hf using fun i => Finset.mem_image.mp ( hc₂ i );
        use f;
        refine' ⟨ fun i j hij => _, fun i => hf i |>.1 ⟩;
        have h_subset : f i ⊆ f j := by
          have := hch₂.total ( hf i |>.1 ) ( hf j |>.1 );
          exact this.resolve_right fun h => by have := Finset.card_le_card h; linarith [ hf i, hf j, hc₁ hij ] ;
        exact lt_of_le_of_ne h_subset fun h => hij.ne <| hc₁.injective <| by have := hf i; have := hf j; aesop;
      exact h_sorted;
    obtain ⟨ c, hc₁, hc₂ ⟩ := h_sorted;
    have h_sorted : Finset.image c Finset.univ = ch := by
      exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun i _ => hc₂ i ) ( by rw [ Finset.card_image_of_injective _ hc₁.injective, Finset.card_fin ] );
    exact ⟨ c, hc₁, hc₂, fun σ hσ => by rw [ ← h_sorted ] at hσ; exact Finset.mem_image.mp hσ |> Exists.imp fun i => And.right ⟩;
  have h_affine_indep : AffineIndependent ℝ (fun i : Fin (ch.card) => Finset.centroid ℝ (c i) id) := by
    have hM_affine_indep : AffineIndependent ℝ ((↑) : M → (Fin k → ℝ)) := by
      exact K.indep ( hch₁ hM₁ );
    convert affineIndependent_centroid_chain M hM_affine_indep ( fun i => c ⟨ i, _ ⟩ ) _ _ _ using 1;
    rotate_left;
    rotate_left;
    exact #ch - 1;
    exact Nat.lt_of_lt_of_le i.2 ( Nat.succ_le_of_lt ( Nat.sub_lt ( Finset.card_pos.mpr hch₃ ) zero_lt_one ) );
    · exact fun i => hM₂ _ ( hc.2.1 _ );
    · exact fun i => K.nonempty_of_mem_faces ( hch₁ ( hc.2.1 _ ) );
    · exact fun i j hij => hc.1 ( by simpa using hij );
    · rw [ Nat.sub_add_cancel ( Finset.card_pos.mpr hch₃ ) ];
    · congr! 1;
      congr! 2;
      grind;
  convert h_affine_indep.comp_embedding ( show Function.Embedding ( ch.image ( fun σ => Finset.centroid ℝ σ id ) ) ( Fin #ch ) from ?_ ) using 1;
  swap;
  refine' ⟨ fun x => Classical.choose ( show ∃ i, centroid ℝ ( c i ) id = x from _ ), fun x y hxy => _ ⟩;
  grind +locals;
  grind +qlia;
  ext x; have := Classical.choose_spec ( show ∃ i, centroid ℝ ( c i ) id = x from by
                                          grind ) ; aesop;
```

```lean
set_option maxHeartbeats 1600000 in
/-- The barycentric faces form a relative lower set (every nonempty subset of a
barycentric face is a barycentric face: it is the centroid-image of a sub-chain). -/
lemma baryFaces_isRelLowerSet (K : SimplicialComplex ℝ (Fin k → ℝ)) :
    IsRelLowerSet (baryFaces K) Finset.Nonempty := by
  intro s hs; simp_all +decide [ IsRelLowerSet ] ;
  refine' ⟨ _, fun t ht ht' => _ ⟩;
  · obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs; exact Finset.nonempty_of_ne_empty ( by aesop ) ;
  · obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs; use ch.filter ( fun σ => Finset.centroid ℝ σ id ∈ t ) ; simp_all +decide [ Finset.subset_iff ] ;
    refine' ⟨ _, _, _, _ ⟩;
    · exact fun x hx => hch₁ hx.1;
    · exact hch₂.mono fun x hx => hx.1;
    · exact Exists.elim ( ht ht'.choose_spec ) fun x hx => ⟨ x, Finset.mem_filter.mpr ⟨ hx.1, hx.2 ▸ ht'.choose_spec ⟩ ⟩;
    · grind
```

```lean
/-- The gluing condition for the barycentric faces (a direct application of `bary_glue`). -/
lemma baryFaces_inter (K : SimplicialComplex ℝ (Fin k → ℝ))
    {s t : Finset (Fin k → ℝ)} (hs : s ∈ baryFaces K) (ht : t ∈ baryFaces K) :
    convexHull ℝ (s : Set (Fin k → ℝ)) ∩ convexHull ℝ (t : Set (Fin k → ℝ))
      ⊆ convexHull ℝ ((s : Set (Fin k → ℝ)) ∩ (t : Set (Fin k → ℝ))) := by
  obtain ⟨ch1, h1, hc1, _, rfl⟩ := hs
  obtain ⟨ch2, h2, hc2, _, rfl⟩ := ht
  have := bary_glue K ch1 ch2 h1 hc1 h2 hc2
  rwa [← Finset.coe_inter]
```

```lean
/-- The **barycentric subdivision** of a simplicial complex `K`, as a simplicial complex. -/
def barycentricComplex (K : SimplicialComplex ℝ (Fin k → ℝ)) :
    SimplicialComplex ℝ (Fin k → ℝ) :=
  { toPreAbstractSimplicialComplex :=
      { faces := baryFaces K
        isRelLowerSet_faces := baryFaces_isRelLowerSet K }
    indep := fun {_} hs => baryFaces_indep K hs
    inter_subset_convexHull := fun {_ _} hs ht => baryFaces_inter K hs ht }
```

# Lemma 8.4
%%%
number := false
%%%

*Lemma 8.4* (same underlying space)*.* _$`K'` has the same underlying space as
$`K`._

_Proof._ Each face of $`K'` has its hull inside the hull of the top of its chain, so
the space of $`K'` is contained in that of $`K`. Conversely let
$`x \in \operatorname{conv}(\sigma)`, $`\sigma` a face of $`K`, with barycentric weights
$`w`. Let $`t_1 < \dots < t_m` be the distinct positive values of $`w` and
$`\tau_j := \{u \in \sigma : w(u) \ge t_j\}` the (decreasing) superlevel sets — a
chain of nonempty faces of $`K`. A direct computation ("layer-cake") gives
$$`x \;=\; \sum_{j=1}^m \mu_j\, b(\tau_j), \qquad \mu_j := (t_j - t_{j-1})\,|\tau_j| \ \ (t_0 := 0),`

with $`\mu_j \ge 0` and $`\sum_j \mu_j = \sum_u w(u) = 1`. So $`x` lies in the hull of
the centroid image of this chain, a face of $`K'`. $`\blacksquare`

```lean
set_option maxHeartbeats 1600000 in
/-- Every point of a face `σ ∈ K.faces` lies in the centroid-image hull of a nonempty
`⊆`-chain of faces of `K` (its barycentric carrier, obtained by sorting its barycentric
coordinates over `σ` into superlevel sets). -/
lemma mem_baryHull_of_mem_face (K : SimplicialComplex ℝ (Fin k → ℝ))
    {σ : Finset (Fin k → ℝ)} (hσ : σ ∈ K.faces)
    {x : Fin k → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin k → ℝ))) :
    ∃ ch : Finset (Finset (Fin k → ℝ)),
      (↑ch : Set (Finset (Fin k → ℝ))) ⊆ K.faces ∧
      IsChain (· ⊆ ·) (↑ch : Set (Finset (Fin k → ℝ))) ∧ ch.Nonempty ∧
      x ∈ convexHull ℝ ((ch.image (fun τ => Finset.centroid ℝ τ id) :
          Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  obtain ⟨ weights, hweights_nonneg, hweights_sum, hx_eq ⟩ : ∃ weights : (Fin k → ℝ) → ℝ, (∀ v ∈ σ, 0 ≤ weights v) ∧ (∑ v ∈ σ, weights v = 1) ∧ x = ∑ v ∈ σ, weights v • v := by
    have := @exists_weights_of_mem_convexHull_image;
    simpa using this σ id ( fun a ha b hb hab => by simpa using hab ) x ( by simpa using hx );
  -- Let `vals := (σ.filter (fun v => 0 < weights v)).image weights : Finset ℝ` be the distinct positive weight values; it is nonempty because `∑_{v∈σ} weights v = 1 > 0`.
  set vals := (σ.filter (fun v => 0 < weights v)).image weights with hvals_def
  have hvals_nonempty : vals.Nonempty := by
    exact Exists.elim ( Finset.exists_ne_zero_of_sum_ne_zero ( by linarith : ∑ v ∈ σ, weights v ≠ 0 ) ) fun v hv => ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_filter.mpr ⟨ hv.1, lt_of_le_of_ne ( hweights_nonneg v hv.1 ) ( Ne.symm hv.2 ) ⟩ ) ⟩;
  -- Sort `vals` increasingly as `t : Fin m → ℝ` (strictly monotone, `m = vals.card ≥ 1`), e.g. via `Finset.orderEmbOfFin`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, vals.card = m + 1 := by
    exact Nat.exists_eq_succ_of_ne_zero hvals_nonempty.card_pos.ne'
  obtain ⟨t, ht⟩ : ∃ t : Fin (m + 1) → ℝ, StrictMono t ∧ ∀ j, t j ∈ vals := by
    exact ⟨ fun j => vals.orderEmbOfFin hm j, by simp +decide [ StrictMono ], fun j => Finset.orderEmbOfFin_mem _ _ _ ⟩;
  -- Define the superlevel faces `τ j := σ.filter (fun u => t j ≤ weights u)` and the gap weights `μ j := (t j - (if j = 0 then 0 else t (j-1))) * (τ j).card`.
  set τ : Fin (m + 1) → Finset (Fin k → ℝ) := fun j => σ.filter (fun u => t j ≤ weights u) with hτ_def
  set μ : Fin (m + 1) → ℝ := fun j => (t j - (if j = 0 then 0 else t (j - 1))) * (τ j).card with hμ_def;
  -- Show that `τ j` are faces of `K` and form a chain.
  have hτ_faces : ∀ j, τ j ∈ K.faces := by
    intro j
    have hτ_subset : τ j ⊆ σ := by
      exact Finset.filter_subset _ _
    have hτ_nonempty : (τ j).Nonempty := by
      obtain ⟨ v, hv ⟩ := Finset.mem_image.mp ( ht.2 j ) ; use v; aesop;
    exact K.down_closed hσ hτ_subset hτ_nonempty
  have hτ_chain : IsChain (· ⊆ ·) (Set.range τ) := by
    intros x hx y hy hxy;
    grind +splitIndPred;
  -- Show that `μ j` are non-negative and sum to 1.
  have hμ_nonneg : ∀ j, 0 ≤ μ j := by
    intro j; simp [μ]; (
    split_ifs <;> simp_all +decide [ ht.1.le_iff_le ];
    · exact mul_nonneg ( by obtain ⟨ a, ha₁, ha₂ ⟩ := ht.2 0; linarith [ hweights_nonneg a ha₁.1 ] ) ( Nat.cast_nonneg _ );
    · refine' mul_nonneg ( sub_nonneg.mpr <| ht.1.monotone <| _ ) <| Nat.cast_nonneg _;
      rw [ Fin.le_iff_val_le_val ] ; simp +decide [ *, Fin.ext_iff, Fin.coe_sub_one ])
  have hμ_sum : ∑ j, μ j = 1 := by
    have hμ_sum : ∑ j, μ j = ∑ u ∈ σ, ∑ j, (if u ∈ τ j then (t j - (if j = 0 then 0 else t (j - 1))) else 0) := by
      rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; intros ; simp +decide [ Finset.sum_ite ];
      rw [ Finset.inter_eq_right.mpr ( Finset.filter_subset _ _ ) ] ; ring;
      grind;
    have hμ_sum : ∀ u ∈ σ, ∑ j, (if u ∈ τ j then (t j - (if j = 0 then 0 else t (j - 1))) else 0) = weights u := by
      intro u hu
      by_cases hu_pos : 0 < weights u;
      · -- Since `weights u` is positive, there exists a unique `j` such that `t j = weights u`.
        obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), t j = weights u := by
          have h_image : Finset.image t Finset.univ = vals := by
            exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun j _ => ht.2 j ) ( by rw [ Finset.card_image_of_injective _ ht.1.injective, Finset.card_fin, hm ] );
          replace h_image := Finset.ext_iff.mp h_image ( weights u ) ; aesop;
        have hμ_sum : ∑ j ∈ Finset.Iic j, (t j - (if j = 0 then 0 else t (j - 1))) = weights u := by
          have hμ_sum : ∀ j : Fin (m + 1), ∑ i ∈ Finset.Iic j, (t i - (if i = 0 then 0 else t (i - 1))) = t j := by
            intro j
            induction' j using Fin.induction with j ih;
            · rw [ show ( Finset.Iic 0 : Finset ( Fin ( m + 1 ) ) ) = { 0 } by ext i; aesop ] ; norm_num;
            · rw [ show ( Finset.Iic ( Fin.succ j ) : Finset ( Fin ( m + 1 ) ) ) = Finset.Iic ( Fin.castSucc j ) ∪ { Fin.succ j } from ?_, Finset.sum_union ] <;> norm_num [ ih, ht.1.injective.eq_iff ];
              · rw [ show ( Fin.succ j - 1 : Fin ( m + 1 ) ) = Fin.castSucc j from by simp +decide [ sub_eq_iff_eq_add ] ] ; ring;
              · ext i; simp [Finset.mem_Iic, Finset.mem_insert];
                exact ⟨ fun hi => or_iff_not_imp_left.mpr fun hi' => Nat.le_of_lt_succ <| hi.lt_of_ne hi', fun hi => hi.elim ( fun hi => hi.symm ▸ Nat.le_refl _ ) fun hi => Nat.le_succ_of_le hi ⟩;
          rw [ hμ_sum, hj ];
        rw [ ← hμ_sum, ← Finset.sum_filter ];
        refine' Finset.sum_subset _ _ <;> simp +decide [ Finset.subset_iff, hj ];
        · exact fun i hi => ht.1.le_iff_le.mp ( by linarith [ Finset.mem_filter.mp hi ] );
        · simp +zetaDelta at *;
          exact fun x hx hx' => False.elim <| hx' hu |> not_lt_of_ge ( hj ▸ ht.1.monotone hx );
      · simp +zetaDelta at *;
        rw [ le_antisymm hu_pos ( hweights_nonneg u hu ) ] ; norm_num [ hu ];
        exact Finset.sum_eq_zero fun i hi => if_neg <| not_le_of_gt <| by obtain ⟨ a, ⟨ ha₁, ha₂ ⟩, ha₃ ⟩ := ht.2 i; linarith [ hweights_nonneg a ha₁ ] ;
    rw [ ‹∑ j, μ j = ∑ u ∈ σ, ∑ j, if u ∈ τ j then t j - if j = 0 then 0 else t ( j - 1 ) else 0›, Finset.sum_congr rfl hμ_sum, hweights_sum ];
  -- Show that `∑ j, μ j • b (τ j) = x`.
  have h_sum_eq_x : ∑ j, μ j • Finset.centroid ℝ (τ j) id = x := by
    have h_sum_eq_x : ∀ u ∈ σ, ∑ j, (if u ∈ τ j then (t j - (if j = 0 then 0 else t (j - 1))) else 0) = weights u := by
      intro u hu
      by_cases hu_pos : 0 < weights u;
      · -- Since `weights u` is positive, there exists a unique `j` such that `t j = weights u`.
        obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), t j = weights u := by
          have h_image : Finset.image t Finset.univ = vals := by
            exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun j _ => ht.2 j ) ( by rw [ Finset.card_image_of_injective _ ht.1.injective, Finset.card_fin, hm ] );
          replace h_image := Finset.ext_iff.mp h_image ( weights u ) ; aesop;
        have h_sum_eq_x : ∑ j ∈ Finset.Iic j, (t j - (if j = 0 then 0 else t (j - 1))) = weights u := by
          have h_sum_eq_x : ∀ j : Fin (m + 1), ∑ i ∈ Finset.Iic j, (t i - (if i = 0 then 0 else t (i - 1))) = t j := by
            intro j
            induction' j using Fin.induction with j ih;
            · rw [ show ( Finset.Iic 0 : Finset ( Fin ( m + 1 ) ) ) = { 0 } by ext i; aesop ] ; norm_num;
            · rw [ show ( Finset.Iic ( Fin.succ j ) : Finset ( Fin ( m + 1 ) ) ) = Finset.Iic ( Fin.castSucc j ) ∪ { Fin.succ j } from ?_, Finset.sum_union ] <;> norm_num [ ih ];
              · rw [ show ( Fin.succ j - 1 : Fin ( m + 1 ) ) = Fin.castSucc j from by simp +decide [ sub_eq_iff_eq_add ] ] ; ring;
              · ext i; simp [Finset.mem_Iic, Finset.mem_insert];
                exact ⟨ fun hi => or_iff_not_imp_left.mpr fun hi' => Nat.le_of_lt_succ <| hi.lt_of_ne hi', fun hi => hi.elim ( fun hi => hi.symm ▸ Nat.le_refl _ ) fun hi => Nat.le_succ_of_le hi ⟩;
          rw [ h_sum_eq_x, hj ];
        rw [ ← h_sum_eq_x, ← Finset.sum_filter ];
        refine' Finset.sum_subset _ _ <;> simp +contextual [ Finset.subset_iff, hj ];
        · exact fun i hi => ht.1.le_iff_le.mp ( by linarith [ Finset.mem_filter.mp hi ] );
        · intro x hx hx'; contrapose! hx'; simp_all +decide [ Finset.mem_filter ] ;
          exact hj ▸ ht.1.monotone hx;
      · simp_all +decide [ le_antisymm ( le_of_not_gt hu_pos ) ( hweights_nonneg u hu ) ];
        exact Finset.sum_eq_zero fun i hi => if_neg <| not_le_of_gt <| by obtain ⟨ a, ha₁, ha₂ ⟩ := ht.2 i; linarith [ hweights_nonneg a ha₁.1, ha₁.2 ] ;
    have h_sum_eq_x : ∑ j, μ j • Finset.centroid ℝ (τ j) id = ∑ u ∈ σ, (∑ j, (if u ∈ τ j then (t j - (if j = 0 then 0 else t (j - 1))) else 0)) • u := by
      have h_sum_eq_x : ∀ j, μ j • Finset.centroid ℝ (τ j) id = ∑ u ∈ σ, (if u ∈ τ j then (t j - (if j = 0 then 0 else t (j - 1))) else 0) • u := by
        intro j
        simp [μ, centroid_eq_indicator_sum];
        rw [ Finset.inter_eq_right.mpr ( Finset.filter_subset _ _ ) ];
        simp +decide [ Finset.smul_sum, Finset.sum_smul, centroid_def ];
        rw [ affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one ] <;> norm_num [ centroidWeights ];
        any_goals exact ( 0 : Fin k → ℝ );
        · simp +decide [ Finset.smul_sum, smul_smul, mul_assoc, mul_comm, mul_left_comm, Finset.sum_smul, Finset.sum_ite ];
          by_cases h : τ j = ∅ <;> simp_all +decide [ Finset.sum_ite ];
          exact absurd ( ht.2 j ) ( by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, ha₃ ⟩ ; linarith [ h ha₁ ] );
        · exact mul_inv_cancel₀ ( Nat.cast_ne_zero.mpr <| ne_of_gt <| Finset.card_pos.mpr <| by
            obtain ⟨ u, hu ⟩ := Finset.mem_image.mp ( ht.2 j );
            exact ⟨ u, Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hu.1 |>.1, by linarith ⟩ ⟩ );
      simp +decide only [h_sum_eq_x, sum_smul];
      exact Finset.sum_comm;
    rw [ h_sum_eq_x, hx_eq ];
    exact Finset.sum_congr rfl fun u hu => by rw [ ‹∀ u ∈ σ, ( ∑ j, if u ∈ τ j then t j - if j = 0 then 0 else t ( j - 1 ) else 0 ) = weights u› u hu ] ;
  refine' ⟨ Finset.image τ Finset.univ, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ];
  · exact Set.range_subset_iff.mpr hτ_faces;
  · rw [ ← h_sum_eq_x ];
    refine' sum_smul_mem_convexHull _ _ _ _ _ _ _;
    · exact fun _ _ => hμ_nonneg _;
    · convert hμ_sum using 1;
    · exact fun j _ => ⟨ _, ⟨ j, rfl ⟩, rfl ⟩
```

```lean
set_option maxHeartbeats 1600000 in
/-- **Covering identity.** The barycentric subdivision has the same underlying space as `K`. -/
lemma barycentricComplex_space (K : SimplicialComplex ℝ (Fin k → ℝ)) :
    (barycentricComplex K).space = K.space := by
  apply Set.eq_of_subset_of_subset
  · -- every barycentric face hull lies in `K.space`
    intro x hx
    simp only [SimplicialComplex.space, Set.mem_iUnion] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨ch, hch, hc, hne, rfl⟩ := hs
    obtain ⟨M, hM, _, hxM⟩ := bary_mem_face_hull K ch hch hc hne x hxs
    simp only [SimplicialComplex.space, Set.mem_iUnion]
    exact ⟨M, hM, hxM⟩
  · -- every point of `K.space` lies in some barycentric face hull
    intro x hx
    simp only [SimplicialComplex.space, Set.mem_iUnion] at hx
    obtain ⟨σ, hσ, hxσ⟩ := hx
    obtain ⟨ch, hch, hc, hne, hxch⟩ := mem_baryHull_of_mem_face K hσ hxσ
    simp only [SimplicialComplex.space, Set.mem_iUnion]
    exact ⟨ch.image (fun τ => Finset.centroid ℝ τ id),
      ⟨ch, hch, hc, hne, rfl⟩, hxch⟩
```

Thus $`K'` is a subdivision of the same polytope, with finitely many faces (subsets of
the finite set of centroids). Iterating, write $`K^{(r)}` for the $`r`-fold barycentric
subdivision.

```lean
/-- If `K` has finitely many faces then so does its barycentric subdivision. -/
lemma baryFaces_finite (K : SimplicialComplex ℝ (Fin k → ℝ))
    (hK : K.faces.Finite) : (baryFaces K).Finite := by
  classical
  apply Set.Finite.subset
    (Set.finite_coe_iff.mp inferInstance :
      (↑((hK.toFinset.image (fun σ => Finset.centroid ℝ σ id)).powerset) :
        Set (Finset (Fin k → ℝ))).Finite)
  intro s hs
  obtain ⟨ch, hch, _, _, rfl⟩ := hs
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
    Finset.coe_subset]
  intro y hy
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨σ, hK.mem_toFinset.mpr (hch hσ), rfl⟩
```

```lean
/-- **The barycentric subdivision as a `Subdivision`.** Any simplicial complex `K` with
finitely many faces and underlying space `P` yields a polyhedral subdivision of `P` (its
barycentric subdivision). -/
noncomputable def barycentricSubdivision
    {P : Set (Fin k → ℝ)} (K : SimplicialComplex ℝ (Fin k → ℝ))
    (hK : K.faces.Finite) (hsp : K.space = P) :
    _root_.FamiliesOfMapsB01.Subdivision P where
  complex := barycentricComplex K
  faces_finite := baryFaces_finite K hK
  space_eq := by rw [barycentricComplex_space]; exact hsp

end FamiliesOfMapsB01Bary
end Submission
```


The mesh estimate — the reason for iterating the subdivision — is in the
{ref "mesh"}[next chapter].
