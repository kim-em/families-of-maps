import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Mesh

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "5.a. The Quantile Vertex" =>
%%%
tag := "quantile"
file := some "quantile"
number := false
%%%

This is the general-position heart of the proof, playing the role of the original
argument's "handles in general position". The idea: give each active index $`\alpha` a
distinct threshold $`t_\alpha \in (0,1)`; a point $`q` of the polytope, with barycentric
weights $`(w_u)_{u \in \sigma}` in a coarse simplex $`\sigma`, is labelled by the vertex
at which the _cumulative_ weight — accumulated in a fixed global order on the
vertices — first reaches $`t_\alpha`. On a sufficiently fine refinement, each
cumulative weight oscillates, over any single top cell, by less than the spacing
between thresholds, so at most $`|\sigma| - 1 \le k` of the labellings can be
non-constant on that cell.

If $`P = \emptyset`, take any subdivision and any labelling; all conditions are
vacuous. So assume $`P \ne \emptyset` and fix $`p_0 \in P`.


This chapter develops the combinatorial core on a single face: cumulative
weights in a fixed global vertex order, the quantile vertex, and its three key
lemmas. The data of the construction (the coarse subdivision, thresholds, and
barycentric coordinate functionals of Section 5.1) and the assembly of the
labelling family (Sections 5.3–5.4) are in the
{ref "quantile-labelling"}[next chapter].

* *A global vertex order.* Fix the lexicographic order $`\preceq` on $`\mathbb R^k`
  (any linear order would do). For a face $`\sigma`, weights $`w`, and a vertex
  $`v \in \sigma`, the *cumulative weight* is
  $$`\mathrm{cum}_\sigma(w, v) \;:=\; \sum_{u \in \sigma,\; u \preceq v} w(u).`


The Lean development also needs uniqueness of barycentric weights (stated as
part of Section 5.1's conventions: two weight systems on an affinely independent
face with unit total mass representing the same point agree):

```lean
open scoped BigOperators
open Geometry

namespace Submission
namespace Quantile

variable {k : ℕ}

/-
**Uniqueness of barycentric weights.** Two weight functions supported on an affinely
independent finset `T`, each summing to `1` and representing the same point `q`, agree on
`T`.  (Uniqueness of affine-combination coordinates.)
-/
lemma weights_unique
    {T : Finset (Fin k → ℝ)}
    (hT : AffineIndependent ℝ ((↑) : T → (Fin k → ℝ)))
    {w₁ w₂ : (Fin k → ℝ) → ℝ}
    (hs₁ : ∑ v ∈ T, w₁ v = 1) (hs₂ : ∑ v ∈ T, w₂ v = 1)
    (hq : ∑ v ∈ T, w₁ v • v = ∑ v ∈ T, w₂ v • v) :
    ∀ v ∈ T, w₁ v = w₂ v := by
  have := hT;
  convert this.eq_of_sum_eq_sum ( show ∑ v ∈ T.attach, w₁ v.1 = ∑ v ∈ T.attach, w₂ v.1 from ?_ ) ( show ∑ v ∈ T.attach, w₁ v.1 • ( v.1 : Fin k → ℝ ) = ∑ v ∈ T.attach, w₂ v.1 • ( v.1 : Fin k → ℝ ) from ?_ ) using 1;
  · simp +decide [ Finset.mem_attach ];
  · convert hs₁.trans hs₂.symm using 1;
    · conv_rhs => rw [ ← Finset.sum_attach ] ;
    · conv_rhs => rw [ ← Finset.sum_attach ] ;
  · convert hq using 1;
    · conv_rhs => rw [ ← Finset.sum_attach ] ;
    · conv_rhs => rw [ ← Finset.sum_attach ] ;
```

For a face $`\sigma`, weights $`w`, and a threshold $`t`, define the *quantile vertex*
$`\mathrm{qv}_\sigma(w,t)` to be the $`\preceq`-least vertex $`v \in \sigma` with
$`t \le \mathrm{cum}_\sigma(w,v)`, when one exists.

```lean
open scoped Classical in
/-- Cumulative weight up to (and including) `v` in the global lexicographic order. -/
noncomputable def cumWeight (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ)
    (v : Fin k → ℝ) : ℝ :=
  ∑ u ∈ T.filter (fun u => toLex u ≤ toLex v), w u

open scoped Classical in
/-- The cumulative-mass quantile vertex: the lexicographically least vertex of `T` whose
cumulative weight reaches the threshold `t`.  (Junk value `0` if no such vertex exists.) -/
noncomputable def quantileV (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ) (t : ℝ) :
    Fin k → ℝ :=
  if h : (T.filter (fun v => t ≤ cumWeight T w v)).Nonempty then
    ofLex (((T.filter (fun v => t ≤ cumWeight T w v)).image toLex).min'
      (by simpa using h.image toLex))
  else 0
```

# Lemma 5.2.1
%%%
number := false
%%%

*Lemma 5.2.1.* _If $`w \ge 0` on $`\sigma`, $`\sum_{u\in\sigma} w(u) = 1`,
$`\sigma \ne \emptyset` and $`0 < t \le 1`, then the quantile vertex exists, lies in
$`\sigma`, and carries strictly positive weight:
$`w(\mathrm{qv}_\sigma(w,t)) > 0`._

_Proof._ At the $`\preceq`-greatest vertex the cumulative weight is the total weight
$`1 \ge t`, so the defining set is nonempty and $`v := \mathrm{qv}_\sigma(w,t) \in \sigma`. By minimality of $`v`, the total weight of $`\{u \in \sigma : u \prec v\}` is
$`< t`: it equals $`\mathrm{cum}_\sigma(w,u)` at the $`\preceq`-greatest such $`u` if one
exists, and $`0 < t` otherwise. Since
$`\mathrm{cum}_\sigma(w,v) = \bigl(\text{total weight below } v\bigr) + w(v) \ge t`, we
get $`w(v) > 0`. $`\blacksquare`

```lean
/-
The quantile vertex lies in `T` (provided some vertex reaches the threshold).
-/
lemma quantileV_mem (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ) (t : ℝ)
    (h : (T.filter (fun v => t ≤ cumWeight T w v)).Nonempty) :
    quantileV T w t ∈ T := by
  unfold quantileV;
  have := Finset.min'_mem ( Finset.image toLex ( Finset.filter ( fun v => t ≤ cumWeight T w v ) T ) ) ; aesop;

/-
If the weights are nonnegative and sum to `1`, and `0 < t ≤ 1`, then the threshold is
reached by some vertex (the lexicographically largest).
-/
lemma quantileV_filter_nonempty (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ) (t : ℝ)
    (ht1 : t ≤ 1) (hw : ∀ v ∈ T, 0 ≤ w v) (hsum : ∑ v ∈ T, w v = 1) (hTne : T.Nonempty) :
    (T.filter (fun v => t ≤ cumWeight T w v)).Nonempty := by
  obtain ⟨m, hm⟩ : ∃ m ∈ T.image toLex, ∀ v ∈ T.image toLex, v ≤ m := by
    exact ⟨ Finset.max' _ <| Finset.nonempty_of_ne_empty <| by aesop_cat, Finset.max'_mem _ _, fun v hv => Finset.le_max' _ _ hv ⟩;
  obtain ⟨ v, hv, rfl ⟩ := Finset.mem_image.mp hm.1;
  refine' ⟨ v, Finset.mem_filter.mpr ⟨ hv, _ ⟩ ⟩;
  refine' le_trans ht1 _;
  rw [ ← hsum, cumWeight ];
  rw [ Finset.filter_true_of_mem fun u hu => hm.2 _ <| Finset.mem_image_of_mem _ hu ]
```

```lean
/-
**Positive weight at the quantile vertex.** With nonnegative weights summing to `1` and
`0 < t ≤ 1`, the quantile vertex carries strictly positive weight, hence lies in the support
of the point it represents.
-/
set_option maxHeartbeats 1600000 in
lemma quantileV_weight_pos (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : ∀ v ∈ T, 0 ≤ w v) (hsum : ∑ v ∈ T, w v = 1)
    (hTne : T.Nonempty) :
    0 < w (quantileV T w t) := by
  classical
  -- Let `v := quantileV T w t`; it lies in `T` and `t ≤ cumWeight T w v`.
  set v := quantileV T w t with hv
  have hfilt := quantileV_filter_nonempty T w t ht1 hw hsum hTne
  have hv_mem : v ∈ T := quantileV_mem T w t hfilt
  -- The lexicographic value of `v` is the minimum of the filtered image.
  have hvval : toLex v = ((T.filter (fun u => t ≤ cumWeight T w u)).image toLex).min'
      (by simpa using hfilt.image toLex) := by
    rw [hv]; unfold quantileV; rw [dif_pos hfilt]; rfl
  have hv_cum : t ≤ cumWeight T w v := by
    have hmem := Finset.min'_mem ((T.filter (fun u => t ≤ cumWeight T w u)).image toLex)
      (by simpa using hfilt.image toLex)
    rw [← hvval] at hmem
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hmem
    have huv : u = v := toLex.injective hu_eq
    rw [← huv]; exact (Finset.mem_filter.mp hu).2
  -- `v` is lexicographically minimal in the filter: any `u ∈ T` with `toLex u < toLex v`
  -- is NOT in the filter, so `cumWeight T w u < t`.
  have h_min : ∀ u ∈ T, u ≠ v → toLex u < toLex v → cumWeight T w u < t := by
    intro u hu _ hlt
    by_contra h
    rw [not_lt] at h
    have hmem : toLex u ∈ (T.filter (fun v => t ≤ cumWeight T w v)).image toLex :=
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩, rfl⟩
    have hle := Finset.min'_le _ _ hmem
    rw [← hvval] at hle
    exact absurd hle (not_le.mpr hlt)
  -- Write `P := T.filter (fun u => toLex u < toLex v)`. Claim `∑ u ∈ P, w u < t`.
  set P := T.filter (fun u => toLex u < toLex v) with hP
  have hP_sum : ∑ u ∈ P, w u < t := by
    by_cases hP_empty : P.Nonempty
    · obtain ⟨u_star, hu_star⟩ : ∃ u_star ∈ P, ∀ u ∈ P, toLex u ≤ toLex u_star := by
        exact Finset.exists_max_image _ _ hP_empty
      have hus_mem : u_star ∈ T.filter (fun u => toLex u < toLex v) := hP ▸ hu_star.1
      have hus_lt : toLex u_star < toLex v := (Finset.mem_filter.mp hus_mem).2
      have hP_eq : T.filter (fun u => toLex u ≤ toLex u_star) = P := by
        rw [hP]
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨huT, hule⟩
          exact ⟨huT, lt_of_le_of_lt hule hus_lt⟩
        · rintro ⟨huT, hult⟩
          refine ⟨huT, hu_star.2 u ?_⟩
          rw [hP]; exact Finset.mem_filter.mpr ⟨huT, hult⟩
      have hne : u_star ≠ v := fun h => absurd hus_lt (h ▸ lt_irrefl _)
      convert h_min u_star (Finset.mem_filter.mp hus_mem).1 hne hus_lt using 1
      rw [cumWeight, hP_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP_empty, Finset.sum_empty]; linarith
  -- Split `cumWeight T w v = (∑ u ∈ P, w u) + w v`.
  have hsplit_set : (Finset.filter (fun u => toLex u ≤ toLex v) T) = P ∪ {v} := by
    rw [hP]
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨huT, hule⟩
      rcases lt_or_eq_of_le hule with h | h
      · exact Or.inl ⟨huT, h⟩
      · exact Or.inr (toLex.injective h)
    · rintro (⟨huT, hult⟩ | rfl)
      · exact ⟨huT, le_of_lt hult⟩
      · exact ⟨hv_mem, le_refl _⟩
  have hdisj : Disjoint P {v} := by
    rw [Finset.disjoint_singleton_right, hP]
    intro hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have h_cum_split : cumWeight T w v = (∑ u ∈ P, w u) + w v := by
    unfold cumWeight
    rw [hsplit_set, Finset.sum_union hdisj, Finset.sum_singleton]
  linarith
```

```lean
/-
**Support membership.** With nonnegative weights summing to `1` and `0 < t ≤ 1`, the
quantile vertex is a support vertex: it lies in the positive-weight subset of `T`.
-/
lemma quantileV_mem_support (T : Finset (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : ∀ v ∈ T, 0 ≤ w v) (hsum : ∑ v ∈ T, w v = 1)
    (hTne : T.Nonempty) :
    quantileV T w t ∈ T.filter (fun v => 0 < w v) := by
  exact Finset.mem_filter.mpr ⟨ quantileV_mem T w t ( quantileV_filter_nonempty T w t ht1 hw hsum hTne ), quantileV_weight_pos T w t ht0 ht1 hw hsum hTne ⟩
```

# Lemma 5.2.2
%%%
number := false
%%%

*Lemma 5.2.2* (the quantile depends only on the support)*.* _Let
$`\delta \subseteq \sigma`, with $`w` as in Lemma 5.2.1 and $`w(u) = 0` for every
$`u \in \sigma \smallsetminus \delta`, $`\delta \ne \emptyset`, $`0 < t \le 1`. Then
$`\mathrm{qv}_\sigma(w,t) = \mathrm{qv}_\delta(w,t)`._

_Proof._ For $`v \in \delta`, $`\mathrm{cum}_\delta(w,v) = \mathrm{cum}_\sigma(w,v)`
(the discarded terms vanish). The vertex $`v_0 := \mathrm{qv}_\sigma(w,t)` has positive
weight (Lemma 5.2.1), hence lies in $`\delta`; it satisfies the threshold inequality
with respect to $`\delta` as well, and it is $`\preceq`-minimal among vertices of
$`\delta` satisfying it (being minimal even in the larger $`\sigma`). So it is the
quantile vertex of $`\delta`. $`\blacksquare`

```lean
/-
**The quantile depends only on the support.** If `S ⊆ T` carries all the weight
(`w` vanishes off `S` within `T`), then the quantile vertex computed over `T` equals the one
computed over `S`.  This is the key to cross-simplex consistency of the labelling.
-/
set_option maxHeartbeats 1600000 in
lemma quantileV_eq_of_support_subset
    {S T : Finset (Fin k → ℝ)} (hST : S ⊆ T)
    (w : (Fin k → ℝ) → ℝ) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hw : ∀ v ∈ T, 0 ≤ w v) (hsum : ∑ v ∈ T, w v = 1) (hSne : S.Nonempty)
    (hsupp : ∀ v ∈ T, v ∉ S → w v = 0) :
    quantileV T w t = quantileV S w t := by
  -- By definition of `cumWeight`, we know that `cumWeight S w v = cumWeight T w v` for all `v ∈ S`.
  have h_cumWeight_eq : ∀ v ∈ S, cumWeight S w v = cumWeight T w v := by
    intro v hv; unfold cumWeight; rw [ Finset.sum_subset ( Finset.filter_subset_filter _ hST ) ] ; aesop;
  -- Let `v₀ := quantileV T w t`. Then `v₀ ∈ T` (`quantileV_mem`) and `0 < w v₀` (`quantileV_weight_pos`), so `v₀ ∈ S` (else `hsupp` gives `w v₀ = 0`).
  set v₀ := quantileV T w t with hv₀
  have hv₀_T : v₀ ∈ T := by
    exact quantileV_mem T w t ( quantileV_filter_nonempty T w t ht1 hw hsum ( hSne.mono hST ) )
  have hv₀_S : v₀ ∈ S := by
    exact Classical.not_not.1 fun h => absurd ( quantileV_weight_pos T w t ht0 ht1 hw hsum ( Finset.nonempty_of_ne_empty ( by aesop_cat ) ) ) ( by aesop )
  have hv₀_cum : t ≤ cumWeight T w v₀ := by
    unfold quantileV at hv₀;
    split_ifs at hv₀;
    · have := Finset.min'_mem ( Finset.image toLex ( Finset.filter ( fun v => t ≤ cumWeight T w v ) T ) ) ; aesop;
    · exact False.elim <| ‹¬Finset.Nonempty { v ∈ T | t ≤ cumWeight T w v } › <| quantileV_filter_nonempty T w t ht1 hw hsum <| Finset.nonempty_of_ne_empty <| by aesop_cat;
  have hv₀_pos : 0 < w v₀ := by
    apply quantileV_weight_pos T w t ht0 ht1 hw hsum (Finset.Nonempty.mono hST hSne);
  -- By definition of `quantileV`, we know that `quantileV S w t` is the minimum element in `S` such that `t ≤ cumWeight S w v`.
  have hv₀_min : ∀ v ∈ S, t ≤ cumWeight S w v → toLex v₀ ≤ toLex v := by
    unfold quantileV at *; split_ifs at hv₀ ; simp_all +decide [ Finset.min' ] ;
    · exact fun v hv hv' => ⟨ v, ⟨ hST hv, hv' ⟩, le_rfl ⟩;
    · exact False.elim <| ‹¬ { v ∈ T | t ≤ cumWeight T w v }.Nonempty› ⟨ v₀, Finset.mem_filter.mpr ⟨ hv₀_T, hv₀_cum ⟩ ⟩;
  unfold quantileV;
  split_ifs <;> simp_all +decide [ Finset.min' ];
  · convert rfl;
    convert ofLex_toLex v₀;
    refine' le_antisymm _ _ <;> simp_all +decide [ Finset.inf'_le ];
    grind;
  · linarith [ ‹∀ x ∈ S, cumWeight T w x < t› _ hv₀_S ]

end Quantile
end Submission
```

# Lemma 5.2.3
%%%
number := false
%%%

*Lemma 5.2.3* (the quantile depends only on the threshold predicate)*.* _If two
weight systems $`w, w'` on the same $`\sigma` satisfy
$`\bigl(t \le \mathrm{cum}_\sigma(w,v)\bigr) \Leftrightarrow \bigl(t \le \mathrm{cum}_\sigma(w',v)\bigr)` for every vertex $`v \in \sigma`, then
they have the same quantile vertex._ (Immediate: the quantile is defined from this
predicate.)


(In Lean this appears in the next chapter as `quantileV_filter_congr`, proved
directly from the definition.)
