import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.Triangulation
import FamiliesOfMaps.Realization
import FamiliesOfMaps.Quantile
import FamiliesOfMaps.QuantileLabelling

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "3. The Reparametrization from a Handle Family" =>
%%%
tag := "handle-families"
file := some "handle-families"
number := false
%%%

# Definition 3.0
%%%
number := false
%%%

*Definition 3.0.* A *handle family* for the data $`(P, \mathcal U, \{r_\alpha\}, k)` is a subdivision $`K` of $`P` together with continuous self-maps $`g_\alpha : P \to P`
(one per index $`\alpha`) such that:

  (a) (*face preservation*) for every $`\alpha`, either $`r_\alpha \equiv 0`, or
  $`g_\alpha` maps every boundary subpolyhedron of $`P` into itself;

  (b) (*general position, $`\le k` per cell*) for every facet $`D` of $`K` there is a
  set $`A` of at most $`k` indices such that for every $`\alpha \notin A`, the map
  $`g_\alpha` is _constant_ on the closed cell $`\operatorname{conv}(D)`.


(There is no separate Lean definition: the handle family's data and properties
are carried as hypotheses of Proposition 3.2 and conclusions of Theorem 3.4
below.)

# Proposition 3.2
%%%
number := false
%%%

*Proposition 3.2.* _Given a handle family $`(K, \{g_\alpha\})`, the map_
$$`u(t,p,x) \;:=\; (1-t)\,p \;+\; t \sum_\alpha r_\alpha(x)\, g_\alpha(p)`
_is a well-defined continuous map $`[0,1]\times P\times X \to P` satisfying (i)–(iii)
of Proposition 2.1 (with the same $`K` in (ii))._

_Proof._ The inner sum $`\sigma(p,x) := \sum_\alpha r_\alpha(x)\,g_\alpha(p)` is a
convex combination — the weights $`r_\alpha(x)` are nonnegative and sum to $`1`, and
only finitely many are nonzero — of the points $`g_\alpha(p) \in P`; since $`P` is
convex (a convex hull), $`\sigma(p,x) \in P`, and then $`u(t,p,x) = (1-t)p + t\,\sigma(p,x) \in P` likewise. Continuity of $`\sigma` jointly in $`(p,x)` follows from
local finiteness of the partition of unity (locally, the sum is a finite sum of
continuous functions), and then $`u` is continuous.

(i) is clear: $`u(0,p,x) = p`.

(ii): Fix a facet $`D` of $`K` and take the exceptional index set $`A`, $`|A| \le k`, from
(b). We claim the family $`(p,x) \mapsto f(u(1,p,x),x)` on
$`\operatorname{conv}(D) \times X` is supported on $`\bigcup_{\alpha\in A} U_\alpha`. So
let $`x \notin \bigcup_{\alpha \in A} U_\alpha` and $`p, p' \in \operatorname{conv}(D)`;
it suffices to show $`u(1,p,x) = u(1,p',x)`, i.e.
$`\sum_\alpha r_\alpha(x) g_\alpha(p) = \sum_\alpha r_\alpha(x) g_\alpha(p')`. Compare
termwise: for $`\alpha \in A` we have $`x \notin U_\alpha`, and subordination
($`\overline{\operatorname{supp}\, r_\alpha} \subseteq U_\alpha`) gives
$`r_\alpha(x)=0`, so the terms vanish; for $`\alpha \notin A`, $`g_\alpha` is constant on
$`\operatorname{conv}(D)`, so $`g_\alpha(p) = g_\alpha(p')`. Thus the restricted family
is adapted with constant $`k`.

(iii): Let $`Q` be a boundary subpolyhedron and $`p \in Q`. Being the convex hull of a
finite set, $`Q` is convex. In the sum $`\sigma(p,x)`, only indices with
$`r_\alpha(x) \ne 0` contribute; such $`\alpha` have $`r_\alpha \not\equiv 0`, so by (a)
$`g_\alpha` preserves $`Q`, giving $`g_\alpha(p) \in Q`. Hence $`\sigma(p,x)`, a convex
combination of points of $`Q`, lies in $`Q`, and so does
$`u(t,p,x) = (1-t)p + t\,\sigma(p,x)`. $`\blacksquare`


In Lean, the reparametrization, its membership in $`P`, and its continuity are
built in stages:

```lean
open Set unitInterval Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- The underlying `ℝᵏ`-valued reparametrisation. -/
noncomputable def reparamVal
    {P : Set (Fin k → ℝ)}
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P))
    (t : I) (p : P) (x : X) : Fin k → ℝ :=
  (1 - (t : ℝ)) • (p : Fin k → ℝ)
    + (t : ℝ) • (∑ᶠ α, ρ α x • ((g α p : P) : Fin k → ℝ))
```

```lean
/-- The inner convex combination lands in `P`. -/
lemma reparam_inner_mem
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) (p : P) (x : X) :
    (∑ᶠ α, ρ α x • ((g α p : P) : Fin k → ℝ)) ∈ P := by
  refine Convex.finsum_mem hPc (fun i => ρ.nonneg i x) (ρ.sum_eq_one (mem_univ x)) ?_
  intro α _
  exact (g α p).2
```

```lean
/-- `reparamVal` lands in `P`. -/
lemma reparamVal_mem
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) (t : I) (p : P) (x : X) :
    reparamVal ρ g t p x ∈ P := by
  have hp : (p : Fin k → ℝ) ∈ P := p.2
  have hinner := reparam_inner_mem hPc ρ g p x
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := unitInterval.nonneg t
  have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
  exact hPc hp hinner (by linarith) ht0 (by ring)
```

```lean
/-
Continuity of the inner sum jointly in `(p, x)`.
-/
lemma reparam_inner_continuous
    {P : Set (Fin k → ℝ)}
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) :
    Continuous (fun q : P × X => ∑ᶠ α, ρ α q.2 • ((g α q.1 : P) : Fin k → ℝ)) := by
  refine' continuous_finsum _ _;
  · fun_prop;
  · refine' ρ.locallyFinite.preimage_continuous _ |> fun h => h.subset fun i => _;
    exacts [ fun q => q.2, continuous_snd, fun q hq => by contrapose! hq; simp_all +decide [ Function.support ] ]
```

```lean
/-
`reparamVal` is continuous as a map `I × P × X → ℝᵏ`.
-/
lemma reparamVal_continuous
    {P : Set (Fin k → ℝ)}
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) :
    Continuous (fun z : I × P × X => reparamVal ρ g z.1 z.2.1 z.2.2) := by
  apply_rules [ Continuous.add, Continuous.smul, continuous_const, continuous_fst, continuous_snd.fst, continuous_snd.snd ];
  · fun_prop;
  · fun_prop;
  · fun_prop;
  · convert reparam_inner_continuous ρ g |> Continuous.comp <| continuous_snd
```

```lean
/-- The bundled reparametrisation `u : C(I × P × X, P)`. -/
noncomputable def reparamMap
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) :
    C(I × P × X, P) where
  toFun z := ⟨reparamVal ρ g z.1 z.2.1 z.2.2, reparamVal_mem hPc ρ g z.1 z.2.1 z.2.2⟩
  continuous_toFun := (reparamVal_continuous ρ g).subtype_mk _
```


and the three properties (i)–(iii) are verified in:

```lean
/-
**Structural assembly (continuous case).**  From a handle family with the face-preservation
and per-cell `≤ k` properties, the three conclusions of `reparam_exists` follow.
-/
set_option maxHeartbeats 1000000 in
theorem reparam_of_handles
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    [CompactSpace X]
    (U : ι → Set X)
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (f : C(P × X, T))
    (K : Subdivision P)
    (g : ι → C(P, P))
    (hface : ∀ α, ρ α = 0 ∨
        (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q))
    (hk : ∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ p p' : P,
          ((p : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((p' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          g α p = g α p') :
    ∃ u : C(I × P × X, P),
      (∀ p : P, ∀ x : X, u (0, p, x) = p) ∧
      (∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
          AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2))) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
          p ∈ Q → u (t, p, x) ∈ Q) := by
  refine' ⟨ reparamMap hPc ρ g, _, _, _ ⟩;
  · intro p x
    simp [reparamMap, reparamVal];
  · refine' ⟨ K, _ ⟩;
    intro D hD
    obtain ⟨A, hAcard, hAconst⟩ := hk D hD
    use A, hAcard
    intro q q' x hx
    simp [reparamMap, reparamVal];
    congr! 2;
    congr! 2;
    ext α; by_cases hα : α ∈ A <;> simp_all +decide [ PartitionOfUnity.IsSubordinate ] ;
    · exact Or.inr ( Classical.not_not.1 fun h => hx α hα <| hρ α <| subset_closure h );
    · exact Or.inl ( congr_arg ( fun p : P => p.val _ ) ( hAconst α hα _ _ _ _ q.2 q'.2 ) );
  · intro Q hQ t p x hpQ
    have hQc : Convex ℝ (Q.image (fun p : P => (p : Fin k → ℝ))) := by
      rcases hQ with ⟨ ⟨ S, hS ⟩, hQ ⟩;
      exact hS.symm ▸ convex_convexHull ℝ _
    have hpQc : (p : Fin k → ℝ) ∈ Q.image (fun p : P => (p : Fin k → ℝ)) := by
      exact Set.mem_image_of_mem _ hpQ
    have hsumc : (∑ᶠ α, ρ α x • ((g α p : P) : Fin k → ℝ)) ∈ Q.image (fun p : P => (p : Fin k → ℝ)) := by
      convert hQc.finsum_mem _ _ _;
      · exact fun α => ρ.nonneg α x;
      · convert ρ.sum_eq_one ( Set.mem_univ x ) using 1;
      · intro α hα; specialize hface α; aesop;
    obtain ⟨ q, hq, hq' ⟩ := hsumc;
    have := hQc hpQc ( Set.mem_image_of_mem _ hq ) ( show 0 ≤ 1 - ( t : ℝ ) by exact sub_nonneg.2 t.2.2 ) ( show 0 ≤ ( t : ℝ ) by exact t.2.1 ) ( by simp +decide ) ; aesop;

end FamiliesOfMapsB01
end Submission
```


It remains to construct a handle family. This splits into a trivial regime and
the genuine geometric construction. First, the finiteness of the active indices:

# Proposition 3.1
%%%
number := false
%%%

*Proposition 3.1* (finiteness of active indices)*.* _The set of $`\alpha` with
$`r_\alpha \not\equiv 0` is finite._

_Proof._ The supports of the $`r_\alpha` form a locally finite family of subsets of the
compact space $`X`; a locally finite family in a compact space has only finitely many
nonempty members. $`\blacksquare`

```lean
open Set unitInterval Geometry
open scoped Topology BigOperators
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X : Type*} [TopologicalSpace X]

/-- On a compact space, only finitely many functions of a partition of unity are
nonzero (the family of supports is locally finite, hence has finite nonempty part on a
compact space).  This is the finiteness used to reduce the handle construction to a
finite collection of *active* cover indices. -/
lemma activeIndices_finite [CompactSpace X]
    (ρ : PartitionOfUnity ι X univ) :
    {α | ρ α ≠ 0}.Finite := by
  have hfin : {α | (Function.support (ρ α)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  refine hfin.subset ?_
  intro α hα
  simp only [Set.mem_setOf_eq] at hα ⊢
  rw [Function.support_nonempty_iff]
  intro hcontra
  exact hα (by ext x; simp [hcontra])
```

Call these finitely many indices *active*, and let $`N` be their number.

# Proposition 3.3
%%%
number := false
%%%

*Proposition 3.3* (trivial regime)*.* _If $`N \le k`, a handle family exists._

_Proof._ If $`P = \emptyset` everything is vacuous (any subdivision of $`P` works, e.g.
the one from Theorem 7.1, and there are no points $`p` at which conditions must be
checked). Otherwise fix $`p_0 \in P`; take any subdivision $`K` of $`P` (Theorem 7.1), and
set $`g_\alpha := \mathrm{id}_P` for active $`\alpha` and $`g_\alpha :\equiv p_0` for
inactive $`\alpha`. Condition (a): active handles are the identity, which preserves
everything; inactive $`\alpha` have $`r_\alpha \equiv 0`. Condition (b): on every facet
take $`A` := the set of active indices, of size $`N \le k`; all other handles are
constant maps. $`\blacksquare`

```lean
/-- **Trivial regime of the handle family.** When the number of *active* cover indices is
at most `k`, a handle family exists with no geometry at all: take any subdivision, set every
active handle to the identity (which preserves all boundary subpolyhedra) and every inactive
handle to a constant map, and use the (size `≤ k`) set of active indices as the exceptional
set `A` on every cell.

The genuine Morrison–Walker difficulty is entirely in the complementary regime where there
are more than `k` active indices (see `PLAN.md`). -/
theorem handle_family_exists_of_card_active_le
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P) [CompactSpace X]
    (ρ : PartitionOfUnity ι X univ)
    (hcard : (activeIndices_finite ρ).toFinset.card ≤ k) :
    ∃ (K : Subdivision P) (g : ι → C(P, P)),
      (∀ α, ρ α = 0 ∨
        (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q)) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ p p' : P,
          ((p : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((p' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          g α p = g α p') := by
  classical
  rcases isEmpty_or_nonempty P with hPe | hPne
  · -- `P` empty: clause (b) is vacuous (there are no points `p : P`).
    refine ⟨(isPolyhedron_has_subdivision hP).some, fun _ => ContinuousMap.id P, ?_, ?_⟩
    · intro α
      exact Or.inr (fun Q hQ p _ => (hPe.false p).elim)
    · intro D hD
      exact ⟨∅, by simp, fun α _ p p' _ _ => (hPe.false p).elim⟩
  · -- `P` nonempty: active handles are the identity, inactive ones are constant.
    obtain ⟨p₀⟩ := hPne
    refine ⟨(isPolyhedron_has_subdivision hP).some,
      fun α => if ρ α = 0 then ContinuousMap.const P p₀ else ContinuousMap.id P, ?_, ?_⟩
    · intro α
      by_cases hα : ρ α = 0
      · exact Or.inl hα
      · refine Or.inr (fun Q hQ p hp => ?_)
        simp only [if_neg hα, ContinuousMap.id_apply]
        exact hp
    · intro D hD
      refine ⟨(activeIndices_finite ρ).toFinset, hcard, ?_⟩
      intro α hα p p' _ _
      have hρα : ρ α = 0 := by
        by_contra h
        exact hα ((activeIndices_finite ρ).mem_toFinset.mpr h)
      simp only [if_pos hρα, ContinuousMap.const_apply]
```

# Theorem 3.4
%%%
number := false
%%%

*Theorem 3.4* (main geometric input; proved in Steps 4–5, using the infrastructure
of Steps 7–8)*.* _If $`N > k`, a handle family exists._


The labelling family — the remaining geometric heart, constructed in the
{ref "quantile-labelling"}[quantile labelling chapter] — is fed through the
affine realization of the {ref "realization"}[realization chapter]:

```lean
/- **Existence of a handle family** with the face-preservation and per-cell `≤ k` properties.
This is the remaining purely-geometric input for the continuous case of Morrison–Walker B.0.1;
combined with `reparam_of_handles` it yields `reparam_exists`. -/

/-- **The remaining geometric heart (general-position labelling family).**  When there are
more than `k` active cover indices, there is a polyhedral subdivision `K` of `P` and a family
of vertex labellings `lbl` (constant maps for inactive indices) which are *face respecting*
on active indices and whose per-facet "mixing" is bounded by `k`.  Feeding these to
`handle_family_of_labellings` (via affine realization) produces the handle family.

This isolates the Morrison–Walker general-position construction: each active labelling sends
each vertex of `P` to itself, collapses to a single vertex away from a thin separating wall
network, and the `N > k` networks are placed in general position so that any closed cell
meets the walls of at most `k` of them. -/
theorem labellings_exist
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P) [CompactSpace X]
    (ρ : PartitionOfUnity ι X univ)
    (hcard : ¬ (activeIndices_finite ρ).toFinset.card ≤ k) :
    ∃ (K : Subdivision P) (lbl : ι → (Fin k → ℝ) → (Fin k → ℝ)),
      (∀ α, ∀ s ∈ K.complex.faces, ∀ q ∈ s, lbl α q ∈ P) ∧
      (∀ α, ρ α ≠ 0 → ∀ Q : Set (Fin k → ℝ), IsExtreme ℝ P Q →
          ∀ s ∈ K.complex.faces, ∀ q ∈ s, q ∈ Q → lbl α q ∈ Q) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
          ∀ α, α ∉ A → ∀ q ∈ D, ∀ q' ∈ D, lbl α q = lbl α q') := by
  refine quantile_labellings_exist hP (activeIndices_finite ρ).toFinset (fun α => ρ α ≠ 0)
    (fun α => ?_) hcard
  rw [Set.Finite.mem_toFinset]
  rfl
```

```lean
theorem handle_family_exists
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P) [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) :
    ∃ (K : Subdivision P) (g : ι → C(P, P)),
      (∀ α, ρ α = 0 ∨
        (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ p : P, p ∈ Q → g α p ∈ Q)) ∧
      (∀ D ∈ K.complex.facets, ∃ A : Finset ι, A.card ≤ k ∧
        ∀ α, α ∉ A → ∀ p p' : P,
          ((p : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          ((p' : Fin k → ℝ) ∈ convexHull ℝ (D : Set (Fin k → ℝ))) →
          g α p = g α p') := by
  classical
  -- The easy regime (`≤ k` active cover indices) is fully handled by
  -- `handle_family_exists_of_card_active_le`; only the genuine Morrison–Walker
  -- general-position construction (more than `k` active indices) remains.
  by_cases hcard : (activeIndices_finite ρ).toFinset.card ≤ k
  · exact handle_family_exists_of_card_active_le hP ρ hcard
  · obtain ⟨K, lbl, h1, h2, h3⟩ := labellings_exist hP ρ hcard
    obtain ⟨g, hfp, hcount, _⟩ := handle_family_of_labellings hP ρ K lbl h1 h2 h3
    exact ⟨K, g, hfp, hcount⟩

end FamiliesOfMapsB01
end Submission
```

Granting Theorem 3.4, Propositions 2.1 and 3.2 complete the proof of Theorem A.
