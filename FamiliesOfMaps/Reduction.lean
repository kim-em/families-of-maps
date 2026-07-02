import VersoManual
import Mathlib
import FamiliesOfMaps.Statement
import FamiliesOfMaps.HandleFamilies
import FamiliesOfMaps.BiLipSlice
import FamiliesOfMaps.LipschitzPOU
import FamiliesOfMaps.BiLipReparam

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "2. Reduction to a Reparametrization" =>
%%%
tag := "reduction"
file := some "reduction"
number := false
%%%

Every homotopy $`F` we construct has the special form
$`F(t,p,x) = f(u(t,p,x), x)` for a continuous reparametrization
$`u : [0,1]\times P \times X \to P` of the parameter polyhedron. This chapter
performs the clean structural reduction: all four conclusions of Theorem A follow
formally from three properties of $`u`, and likewise all seven conclusions of
Theorem B. The *existence* of such a $`u` is the geometric core, stated here and
proved in {ref "part-2"}[Part II] and {ref "part-3"}[Part III].

```lean
open Set unitInterval Geometry
open scoped Topology
open _root_.FamiliesOfMapsB01

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ} {ι X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
```


The geometric core of the continuous case — everything that Part II provides —
is the following existence statement. (Its two inputs, `handle_family_exists` and
`reparam_of_handles`, are Theorem 3.4 and Proposition 3.2 in the
{ref "handle-families"}[handle families chapter].)

```lean
/-- **Geometric core of the continuous case (the one remaining hard input).**

There is a continuous reparametrisation `u : I × P × X → P` of the parameter polytope
which starts at the identity, makes `f` adapted to `U` on each cell of some polyhedral
subdivision of `P`, and maps every boundary subpolyhedron of `P` into itself.

This is the Morrison–Walker general-position handle construction (formula (B.1)). -/
theorem reparam_exists
    {P : Set (Fin k → ℝ)} (hP : IsPolyhedron P)
    [CompactSpace X]
    (U : ι → Set X) (hUopen : ∀ α, IsOpen (U α))
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (f : C(P × X, T)) :
    ∃ u : C(I × P × X, P),
      (∀ p : P, ∀ x : X, u (0, p, x) = p) ∧
      (∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
          AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2))) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
          p ∈ Q → u (t, p, x) ∈ Q) := by
  have hPc : Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _
  obtain ⟨K, g, hface, hk⟩ := handle_family_exists hP U hUopen ρ hρ
  exact reparam_of_handles hPc U ρ hρ f K g hface hk
```

# Proposition 2.1
%%%
number := false
%%%

*Proposition 2.1.* _Suppose $`u : [0,1]\times P \times X \to P` is continuous and:_

  (i) $`u(0,p,x) = p` for all $`p, x`;

  (ii) _there is a subdivision $`K` of $`P` such that for every facet $`D` of $`K`, the
  family $`(p,x) \mapsto f(u(1,p,x),x)`, restricted to $`\operatorname{conv}(D) \times X`, is adapted to $`\mathcal U` with constant $`k`;_

  (iii) ($`u` is *face-preserving*) _for every boundary subpolyhedron $`Q` of $`P`: if
  $`p \in Q` then $`u(t,p,x) \in Q` for all $`t, x`._

_Then $`F(t,p,x) := f(u(t,p,x),x)` satisfies conclusions (1)–(4) of Theorem A._

_Proof._ $`F` is continuous as a composition of continuous maps. (1) is immediate from
(i). (2) is exactly (ii). For (3), suppose $`f` is supported on $`S` and $`x \notin S`;
then $`f(q,x) = f(q',x)` for _all_ $`q, q' \in P`, in particular for $`q = u(t,p,x)` and
$`q' = u(t',p',x)`; so $`F` is supported on $`S` — note this uses nothing about $`u`
beyond its taking values in $`P`. For (4), suppose $`f|_{Q \times X}` is supported on
$`S'` and $`x \notin S'`; given $`(t,p)` and $`(t',p')` with $`p, p' \in Q`, property (iii)
puts $`u(t,p,x)` and $`u(t',p',x)` in $`Q`, where the support hypothesis applies and gives
$`f(u(t,p,x),x) = f(u(t',p',x),x)`. $`\blacksquare`

```lean
/-- **Structural reduction, continuous case.** Given the geometric core `reparam_exists`,
the four conjuncts of the continuous benchmark conclusion follow. -/
theorem continuous_of_reparam
    {P : Set (Fin k → ℝ)} [CompactSpace X]
    (U : ι → Set X)
    (f : C(P × X, T))
    (u : C(I × P × X, P))
    (hu0 : ∀ p : P, ∀ x : X, u (0, p, x) = p)
    (hadapt : ∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
        AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2)))
    (huface : ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
        p ∈ Q → u (t, p, x) ∈ Q) :
    ∃ F : C(I × P × X, T),
      (∀ p : P, ∀ x : X, F (0, p, x) = f (p, x)) ∧
      (∃ K : Subdivision P,
         ∀ D ∈ K.complex.facets,
            AdaptedTo U k
              (fun q : closedCell P D × X => F (1, q.1.1, q.2))) ∧
      (∀ S : Set X, Supported (f := f.toFun) S →
          Supported (fun q : (I × P) × X => F (q.1.1, q.1.2, q.2)) S) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q →
        ∀ S' : Set X,
          Supported (fun q : Q × X => f (q.1.1, q.2)) S' →
            Supported (fun q : (I × Q) × X => F (q.1.1, q.1.2.1, q.2)) S') := by
  refine ⟨⟨fun z => f (u z, z.2.2), ?_⟩, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro p x; simp [hu0 p x]
  · exact hadapt
  · intro S hS p p' x hx
    simp only [ContinuousMap.coe_mk]
    exact hS _ _ _ hx
  · intro Q hQ S' hS' p p' x hx
    simp only [ContinuousMap.coe_mk]
    have h1 : u (p.1, p.2.1, x) ∈ Q := huface Q hQ p.1 p.2.1 x p.2.2
    have h2 : u (p'.1, p'.2.1, x) ∈ Q := huface Q hQ p'.1 p'.2.1 x p'.2.2
    exact hS' ⟨_, h1⟩ ⟨_, h2⟩ x hx
```

So it remains to construct $`u` satisfying (i)–(iii). Note that (iii) is the only place
the extremality condition on boundary subpolyhedra is used, and it is used through
convexity: we will keep $`u(t,p,x)` a convex combination of points of $`Q`.

# 9.1 Reduction, again
%%%
number := false
%%%

As in Step 2, we seek a continuous reparametrization $`u` with properties (i)–(iii) of
Proposition 2.1, now together with homeomorphisms $`\mathrm{Slice}(t,p) : X \to T`
satisfying $`f(u(t,p,x),x) = \mathrm{Slice}(t,p)(x)`, all of them and all their
inverses $`L'`-Lipschitz for a single $`L'`. Setting $`F(t,p,x) := f(u(t,p,x),x)` then
yields conclusions (1)–(7) of Theorem B: (1), (3), (4), (5) exactly as in Proposition
2.1, and (2), (6), (7) verbatim from the properties of $`\mathrm{Slice}`.

Again split on $`N`, the number of active indices.

*Easy regime ($`N \le k`).* Take $`u(t,p,x) := p`, the identity reparametrization,
and $`\mathrm{Slice}(t,p) := \mathrm{slice}(p)`. Properties (i), (iii) and the slice
identity are trivial; the slices are $`L`-bi-Lipschitz homeomorphisms by hypothesis.
For adaptation, take any subdivision (Theorem 7.1) and, on every facet, the
exceptional set $`A :=` the active indices, $`|A| = N \le k`; the sets
$`\{U_\alpha\}_{\alpha \in A}` *cover $`X`*: at every $`x`,
$`\sum_\alpha r_\alpha(x) = 1` forces some active $`\alpha` with $`r_\alpha(x) \ne 0`,
and then $`x \in \operatorname{supp}(r_\alpha) \subseteq U_\alpha`. So there are no
points $`x \notin \bigcup_{\alpha \in A} U_\alpha` at all, and the support condition
holds vacuously.


Formally, the easy regime is dispatched inside the existence theorem itself,
whose main regime (more than $`k` active indices) is
`reparam_biLip_exists_gt`, proved in the
{ref "bilip-reparam"}[bi-Lipschitz reparametrization chapter]:

```lean
/-- **Geometric core of the bi-Lipschitz case (the one remaining hard input).**

The same reparametrisation as in `reparam_exists`, but now additionally bundling each
time slice `x ↦ f (u (t,p,x), x)` as a homeomorphism `Slice (t,p) : X ≃ₜ T` that is
bi-Lipschitz with a uniform constant `L'`.  This is the bi-Lipschitz variant of the
Morrison–Walker construction: the slices stay homeomorphisms because the normal
derivative `∂u/∂x` is kept small (the cell decompositions are taken fine enough), so
the chain rule keeps each `F (t,p,·)` a bi-Lipschitz homeomorphism. -/
theorem reparam_biLip_exists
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
    (hf_slice_inv : ∀ p : P, LipschitzWith L (slice p).symm) :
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
  by_cases hcard : (activeIndices_finite ρ).toFinset.card ≤ k
  · -- Easy regime: at most `k` active cover indices.  The identity reparametrisation
    -- already works: adaptation is vacuous because the active sets cover `X`, and each
    -- slice is exactly `slice p`, which is uniformly bi-Lipschitz with constant `L`.
    have hcover : ∀ x : X, ∃ α ∈ (activeIndices_finite ρ).toFinset, x ∈ U α := by
      intro x
      have hsum : ∑ᶠ α, ρ α x = 1 := ρ.sum_eq_one (Set.mem_univ x)
      have hne : ∃ α, ρ α x ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have hz : ∑ᶠ α, ρ α x = 0 := by simp only [hcon, finsum_zero]
        rw [hsum] at hz
        exact one_ne_zero hz
      obtain ⟨α, hα⟩ := hne
      have hαf : ρ α ≠ 0 := fun h => hα (by simp [h])
      refine ⟨α, (Set.Finite.mem_toFinset _).mpr hαf, ?_⟩
      exact hρ α (subset_closure (Function.mem_support.mpr hα))
    refine ⟨⟨fun z => z.2.1, by fun_prop⟩, L, fun tp => slice tp.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x; rfl
    · intro t p x; exact h_slice_eq p x
    · refine ⟨(isPolyhedron_has_subdivision hP).some, ?_⟩
      intro D hD
      refine ⟨(activeIndices_finite ρ).toFinset, hcard, ?_⟩
      intro q q' x hx
      exfalso
      obtain ⟨α, hαA, hxα⟩ := hcover x
      exact hx (Set.mem_biUnion hαA hxα)
    · intro Q hQ t p x hp; exact hp
    · intro tp
      have hp : LipschitzWith L (fun x => f.toFun (tp.2, x)) := by
        simpa using hf_joint.comp (LipschitzWith.prodMk_left tp.2)
      have hfun : (fun x => f.toFun (tp.2, x)) = (slice tp.2 : X → T) := by
        funext x; exact h_slice_eq tp.2 x
      rw [hfun] at hp
      exact hp
    · intro tp; exact hf_slice_inv tp.2
  · exact reparam_biLip_exists_gt hP U hUopen ρ hρ f slice h_slice_eq L hf_joint hf_slice_inv hcard
```


The structural reduction for the seven conclusions of Theorem B is exactly as in
Proposition 2.1, with the two slice conclusions carried over verbatim:

```lean
/-- **Structural reduction, bi-Lipschitz case.** Given the geometric core
`reparam_biLip_exists`, the seven conjuncts of the bi-Lipschitz benchmark conclusion
follow. -/
theorem biLipschitz_of_reparam
    {X T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace X]
    {P : Set (Fin k → ℝ)} {ι : Type*}
    (U : ι → Set X)
    (f : C(P × X, T))
    (u : C(I × P × X, P))
    (L' : NNReal) (Slice : I × P → (X ≃ₜ T))
    (hu0 : ∀ p : P, ∀ x : X, u (0, p, x) = p)
    (hsliceEq : ∀ t : I, ∀ p : P, ∀ x : X, f (u (t, p, x), x) = Slice (t, p) x)
    (hadapt : ∃ K : Subdivision P, ∀ D ∈ K.complex.facets,
        AdaptedTo U k (fun q : closedCell P D × X => f (u (1, q.1.1, q.2), q.2)))
    (huface : ∀ Q : Set P, IsBoundarySubpolyhedron Q → ∀ t : I, ∀ p : P, ∀ x : X,
        p ∈ Q → u (t, p, x) ∈ Q)
    (hLip : ∀ tp : I × P, LipschitzWith L' (Slice tp))
    (hLipinv : ∀ tp : I × P, LipschitzWith L' (Slice tp).symm) :
    ∃ F : C(I × P × X, T), ∃ L'' : NNReal, ∃ Slice' : I × P → (X ≃ₜ T),
      (∀ p : P, ∀ x : X, F (0, p, x) = f (p, x)) ∧
      (∀ t : I, ∀ p : P, ∀ x : X, F (t, p, x) = Slice' (t, p) x) ∧
      (∃ K : Subdivision P,
         ∀ D ∈ K.complex.facets,
            AdaptedTo U k
              (fun q : closedCell P D × X => F (1, q.1.1, q.2))) ∧
      (∀ S : Set X, Supported (f := f.toFun) S →
          Supported (fun q : (I × P) × X => F (q.1.1, q.1.2, q.2)) S) ∧
      (∀ Q : Set P, IsBoundarySubpolyhedron Q →
        ∀ S' : Set X,
          Supported (fun q : Q × X => f (q.1.1, q.2)) S' →
            Supported (fun q : (I × Q) × X => F (q.1.1, q.1.2.1, q.2)) S') ∧
      (∀ tp : I × P, LipschitzWith L'' (Slice' tp)) ∧
      (∀ tp : I × P, LipschitzWith L'' (Slice' tp).symm) := by
  refine ⟨⟨fun z => f (u z, z.2.2), by fun_prop⟩, L', Slice, ?_, ?_, hadapt, ?_, ?_, hLip, hLipinv⟩
  · intro p x; simp [hu0 p x]
  · intro t p x; simp only [ContinuousMap.coe_mk]; exact hsliceEq t p x
  · intro S hS p p' x hx; simp only [ContinuousMap.coe_mk]; exact hS _ _ _ hx
  · intro Q hQ S' hS' p p' x hx
    simp only [ContinuousMap.coe_mk]
    exact hS' ⟨_, huface Q hQ p.1 p.2.1 x p.2.2⟩ ⟨_, huface Q hQ p'.1 p'.2.1 x p'.2.2⟩ x hx

end FamiliesOfMapsB01
end Submission
```
