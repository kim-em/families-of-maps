import Mathlib
import ChallengeDeps

/-!
# Structural assembly of the Morrison–Walker reparametrisation from a handle family

This file proves the **structural / analytic core** of Morrison–Walker B.0.1, isolating the
remaining purely-geometric content into a single hypothesis.

Given:
* a convex parameter polytope `P ⊆ ℝᵏ`,
* a partition of unity `ρ` (on the compact `X`) subordinate to the open cover `U`,
* a polyhedral subdivision `K` of `P`,
* a family of continuous self-maps `g : ι → C(P, P)` ("handles"),

such that

* **(face preservation)** every handle `g α` that is ever active (`ρ α ≠ 0`) maps each boundary
  subpolyhedron `Q` of `P` into itself, and
* **(general position / `≤ k`)** on every top cell `D` of `K`, all but at most `k` of the handles
  are *constant on that cell*,

the Morrison–Walker reparametrisation
  `u (t, p, x) := (1 - t) • p + t • ∑ᶠ α, ρ α x • g α p`
exists as a continuous map `I × P × X → P` and satisfies the three conclusions of
`reparam_exists` (starts at the identity, is adapted on each cell, and preserves boundary faces).

The convex combination lands in `P` because `∑ᶠ α, ρ α x = 1` and each `g α p ∈ P`
(`Convex.finsum_mem`); continuity is `PartitionOfUnity.continuous_finsum_smul`; adaptation holds
because for `x` outside the `≤ k` active cover sets the partition kills the non-constant handles,
leaving `u (1, ·, x)` constant on the cell.
-/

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

/-- The inner convex combination lands in `P`. -/
lemma reparam_inner_mem
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) (p : P) (x : X) :
    (∑ᶠ α, ρ α x • ((g α p : P) : Fin k → ℝ)) ∈ P := by
  refine Convex.finsum_mem hPc (fun i => ρ.nonneg i x) (ρ.sum_eq_one (mem_univ x)) ?_
  intro α _
  exact (g α p).2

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

/-- The bundled reparametrisation `u : C(I × P × X, P)`. -/
noncomputable def reparamMap
    {P : Set (Fin k → ℝ)} (hPc : Convex ℝ P)
    (ρ : PartitionOfUnity ι X univ) (g : ι → C(P, P)) :
    C(I × P × X, P) where
  toFun z := ⟨reparamVal ρ g z.1 z.2.1 z.2.2, reparamVal_mem hPc ρ g z.1 z.2.1 z.2.2⟩
  continuous_toFun := (reparamVal_continuous ρ g).subtype_mk _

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