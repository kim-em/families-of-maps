import Mathlib
import ChallengeDeps
import Submission.Triangulation
import Submission.HandleConstruction
import Submission.Fine
import Submission.Quantile
import Submission.QuantileLabelling

/-!
# Existence of a Morrison–Walker handle family (the remaining geometric core)

After the structural assembly (`Submission/Handles.lean`), the only remaining content of the
continuous case of Morrison–Walker B.0.1 is the *existence* of a handle family:

a polyhedral subdivision `K` of `P` together with continuous self-maps `g : ι → C(P, P)` such that

* every handle that is ever active (`ρ α ≠ 0`) preserves each boundary subpolyhedron of `P`, and
* on every top cell of `K`, all but at most `k` of the handles are constant on that cell
  (the Morrison–Walker general-position bound).

This is the genuine geometric heart of the lemma (paper formula (B.1)): a fine subdivision with
finitely many general-position "handles", one per active cover index, each collapsing part of a
cell while fixing the boundary skeleton, arranged so at most `k` are active on any top cell.
-/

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
