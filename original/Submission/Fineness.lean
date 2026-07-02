import Mathlib
import ChallengeDeps
import Submission.Barycentric

/-!
# Fineness of the barycentric subdivision

The Morrison–Walker handle construction needs a subdivision of `P` in which each top simplex
contains **at most one extreme point of `P`** (a "P-vertex").  The barycentric subdivision
already has this property: a barycentric face is the centroid-image of a strict `⊆`-chain of
faces of `K`, and the only centroid that can be an extreme point of `P` is the centroid of a
*singleton* face `{v}` (centroids of faces with `≥ 2` vertices are proper convex combinations,
hence never extreme).  A strict chain has at most one singleton, so each barycentric face has
at most one extreme-point vertex.
-/

open Geometry Set
open scoped BigOperators Classical
open _root_.FamiliesOfMapsB01
open Submission.FamiliesOfMapsB01Bary

namespace Submission
namespace FamiliesOfMapsB01

variable {k : ℕ}

/-
The centroid of a face with at least two vertices is **not** an extreme point of any
convex set `P` containing the face: it is a convex combination, with strictly positive
weights, of two distinct points of `P`.
-/
lemma centroid_not_extreme_of_card_ge_two
    {P : Set (Fin k → ℝ)} (hPconv : Convex ℝ P)
    {σ : Finset (Fin k → ℝ)} (hσP : (σ : Set (Fin k → ℝ)) ⊆ P)
    (hcard : 2 ≤ σ.card)
    (hindep : AffineIndependent ℝ ((↑) : σ → (Fin k → ℝ))) :
    Finset.centroid ℝ σ id ∉ Set.extremePoints ℝ P := by
  intro h;
  -- Write c = weighted average of q andcentroid(σ.erase q), both ∈ P, with strictly positive weights. Let q be any vertex of σ.
  obtain ⟨q, hq⟩ : ∃ q ∈ σ, q ≠ Finset.centroid ℝ (σ.erase q) id := by
    contrapose! hindep;
    -- If every vertex of σ is equal to the centroid of the rest, then σ is a degenerate simplex.
    have h_degenerate : ∀ q ∈ σ, q = Finset.centroid ℝ σ id := by
      intro q hq
      have h_eq : q = Finset.centroid ℝ (σ.erase q) id := hindep q hq
      have h_eq' : Finset.centroid ℝ σ id = (1 / σ.card : ℝ) • q + ((σ.card - 1) / σ.card : ℝ) • Finset.centroid ℝ (σ.erase q) id := by
        rw [ Finset.centroid_def, Finset.centroid_def ];
        rw [ Finset.affineCombination_eq_linear_combination, Finset.affineCombination_eq_linear_combination ];
        · rw [ ← Finset.insert_erase hq, Finset.sum_insert ( Finset.notMem_erase _ _ ) ] ; norm_num [ Finset.card_erase_of_mem hq, sub_div, ne_of_gt ( zero_lt_two.trans_le hcard ) ] ; ring;
          simp +decide [ Finset.smul_sum, smul_smul, mul_comm, ne_of_gt ( show 0 < σ.card - 1 from Nat.sub_pos_of_lt hcard ) ];
        · simp +decide [ Finset.centroidWeights, Finset.sum_ite, Finset.filter_ne', Finset.filter_eq', hq ];
          rw [ mul_inv_cancel₀ ( Nat.cast_ne_zero.mpr ( Nat.sub_ne_zero_of_lt hcard ) ) ];
        · simp +decide [ Finset.centroidWeights, Finset.sum_const, nsmul_eq_mul, ne_of_gt ( zero_lt_two.trans_le hcard ) ];
      rw [ h_eq', ← h_eq ];
      rw [ ← add_smul ] ; ring_nf ; norm_num [ show σ.card ≠ 0 by linarith ];
    exact absurd ( Finset.card_le_one.mpr fun x hx y hy => by rw [ h_degenerate x hx, h_degenerate y hy ] ) ( by linarith );
  have h_convex_comb : Finset.centroid ℝ σ id = (1 / σ.card : ℝ) • q + ((σ.card - 1) / σ.card : ℝ) • Finset.centroid ℝ (σ.erase q) id := by
    simp +decide [ Finset.centroid, Finset.sum_erase, hq.1 ];
    simp +decide [ Finset.affineCombination, Finset.centroidWeights, hq.1 ];
    simp +decide [ ← Finset.smul_sum, ← Finset.sum_smul, Nat.cast_sub ( show 1 ≤ σ.card from by linarith ), sub_div, ne_of_gt ( show 0 < σ.card from by linarith ) ];
    simp +decide [ sub_smul, smul_sub, ← smul_assoc, ne_of_gt ( show 0 < ( σ.card : ℝ ) from by positivity ), ne_of_gt ( show 0 < ( σ.card - 1 : ℝ ) from by exact sub_pos.mpr ( Nat.one_lt_cast.mpr hcard ) ) ];
    field_simp;
    rw [ show ( σ.card - 1 : ℝ ) / ( σ.card * ( σ.card - 1 ) ) = 1 / σ.card by rw [ div_eq_div_iff ] <;> nlinarith [ show ( σ.card : ℝ ) ≥ 2 by norm_cast ] ] ; ring;
  have h_convex_comb : Finset.centroid ℝ σ id ∈ openSegment ℝ q (Finset.centroid ℝ (σ.erase q) id) := by
    rw [h_convex_comb];
    refine' ⟨ 1 / σ.card, ( σ.card - 1 ) / σ.card, _, _, _ ⟩ <;> norm_num;
    · exact ⟨ q, hq.1 ⟩;
    · exact div_pos ( sub_pos.mpr ( Nat.one_lt_cast.mpr hcard ) ) ( Nat.cast_pos.mpr ( pos_of_gt hcard ) );
    · rw [ inv_eq_one_div, ← add_div, div_eq_iff ] <;> linarith [ show ( σ.card : ℝ ) ≥ 2 by norm_cast ];
  have h_convex_comb : q ∈ P ∧ Finset.centroid ℝ (σ.erase q) id ∈ P := by
    have h_convex_comb : Finset.centroid ℝ (σ.erase q) id ∈ convexHull ℝ (σ.erase q : Set (Fin k → ℝ)) := by
      convert Finset.centroid_mem_convexHull _ _;
      · infer_instance;
      · exact Finset.card_pos.mp ( by rw [ Finset.card_erase_of_mem hq.1 ] ; omega );
    exact ⟨ hσP hq.1, convexHull_min ( fun x hx => hσP <| Finset.mem_of_mem_erase hx ) hPconv h_convex_comb ⟩;
  have := h.2 h_convex_comb.1 h_convex_comb.2 ‹_›;
  norm_num [ ← this ] at *;
  tauto

/-
In a barycentric face, at most one vertex is an extreme point of `P`.
-/
lemma baryFace_extreme_card_le_one
    (K : SimplicialComplex ℝ (Fin k → ℝ))
    {P : Set (Fin k → ℝ)} (hPconv : Convex ℝ P)
    (hsub : ∀ σ ∈ K.faces, (σ : Set (Fin k → ℝ)) ⊆ P)
    {s : Finset (Fin k → ℝ)} (hs : s ∈ baryFaces K) :
    (s.filter (fun v => v ∈ Set.extremePoints ℝ P)).card ≤ 1 := by
  obtain ⟨ ch, hch₁, hch₂, hch₃, rfl ⟩ := hs;
  -- A vertex v ∈ s is the centroid of some σ ∈ ch. By centroid_not_extreme_of_card_ge_two (with σ ⊆ P from hsub since σ ∈ K.faces, and σ affinely independent from K.indep), if |σ| ≥ 2 then centroid σ is NOT an extreme point of P.
  have h_extreme_vertex : ∀ v ∈ ch.image (fun σ => Finset.centroid ℝ σ id), v ∈ Set.extremePoints ℝ P → ∃ σ ∈ ch, σ.card = 1 ∧ v = Finset.centroid ℝ σ id := by
    intro v hv hv_extreme
    obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ ∈ ch, v = Finset.centroid ℝ σ id := by
      aesop;
    by_cases hσ_card : 2 ≤ σ.card;
    · exact False.elim <| hv_extreme.2 |> fun h => centroid_not_extreme_of_card_ge_two hPconv ( hsub σ <| hch₁ hσ₁ ) hσ_card ( K.indep <| hch₁ hσ₁ ) <| by aesop;
    · exact ⟨ σ, hσ₁, le_antisymm ( not_lt.mp hσ_card ) ( Finset.card_pos.mpr ( by have := K.nonempty_of_mem_faces ( hch₁ hσ₁ ) ; aesop ) ), hσ₂ ⟩;
  -- Since ch is a chain under ⊆, it contains at most one singleton: two distinct singletons {a}, {b} are ⊆-incomparable, contradicting IsChain.
  have h_singleton_chain : ∀ σ₁ σ₂, σ₁ ∈ ch → σ₂ ∈ ch → σ₁.card = 1 → σ₂.card = 1 → σ₁ = σ₂ := by
    intros σ₁ σ₂ hσ₁ hσ₂ hσ₁_card hσ₂_card
    have h_singleton : ∃ a, σ₁ = {a} := by
      exact Finset.card_eq_one.mp hσ₁_card
    have h_singleton' : ∃ b, σ₂ = {b} := by
      exact Finset.card_eq_one.mp hσ₂_card
    obtain ⟨a, ha⟩ := h_singleton
    obtain ⟨b, hb⟩ := h_singleton';
    cases hch₂.total hσ₁ hσ₂ <;> aesop;
  refine' Finset.card_le_one.mpr _;
  grind

end FamiliesOfMapsB01
end Submission