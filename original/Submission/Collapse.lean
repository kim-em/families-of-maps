import Mathlib
import ChallengeDeps

/-!
# Towards face-preserving collapse handles (Morrison–Walker B.0.1, `> k` regime)

This file begins the genuine remaining geometric core: building *face-preserving collapse
maps* on a polytope `P ⊆ ℝᵏ`.  The cleanest concrete route uses, on each simplex `σ` of a
subdivision, the continuous barycentric-coordinate affine maps `AffineBasis.coord`, and glues
the per-simplex affine realizations of a face-respecting vertex labelling into a global
continuous self-map of `P`.

This is foundational infrastructure that does not yet exist in Mathlib.  We start with the
single-simplex case, where the affine extension of a vertex map is automatically continuous.
-/

open Set Finset
open scoped Topology BigOperators

namespace Submission
namespace FamiliesOfMapsB01Collapse

variable {k : ℕ}

/-
The affine extension over a single affinely-independent simplex is continuous:
for an `AffineBasis` `b` of (the affine span of) a simplex and any target assignment
`g : ι → ℝᵏ`, the map `q ↦ Σ_i (b.coord i q) • g i` is continuous.
-/
lemma continuous_affine_realization
    {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ (Fin k → ℝ)) (g : ι → (Fin k → ℝ)) :
    Continuous (fun q : (Fin k → ℝ) => ∑ i, (b.coord i q) • g i) := by
  convert ( continuous_finset_sum Finset.univ fun i _ => ( b.coord i ).continuous_of_finiteDimensional.smul continuous_const );
  · infer_instance;
  · exact fun _ _ => inferInstance

end FamiliesOfMapsB01Collapse
end Submission