import RigidityAllD.Statements
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound

/-!
# The critical probability is below one

The percolation probability and the critical probability of `Statements.lean` are those of the
library, up to unfolding. Hence `p_c(d) < 1` for every `d ≥ 2`, and the range `p_c < p < 1` of the
main theorem is not empty.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace RigidityAllD

theorem lattice_eq_library (d : ℕ) : lattice d = LatticeProb.lattice d := rfl

theorem latticeBondLaw_eq_library (d : ℕ) (p : unitInterval) :
    latticeBondLaw d p = LatticeProb.Percolation.latticeBondLaw d p := rfl

theorem openGraph_eq_library {d : ℕ} (ω : Configuration d) :
    openGraph ω = LatticeProb.Percolation.openGraph ω := rfl

/-- The percolation probability is that of the library. -/
theorem theta_eq_library (d : ℕ) (p : unitInterval) :
    theta d p = LatticeProb.Percolation.theta d p := rfl

/-- The critical probability is that of the library. -/
theorem criticalProbability_eq_library (d : ℕ) [NeZero d] :
    criticalProbability d = LatticeProb.Percolation.criticalProbability d := rfl

/-- The critical probability is below one in every dimension at least two. -/
theorem criticalProbability_lt_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    criticalProbability d < 1 := by
  rw [criticalProbability_eq_library]
  exact Rigidity.Percolation.criticalProbability_lt_one d hd

end RigidityAllD

#print axioms RigidityAllD.criticalProbability_lt_one
