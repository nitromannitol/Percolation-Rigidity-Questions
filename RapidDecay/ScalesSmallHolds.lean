import RapidDecay.ScalesSmall
import RapidDecay.EstimatesTailOrigin

/-!
# The estimates about all vertices of a large ball

The tail of the minimal scale at the origin and the translation of the estimates are proved in the
imported files.
-/

namespace RigidityDecay

open LatticeProb.Percolation

/-- **M3.** The estimates hold about every vertex of a large ball with high probability. -/
theorem scalesSmall_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : ScalesSmall d p :=
  scalesSmall_of d hd p (estimatesTailOrigin_holds d hd p hpc hp1)

end RigidityDecay

#print axioms RigidityDecay.scalesSmall_holds
