/-
The statement `RegularAll` of `RapidDecay.PiecesRare`: large-scale regularity about the origin
holds almost surely. The regularity of harmonic functions and the sampling density of the cluster
come from two library statements, each above its own random scale. Both properties persist when
the scale is increased, so the larger of the two scales serves for both.
-/
import RapidDecay.PiecesRare
import PercolationClusterHomogenization.Proofs.Regularity.HigherOrderRegularityUnitBond
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-- The sampling density persists when the scale is increased. -/
theorem polynomialSamplingDensity_of_le (C : OpenComponent ω) {X Y κ κ₀ : ℝ} (hXY : X ≤ Y)
    (h : PolynomialSamplingDensity C X κ κ₀) : PolynomialSamplingDensity C Y κ κ₀ :=
  ⟨fun r hr => h.1 r (hXY.trans hr), fun m j hm => h.2 m j (hXY.trans hm)⟩

/-- The polynomial regularity persists when the scale is increased. -/
theorem componentPolynomialRegularityAt_of_le (C : OpenComponent ω) {k : ℕ} {X Y δ K : ℝ}
    (hXY : X ≤ Y) (h : ComponentPolynomialRegularityAt C k X δ K) :
    ComponentPolynomialRegularityAt C k Y δ K := by
  obtain ⟨hdown, hlift, hdecay⟩ := h
  refine ⟨fun u hu => ?_, fun p => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp⟩ := hdown u hu
    exact ⟨p, fun r hr => hp r (hXY.trans hr)⟩
  · obtain ⟨u, hu, hE⟩ := hlift p
    exact ⟨u, hu, fun r hr => hE r (hXY.trans hr)⟩
  · obtain ⟨w, hw, hN⟩ := hdecay R (by linarith) u hu
    exact ⟨w, hw, fun r hr hr' => hN r (hXY.trans hr) hr'⟩

theorem RegularAll_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : RegularAll d p := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨_, δ, _, _, hδ, _, K, hK, X₁, -, hX₁, -, hae₁⟩ :=
    higherOrderRegularity_unitBond_holds hd2 hpc
  obtain ⟨_, _, _, _, κ, κ₀, -, -, -, -, -, hκ, hκ₀, _, _, -, -, X₂, -, -, -, hae₂⟩ :=
    exists_higherRegularityInputs hd2 hpc hp1
  filter_upwards [hae₁, hae₂] with ω h1 h2 h
  exact ⟨max (X₁ ω) (X₂ ω), δ, κ, κ₀, K, (hX₁ ω).trans (le_max_left _ _), hδ, hκ, hκ₀, hK,
    polynomialSamplingDensity_of_le _ (le_max_right _ _) (h2 h).1,
    fun k => componentPolynomialRegularityAt_of_le _ (le_max_left _ _) ((h1.2 h).2 k)⟩

end RigidityDecay

#print axioms RigidityDecay.RegularAll_holds
