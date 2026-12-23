import RapidDecay.Pieces
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import Rigidity.Proofs.Green.GreenColumnHolds

/-!
# The four inputs that are theorems of the two libraries

The unique infinite cluster, the potential of a source with finite support, the corrected planes,
and the functions of order zero.
-/

namespace RigidityDecay

open MeasureTheory Filter
open scoped Topology Classical
open LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ}

theorem uniqueCluster_holds (d : ℕ) [NeZero d] (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) : UniqueCluster d p := by
  have h1 := Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt
    d p hpc
  have h2 := (mem_ae_iff_prob_eq_one (μ := latticeBondLaw d p)
    (measurableSet_uniqueInfiniteComponentEvent d)).mpr h1
  exact h2

theorem planeInput_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : PlaneInput d p :=
  Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds d (by omega) p hpc hp1

theorem orderZeroConst_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : OrderZeroConst d p := by
  obtain ⟨s₃, θ₃, C₃, -, -, -, X₀, -, -, -, -, hae⟩ :=
    armstrongDarioOrderZero_holds d (by omega) p hpc hp1
  filter_upwards [hae] with ω hL h q hq
  obtain ⟨-, hL'⟩ := hL
  obtain ⟨hfin, hrank, -⟩ := hL' h
  obtain ⟨c, hc⟩ := harmonicGrowthSpace_zero_eq_const _ hfin hrank q hq
  exact ⟨c, fun x => congrFun hc x⟩

theorem potentialExists_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : PotentialExists d p := by
  have hd2 : 2 ≤ d := by omega
  have hcol := ae_all_iff.mpr fun y : Vertex d =>
    Rigidity.Green.supercriticalBondGreenColumnExistence_holds d hd2 p hpc hp1 y
  filter_upwards [hcol] with ω hω h f hf
  have hg : ∀ y : uniqueInfiniteComponent h, ∃ g : uniqueInfiniteComponent h → ℝ,
      IsGreenColumn d hd2 (uniqueInfiniteComponent h) y g :=
    fun y => (hω y.val h y.property).exists
  choose g hg using hg
  refine ⟨fun x => ∑ y ∈ hf.toFinset, f y * g y x, fun x => ?_, ?_⟩
  · have hlap : componentLaplacian (uniqueInfiniteComponent h)
          (fun x => ∑ y ∈ hf.toFinset, f y * g y x) x =
        ∑ y ∈ hf.toFinset, f y * componentLaplacian (uniqueInfiniteComponent h) (g y) x := by
      unfold componentLaplacian
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
      exact Finset.sum_comm
    have hterm : ∀ y ∈ hf.toFinset,
        f y * componentLaplacian (uniqueInfiniteComponent h) (g y) x =
          if x = y then -f y else 0 := by
      intro y _
      have h1 := (hg y).1 x
      have h2 : componentLaplacian (uniqueInfiniteComponent h) (g y) x =
          -(if x = y then (1 : ℝ) else 0) := by rw [← h1, neg_neg]
      rw [h2]
      split <;> simp
    rw [hlap, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    split
    · rw [neg_neg]
    · next hx =>
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
      rw [neg_zero, hx]
  · have hsmall : ∀ y : uniqueInfiniteComponent h, Tendsto (g y) cofinite (𝓝 0) := by
      intro y
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨R, -, hR⟩ := (hg y).2.2 hd (ε / 2) (by positivity)
      rw [eventually_cofinite]
      refine (componentEuclideanBall (uniqueInfiniteComponent h) 0 R).finite_toSet.subset
        fun x hx => ?_
      have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
        ext i
        show (((0 : Vertex d) i : ℤ) : ℝ) = 0
        simp
      rw [Finset.mem_coe, mem_componentEuclideanBall, h0, dist_zero_right]
      by_contra hle
      refine hx ?_
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hR x (not_lt.mp hle)) (by linarith)
    have := tendsto_finsetSum hf.toFinset fun y _ => (hsmall y).const_mul (f y)
    simpa [VanishesAtInfinity] using this

end RigidityDecay

#print axioms RigidityDecay.uniqueCluster_holds
#print axioms RigidityDecay.planeInput_holds
#print axioms RigidityDecay.orderZeroConst_holds
#print axioms RigidityDecay.potentialExists_holds
