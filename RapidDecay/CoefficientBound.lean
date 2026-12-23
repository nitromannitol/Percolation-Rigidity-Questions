import RapidDecay.PiecesRare
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumNorm
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero

/-!
# Coefficients and continuum norm of a polynomial, bounded by its norm on the cluster

On a large ball the sampling of polynomials on the cluster controls the continuum norm, and the
continuum norm controls the rescaled coefficients.
-/

namespace RigidityDecay

open LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity

theorem coefficientBound_holds (d : ℕ) (hd : 3 ≤ d) : CoefficientBound d := by
  haveI : NeZero d := ⟨by omega⟩
  intro ω h hreg k
  obtain ⟨X, δ, κ, κ₀, Kr, hX, -, hκ, hκ₀, -, hdens, -⟩ := hreg
  obtain ⟨B, K, hB, hK, hnorm⟩ :=
    exists_continuumBallSeminorm_polynomial_le_clusterBallVolumeL2 d k hκ hκ₀
  obtain ⟨C₁, hC₁, hcoef⟩ := exists_continuumScaledCoefficients_le (d := d) k
  have hBX : 1 ≤ B * X := one_le_mul_of_one_le_of_one_le hB hX
  refine ⟨max (K * 5 ^ d) (C₁ * (K * 5 ^ d)), B * X, hBX, fun P hP r hr => ?_⟩
  have hr1 : 1 ≤ r := hBX.trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hXr : X ≤ r := (le_mul_of_one_le_left (zero_le_one.trans hX) hB).trans hr
  have hmax : max X 1 = X := max_eq_left hX
  -- the continuum norm is bounded by the norm on the cluster
  have hcont : continuumBallSeminorm 0 r (continuumPolynomial P) ≤
      K * 5 ^ d * componentBallL2 (uniqueInfiniteComponent h) 0 r
        (restrictContinuumPolynomial (uniqueInfiniteComponent h) P) := by
    have h1 := hnorm (uniqueInfiniteComponent h) (M := X) (R := r) (by rwa [hmax])
      (hdens.1 r hXr) hdens.2 P hP
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (clusterBallVolumeL2_le_five_pow (uniqueInfiniteComponent h) hr1 _) hK.le
  have hN : 0 ≤ componentBallL2 (uniqueInfiniteComponent h) 0 r
      (restrictContinuumPolynomial (uniqueInfiniteComponent h) P) :=
    componentBallL2_nonneg _ _ _ _
  refine ⟨fun m => ?_, hcont.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)⟩
  -- the coefficients are bounded by the continuum norm
  by_cases hm : MvPolynomial.coeff m P = 0
  · rw [hm, abs_zero, zero_mul]
    exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hN
  have hmk : ∀ i, m i < k + 1 := by
    intro i
    have h1 : m i ≤ m.sum fun _ e => e := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    have h2 : (m.sum fun _ e => e) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)
    omega
  set a : Fin d → Fin (k + 1) := fun i => ⟨m i, hmk i⟩ with ha
  have hexp : tensorIndexExponent a = m := by
    ext i
    rfl
  have hval : continuumScaledCoefficients k P r a =
      MvPolynomial.coeff m P * r ^ (∑ i, m i) := by
    unfold continuumScaledCoefficients
    rw [hexp, Finset.prod_pow_eq_pow_sum]
  have h1 : |MvPolynomial.coeff m P| * r ^ (∑ i, m i) ≤
      ‖continuumScaledCoefficients k P r‖ := by
    have h2 := norm_le_pi_norm (continuumScaledCoefficients k P r) a
    rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)] at h2
    exact h2
  refine (h1.trans (hcoef P hP r hr0)).trans ?_
  refine (mul_le_mul_of_nonneg_left hcont hC₁.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN

end RigidityDecay

#print axioms RigidityDecay.coefficientBound_holds
