import RapidDecay.PiecesRare
import RapidDecay.PotentialSymmetry
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative
import Rigidity.Proofs.Green.GreenColumnHolds

/-!
# The Green function of the infinite cluster at large distances

The value estimate of the Green function has a minimal scale that depends on the pole. The
stretched exponential tail of the scales and the first Borel-Cantelli lemma give, for almost every
configuration, one radius beyond which the estimate holds for every pole in the half ball.
-/

namespace RigidityDecay

open MeasureTheory Filter
open scoped Topology Classical ENNReal
open LatticeProb LatticeProb.Percolation

theorem greenAtInfinity_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : GreenAtInfinity d p := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨κ, hκ, -, h3⟩ :=
    Rigidity.Assembly.EveryDimension.supercriticalBondGreenQuantitative_holds d hd2 p hpc hp1
  obtain ⟨C, s, hC, hs, hM⟩ := h3 hd (1 / 2) (by norm_num)
  choose M _hMm _hM0 htail hae using hM
  set c₀ : ℝ := Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.rpow Real.pi ((d : ℝ) / 2) * κ) with hc₀
  have hc₀pos : 0 < c₀ := by
    refine div_pos (Real.Gamma_pos_of_pos (by linarith)) ?_
    have := Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)
    change 0 < 4 * Real.pi ^ ((d : ℝ) / 2) * κ
    positivity
  -- only finitely many poles have a minimal scale larger than their norm
  have hfin : ∀ᵐ ω ∂latticeBondLaw d p,
      {y : Vertex d | ‖latticeEuclideanEmbedding y‖ ≤ M y ω}.Finite := by
    refine ae_finite_setOf_mem
      (s := fun y : Vertex d => {ω | ‖latticeEuclideanEmbedding y‖ ≤ M y ω}) ?_
    have hsum : Summable (fun y : Vertex d =>
        C * Real.exp (-Real.rpow ‖latticeEuclideanEmbedding y‖ s / C)) := by
      refine Summable.mul_left C ?_
      refine (summable_exp_latticeEuclideanEmbedding d hs (inv_pos.mpr hC)).congr fun y => ?_
      congr 1
      change -C⁻¹ * ‖latticeEuclideanEmbedding y‖ ^ s = -(‖latticeEuclideanEmbedding y‖ ^ s) / C
      ring
    exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun y => htail y _ (norm_nonneg _))
  have hcol := ae_all_iff.mpr fun y : Vertex d =>
    Rigidity.Green.supercriticalBondGreenColumnExistence_holds d hd2 p hpc hp1 y
  refine ⟨c₀, hc₀pos, ?_⟩
  filter_upwards [hcol, hfin, ae_all_iff.mpr hae] with ω hω hF hest h ε hε
  obtain ⟨N, hN⟩ := (hF.image fun y => M y ω).bddAbove
  set A : ℝ := C * 2 ^ (d - 2) / ε with hA
  have hA0 : 0 < A := by positivity
  refine ⟨max (max (2 * N) 1) (2 * A ^ 2), fun x y hx hy g hg => ?_⟩
  set r : ℝ := enorm' x with hr
  have hr1 : 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hrN : 2 * N ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hrA : 2 * A ^ 2 ≤ r := le_trans (le_max_right _ _) hx
  have hr0 : 0 < r := by linarith
  -- the column with pole `y`, and symmetry
  obtain ⟨G, hG⟩ := (hω y.val h y.property).exists
  have hGpot : IsPotential (uniqueInfiniteComponent h) (Pi.single y (1 : ℝ)) G := by
    refine ⟨fun z => ?_, ?_⟩
    · rw [hG.1 z, Pi.single_apply]
    · change Tendsto G cofinite (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨R, -, hR⟩ := hG.2.2 hd (η / 2) (by positivity)
      rw [eventually_cofinite]
      refine (componentEuclideanBall (uniqueInfiniteComponent h) 0 R).finite_toSet.subset
        fun z hz => ?_
      have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
        ext i
        show (((0 : Vertex d) i : ℤ) : ℝ) = 0
        simp
      rw [Finset.mem_coe, mem_componentEuclideanBall, h0, dist_zero_right]
      by_contra hle
      refine hz ?_
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hR z (not_lt.mp hle)) (by linarith)
  have hsingle : ∀ z : uniqueInfiniteComponent h,
      (Function.support (Pi.single z (1 : ℝ) : uniqueInfiniteComponent h → ℝ)).Finite :=
    fun z => (Set.finite_singleton z).subset Pi.support_single_subset
  have hsum : ∀ (z : uniqueInfiniteComponent h) (v : uniqueInfiniteComponent h → ℝ),
      (∑ᶠ w, (Pi.single z (1 : ℝ) : uniqueInfiniteComponent h → ℝ) w * v w) = v z := by
    intro z v
    rw [finsum_eq_single _ z fun w hw => by rw [Pi.single_eq_of_ne hw, zero_mul],
      Pi.single_eq_same, one_mul]
  have hsymm : G x = g y := by
    have := potential_symm (uniqueInfiniteComponent h) (uniqueInfiniteComponent_infinite h)
      _ _ g G (hsingle x) (hsingle y) hg hGpot
    rwa [hsum, hsum] at this
  -- the distance from the pole
  set w : EuclideanSpace ℝ (Fin d) :=
    latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val with hw
  have hyr : ‖latticeEuclideanEmbedding y.val‖ ≤ r / 2 := hy
  have hwr : r / 2 ≤ ‖w‖ := by
    have h1 : r - ‖latticeEuclideanEmbedding y.val‖ ≤ ‖w‖ := by
      rw [hr, hw]
      exact norm_sub_norm_le _ _
    linarith
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwr
  have hMw : M y.val ω ≤ ‖w‖ := by
    refine le_trans ?_ hwr
    by_cases hex : ‖latticeEuclideanEmbedding y.val‖ ≤ M y.val ω
    · have := hN ⟨y.val, hex, rfl⟩
      linarith
    · linarith [not_le.mp hex]
  have hb := hest y.val h y.property G hG x ⟨w, norm_pos_iff.mp hw0⟩ rfl hMw
  have hcont : continuumGreen d hd2 ⟨κ, hκ⟩ ⟨w, norm_pos_iff.mp hw0⟩ =
      c₀ * (‖w‖ ^ (d - 2))⁻¹ := by
    unfold continuumGreen
    rw [if_neg (by omega), ← Real.rpow_natCast ‖w‖ (d - 2), ← Real.rpow_neg (norm_nonneg w),
      Nat.cast_sub hd2, hc₀]
    change _ * ‖w‖ ^ (2 - (d : ℝ)) = _
    congr 2
    push_cast
    ring
  rw [hsymm, hcont] at hb
  refine le_trans hb ?_
  have hroot : A ≤ Real.rpow ‖w‖ (1 - 1 / 2) := by
    change A ≤ ‖w‖ ^ (1 - 1 / 2 : ℝ)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hpow : r ^ (d - 2) ≤ 2 ^ (d - 2) * ‖w‖ ^ (d - 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr0.le (by linarith) _
  have hrp : 0 < r ^ (d - 2) := pow_pos hr0 _
  have hwp : 0 < ‖w‖ ^ (d - 2) := pow_pos hw0 _
  have hkey : C * r ^ (d - 2) ≤ ε * (Real.rpow ‖w‖ (1 - 1 / 2) * ‖w‖ ^ (d - 2)) := by
    have hCA : C * 2 ^ (d - 2) = ε * A := by
      rw [hA]
      field_simp
    calc C * r ^ (d - 2) ≤ C * (2 ^ (d - 2) * ‖w‖ ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hpow hC.le
      _ = ε * (A * ‖w‖ ^ (d - 2)) := by rw [← mul_assoc, hCA, mul_assoc]
      _ ≤ ε * (Real.rpow ‖w‖ (1 - 1 / 2) * ‖w‖ ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot hwp.le) hε.le
  have hden : 0 < Real.rpow ‖w‖ (1 - 1 / 2) * ‖w‖ ^ (d - 2) :=
    mul_pos (lt_of_lt_of_le hA0 hroot) hwp
  rw [div_le_iff₀ hden, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hrp]
  exact hkey

end RigidityDecay

#print axioms RigidityDecay.greenAtInfinity_holds
