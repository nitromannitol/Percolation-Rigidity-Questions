import IntegerRigidity.CutR
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative

/-!
The two-scale bound holds almost surely beyond a finite scale: the quantitative corrector estimate
with exponent `1/20` and the asymptotics of the dipole potential give the hypotheses of the
deterministic estimate with a deterministic constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

private lemma norm_emb_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (x : Vertex d)
    (hx : ∀ i, |x i| ≤ 4 * (r : ℤ) + 1) :
    ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding (0 : Vertex d)‖
      < 5 * (d : ℝ) * r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding (0 : Vertex d)‖
      ≤ (d : ℝ) * (4 * r + 1) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : ∀ i : Fin d,
        ‖(latticeEuclideanEmbedding x - latticeEuclideanEmbedding (0 : Vertex d)) i‖ ^ 2
          ≤ (4 * (r : ℝ) + 1) ^ 2 := by
      intro i
      have e : (latticeEuclideanEmbedding x - latticeEuclideanEmbedding (0 : Vertex d)) i
          = (x i : ℝ) := by
        simp [latticeEuclideanEmbedding]
      rw [e, Real.norm_eq_abs]
      have h3 : |(x i : ℝ)| ≤ 4 * (r : ℝ) + 1 := by exact_mod_cast hx i
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  refine h1.trans_lt ?_
  nlinarith

theorem lemma52_holds : Lemma52 := by
  intro hR5b hTS d _ p hp
  obtain ⟨hd, hpc, hp1⟩ := hp
  obtain ⟨c, C5, hc, hC5, hae⟩ := hR5b d p ⟨hd, hpc, hp1⟩
  obtain ⟨_s, Cq, _hs, hCq, hM⟩ :=
    Rigidity.Assembly.EveryDimension.correctorQuantitativeInput_holds d hd p hpc hp1 (1 / 20)
      (by norm_num)
  obtain ⟨M, _, _, _, hMae⟩ := hM 0
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set C₀ : ℝ := max (Cq * (5 * d) + 1) (C5 * 4 ^ d) with hC₀
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨C, r₁, hT⟩ := hTS d hd c C₀ hc hC₀pos
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hae, hMae] with ω h5 hq
  intro h Φ hΦ j a b ha hb
  obtain ⟨w, hw, Mb, hprof⟩ := h5 h j a b ha hb Φ hΦ
  refine ⟨w, hw, max r₁ (max ⌈M ω⌉₊ (max ⌈4 * Mb⌉₊ 2)), fun r hr => ?_⟩
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr' := le_trans (le_max_right _ _) hr
  have hrM : ⌈M ω⌉₊ ≤ r := le_trans (le_max_left _ _) hr'
  have hr'' := le_trans (le_max_right _ _) hr'
  have hrMb : ⌈4 * Mb⌉₊ ≤ r := le_trans (le_max_left _ _) hr''
  have hr2 : 2 ≤ r := le_trans (le_max_right _ _) hr''
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (le_trans (by norm_num) hr2 : 1 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  have hs1 : 1 ≤ (r : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hrR (by norm_num)
  set R : ℝ := 5 * (d : ℝ) * r with hR
  have hMR : M ω ≤ R := by
    have h1 : M ω ≤ r := le_trans (Nat.le_ceil _) (by exact_mod_cast hrM)
    refine h1.trans ?_
    rw [hR]
    exact le_mul_of_one_le_left hr0.le (by linarith)
  have hRpow : R ^ (1 / 20 : ℝ) ≤ 5 * d * (r : ℝ) ^ (1 / 20 : ℝ) := by
    rw [hR, Real.mul_rpow (by positivity) hr0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hcube : ∀ x : uniqueInfiniteComponent h, x.val ∈ cube (0 : Vertex d) (4 * r) →
      ∀ i, |x.val i| ≤ 4 * (r : ℤ) := by
    intro x hx i
    have := hx i
    simpa only [Pi.zero_apply, sub_zero, Nat.cast_mul, Nat.cast_ofNat] using this
  have hball : ∀ x : Vertex d, (∀ i, |x i| ≤ 4 * (r : ℤ) + 1) →
      ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding (0 : Vertex d)‖ < R :=
    fun x hx => norm_emb_lt hd1 hr2 x hx
  -- the corrector estimate on the cluster points of the box and their neighbours
  have hosc : ∀ (i : Fin d) (x y x' y' : uniqueInfiniteComponent h),
      (∀ k, |x.val k| ≤ 4 * (r : ℤ) + 1) → (∀ k, |y.val k| ≤ 4 * (r : ℤ) + 1) →
      (∀ k, |x'.val k| ≤ 4 * (r : ℤ) + 1) → (∀ k, |y'.val k| ≤ 4 * (r : ℤ) + 1) →
      (componentGraph (uniqueInfiniteComponent h)).Adj x' y' →
      |(Φ i x - (x.val i : ℝ)) - (Φ i y - (y.val i : ℝ))| +
        |(Φ i x' - (x'.val i : ℝ)) - (Φ i y' - (y'.val i : ℝ))|
          ≤ Cq * (5 * d) * (r : ℝ) ^ (1 / 20 : ℝ) := by
    intro i x y x' y' hx hy hx' hy' hadj
    have h1 := hq h (Pi.single i 1) (Φ i) (hΦ i) R hMR x y x' y' (hball _ hx) (hball _ hy)
      (hball _ hx') (hball _ hy') hadj
    have hsum : ∀ z : Vertex d, ∑ k, (Pi.single i (1 : ℝ) : Fin d → ℝ) k * (z k : ℝ)
        = (z i : ℝ) := by
      intro z
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have hone : ∑ k, |(Pi.single i (1 : ℝ) : Fin d → ℝ) k| = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    simp only [hsum, hone, mul_one] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hRpow hCq.le
  refine hT r hr₁ ω h Φ hΦ j a b ha hb w hw ?_ ?_ ?_
  · intro i x y hx hy
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, abs_zero]
      positivity
    have hnb : ∃ x', (componentGraph (uniqueInfiniteComponent h)).Adj x x' := by
      have hreach : (componentGraph (uniqueInfiniteComponent h)).Reachable x y :=
        (uniqueInfiniteComponent h).connected_toSimpleGraph.preconnected x y
      obtain ⟨q⟩ := hreach
      cases q with
      | nil => exact absurd rfl hxy
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨x', hx'⟩ := hnb
    have hopen : (openGraph ω).Adj x.val x'.val := hx'
    have hx'box : ∀ k, |x'.val k| ≤ 4 * (r : ℤ) + 1 := by
      intro k
      obtain ⟨n, hn | hn⟩ := LatticeProb.Graph.Zd.adj_iff.mp (openGraph_le ω hopen)
      all_goals
        have h1 := abs_le.1 (hcube x hx k)
        rw [hn]
        simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        rw [abs_le]
        split_ifs <;> omega
    have h1 := hosc i x y x x' (fun k => by have := hcube x hx k; omega)
      (fun k => by have := hcube y hy k; omega) (fun k => by have := hcube x hx k; omega)
      hx'box hx'
    refine le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h1) ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (by positivity)
    linarith
  · intro i x y hxy hx hy
    have hadj : (componentGraph (uniqueInfiniteComponent h)).Adj y x := hxy.symm
    have h1 := hosc i x x y x (fun k => by have := hcube x hx k; omega)
      (fun k => by have := hcube x hx k; omega) (fun k => by have := hcube y hy k; omega)
      (fun k => by have := hcube x hx k; omega) hadj
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 : |(y.val i : ℝ) - (x.val i : ℝ)| ≤ 1 := by
      have h3 : |y.val i - x.val i| ≤ 1 := by
        obtain ⟨n, hn | hn⟩ := LatticeProb.Graph.Zd.adj_iff.mp (openGraph_le ω hxy)
        all_goals
          rw [hn]
          simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
          split_ifs <;> norm_num
      exact_mod_cast h3
    have e : Φ i y - Φ i x = ((Φ i y - (y.val i : ℝ)) - (Φ i x - (x.val i : ℝ)))
        + ((y.val i : ℝ) - (x.val i : ℝ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine le_trans (add_le_add h1 (h2.trans hs1)) ?_
    have e2 : Cq * (5 * d) * (r : ℝ) ^ (1 / 20 : ℝ) + (r : ℝ) ^ (1 / 20 : ℝ)
        = (Cq * (5 * d) + 1) * (r : ℝ) ^ (1 / 20 : ℝ) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro x hx _
    have hMb : Mb ≤ norm2 (re x.val) := by
      have h1 : 4 * Mb ≤ r := le_trans (Nat.le_ceil _) (by exact_mod_cast hrMb)
      linarith
    refine (hprof x hMb).trans ?_
    set e : ℝ := (d : ℝ) - 3 / 4 with he
    have he0 : 0 ≤ e := by rw [he]; linarith
    have h1 : norm2 (re x.val) ^ (-e) ≤ ((r : ℝ) / 4) ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
    have h2 : ((r : ℝ) / 4) ^ (-e) = (4 : ℝ) ^ e * (r : ℝ) ^ (-e) := by
      rw [Real.div_rpow hr0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm]
    have h3 : (4 : ℝ) ^ e ≤ 4 ^ d := by
      rw [← Real.rpow_natCast (4 : ℝ) d]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [he]
      linarith
    have h4 : C5 * norm2 (re x.val) ^ (-e) ≤ C5 * (4 ^ d * (r : ℝ) ^ (-e)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ ?_)) hC5.le
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    refine h4.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end IntegerRigidity.CutR
