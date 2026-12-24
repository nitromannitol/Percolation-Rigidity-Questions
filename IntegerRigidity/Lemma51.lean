/-
Rb3: a shift of the cube for which the local gradient of a given edge is close to the true one.
The energy bound of Rb2, averaged over the translates of the edge and combined with
stationarity, gives the mean square estimate.  A point of the boundary cluster which is not in
the infinite cluster lies in a large finite cluster, which is rare.
-/
import IntegerRigidity.LocalApprox
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import PercolationClusterHomogenization.Percolation.Pisztora.FiniteClusters
import PercolationClusterHomogenization.Proofs.Percolation.PlanarFiniteCluster
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Markov's inequality and a power bound for the tail of a minimal scale. -/
lemma rb_tail [NeZero d] (p : unitInterval) (M0 : Configuration d → ℝ) (s θ : ℝ) (hs : 0 < s)
    (hθ : 0 < θ) (hOs : IsOsBond d p M0 s θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R r : ℝ, 1 ≤ R → R ≤ r →
      (latticeBondLaw d p).real {ω | r < M0 ω} ≤ K * R ^ (-(3 / 2) : ℝ) := by
  set n : ℕ := ⌈(3 / 2 : ℝ) / s⌉₊ with hn
  have hsn : (3 / 2 : ℝ) ≤ s * n := by
    have h := Nat.le_ceil ((3 / 2 : ℝ) / s)
    rw [← hn, div_le_iff₀ hs] at h
    linarith
  refine ⟨2 * n.factorial * θ ^ (s * n), by positivity, fun R r hR hRr => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hr0 : 0 < r := lt_of_lt_of_le hR0 hRr
  set y : ℝ := (r / θ) ^ s with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos (div_pos hr0 hθ) _
  set f : Configuration d → ℝ := fun ω => Real.exp (Real.rpow (max (M0 ω / θ) 0) s) with hf
  have hsub : {ω | r < M0 ω} ⊆ {ω | Real.exp y ≤ f ω} := by
    intro ω hω
    have hω' : r < M0 ω := hω
    refine Real.exp_le_exp.mpr ?_
    exact Real.rpow_le_rpow (div_nonneg hr0.le hθ.le)
      ((div_le_div_of_nonneg_right hω'.le hθ.le).trans (le_max_left _ _)) hs.le
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := latticeBondLaw d p) (f := f)
    (ae_of_all _ fun ω => (Real.exp_pos _).le) hOs.1 (Real.exp y)
  have h1 : (latticeBondLaw d p).real {ω | r < M0 ω} ≤ 2 * (Real.exp y)⁻¹ := by
    have h2 := measureReal_mono (μ := latticeBondLaw d p) hsub
    have h3 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos y).le).trans (hM.trans hOs.2)
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos y), mul_comm]
    exact h3
  have h4 : (Real.exp y)⁻¹ ≤ n.factorial * θ ^ (s * n) * R ^ (-(3 / 2) : ℝ) := by
    have h5 := Real.pow_div_factorial_le_exp y hy0.le n
    have h6 : y ^ n = r ^ (s * n) / θ ^ (s * n) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr0.le hθ.le),
        Real.div_rpow hr0.le hθ.le]
    have h7 : R ^ (3 / 2 : ℝ) ≤ r ^ (s * n) :=
      (Real.rpow_le_rpow hR0.le hRr (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (hR.trans hRr) hsn)
    have hθp : 0 < θ ^ (s * n) := Real.rpow_pos_of_pos hθ _
    have hRp : 0 < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h8 : R ^ (3 / 2 : ℝ) / (θ ^ (s * n) * n.factorial) ≤ Real.exp y := by
      refine le_trans ?_ h5
      rw [h6, div_div]
      exact div_le_div_of_nonneg_right h7 (mul_pos hθp hfac).le
    have h9 := inv_anti₀ (div_pos hRp (mul_pos hθp hfac)) h8
    rw [inv_div] at h9
    refine h9.trans_eq ?_
    rw [Real.rpow_neg hR0.le]
    ring
  calc (latticeBondLaw d p).real {ω | r < M0 ω} ≤ 2 * (Real.exp y)⁻¹ := h1
    _ ≤ 2 * (n.factorial * θ ^ (s * n) * R ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 zero_le_two
    _ = 2 * n.factorial * θ ^ (s * n) * R ^ (-(3 / 2) : ℝ) := by ring

/-- A large finite cluster is rare, in every dimension at least two. -/
lemma rb_finite_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hp : criticalProbability d < (p : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : Vertex d) (R : ℕ), 2 ≤ R →
      latticeBondLaw d p {ω | {y | (openGraph ω).Reachable x y}.Finite ∧
        ∃ y, (openGraph ω).Reachable x y ∧ ∃ i, ((R / 2 : ℕ) : ℤ) ≤ |y i - x i|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt R))) := by
  have hquarter : ∀ R : ℕ, 2 ≤ R → (R : ℝ) / 4 ≤ ((R / 2 : ℕ) : ℝ) := by
    intro R hR
    have h : R ≤ 4 * (R / 2) := by omega
    have h' : (R : ℝ) ≤ 4 * ((R / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hsqrt : ∀ R : ℕ, 2 ≤ R → Real.sqrt R ≤ (R : ℝ) := by
    intro R hR
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rcases eq_or_lt_of_le hd with h2 | h3
  · subst h2
    obtain ⟨C, c, hC, hc, htail⟩ := Rigidity.Percolation.planar_finite_cluster_size_tail_at p hp
    refine ⟨C, c / 2, hC, half_pos hc, fun x R hR => ?_⟩
    refine le_trans (measure_mono ?_) ((htail x (R / 2)).trans ?_)
    · rintro ω ⟨hfin, y, ⟨w⟩, i, hi⟩
      have hsupp : ((openGraph ω).connectedComponentMk x).supp
          = {y | (openGraph ω).Reachable x y} := by
        ext z
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      refine ⟨hsupp ▸ hfin, ?_⟩
      rw [hsupp]
      have hpath : w.bypass.IsPath := w.bypass_isPath
      have hlen := Rigidity.Proofs.S6.SingleExit.abs_sub_le_length (i := i)
        (fun a b h => Rigidity.Proofs.S6.SingleExit.abs_sub_le_one_of_adj h i) w.bypass
      have h1 : R / 2 ≤ w.bypass.length := by exact_mod_cast hi.trans hlen
      have h2 : w.bypass.support.toFinset ⊆ hfin.toFinset := by
        intro z hz
        rw [List.mem_toFinset] at hz
        rw [Set.Finite.mem_toFinset]
        exact ⟨w.bypass.takeUntil z hz⟩
      have h3 := Finset.card_le_card h2
      rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support] at h3
      rw [Set.ncard_eq_toFinset_card _ hfin]
      omega
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      have h4 : Real.sqrt R / 2 ≤ Real.sqrt ((R / 2 : ℕ) : ℝ) := by
        have h5 : Real.sqrt R / 2 = Real.sqrt ((R : ℝ) / 4) := by
          rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h5]
        exact Real.sqrt_le_sqrt (hquarter R hR)
      have h6 := mul_le_mul_of_nonneg_left h4 hc.le
      linarith
  · obtain ⟨C, c, hC, hc, htail⟩ := Rigidity.Percolation.exists_finite_cluster_radius_le (d := d) h3 hp
    refine ⟨C, c / 4, hC, by positivity, fun x R hR => ?_⟩
    refine (htail x (R / 2)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    have h1 := (div_le_div_of_nonneg_right (hsqrt R hR) zero_le_four).trans (hquarter R hR)
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith

theorem lemma51_holds : Lemma51 := by
  classical
  intro hGF hLC hLA d _ p hs
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  obtain ⟨hgm, hgst, hgeq⟩ := hGF d p hs
  set μ := latticeBondLaw d p with hμ
  have huniq : ∀ᵐ ω ∂μ, HasUniqueInfiniteOpenComponent ω := by
    have h1 := Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hpc
    exact (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr h1
  have hcor := Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
    d hd p hpc hp1
  obtain ⟨CA, hCA, hLA'⟩ := hLA d hd
  obtain ⟨sq, Cq, hsq, hCq, hq⟩ :=
    Rigidity.Assembly.EveryDimension.correctorQuantitativeInput_holds d hd p hpc hp1 (1 / 4)
      (by norm_num)
  obtain ⟨M0, hM0m, hM0, hOs, hae⟩ := hq 0
  obtain ⟨Kt, hKt, htail⟩ := rb_tail p M0 sq Cq hsq hCq hOs
  obtain ⟨CF, cF, hCF, hcF, hfin⟩ := rb_finite_tail d hd p hpc
  set Kg : ℝ := d * CA * 8 ^ d * Cq ^ 2 * (2 * d : ℝ) ^ (1 / 2 : ℝ) with hKg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hKg0 : 0 ≤ Kg := by
    rw [hKg]
    positivity
  refine ⟨Kg + Kt + CF, cF, by positivity, hcF, 8, ?_⟩
  intro R hR s t hst hsQ htQ
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  set e : Vertex d := t - s with he
  have hadj : ∀ x : Vertex d, (nearestNeighborGraph d).Adj x (x + e) := by
    intro x
    have h := (nearestNeighborGraph_adj_add_iff s t (x - s)).mpr hst
    rwa [add_sub_cancel, show t + (x - s) = x + e by rw [he]; abel] at h
  have hecoord : ∀ i, |e i| ≤ 1 := by
    intro i
    have h1 := lattice_adj_iff_l1Dist.mp hst
    have h2 := Finset.single_le_sum (f := fun j => |s j - t j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    rw [he, Pi.sub_apply, abs_sub_comm]
    exact h2.trans_eq h1
  set Qx : Finset (Vertex d) := (rb_cube_finite (0 : Vertex d) (R / 8)).toFinset with hQx
  have hQm : ∀ x, x ∈ Qx ↔ x ∈ cube (0 : Vertex d) (R / 8) := fun x => by
    rw [hQx, Set.Finite.mem_toFinset]
  have hQne : Qx.Nonempty := ⟨0, (hQm _).mpr fun i => by
    rw [sub_self, abs_zero]
    exact Int.natCast_nonneg _⟩
  -- the error of the edge translated to `x`
  set A : Vertex d → Set (Configuration d) := fun x =>
    {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
      x ∈ (uniqueInfiniteComponent h).supp ∧ (openGraph ω).Adj x (x + e)} with hA
  set err : Vertex d → Configuration d → ℝ := fun x ω =>
    min 1 (∑ i, (grad ω x (x + e) i - localGrad ω 0 R x (x + e) i) ^ 2) with herr
  set g : Vertex d → Configuration d → ℝ := fun x => Set.indicator (A x) (err x) with hg
  have herr0 : ∀ x ω, 0 ≤ err x ω := fun x ω =>
    le_min zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg0 : ∀ x ω, 0 ≤ g x ω := fun x ω => Set.indicator_nonneg (fun ω _ => herr0 x ω) ω
  have hg1 : ∀ x ω, g x ω ≤ 1 := fun x ω =>
    Set.indicator_apply_le' (fun _ => min_le_left _ _) fun _ => zero_le_one
  have hAeq : ∀ x, A x =ᵐ[μ]
      (infiniteComponentEvent x ∩ {ω | (openGraph ω).Adj x (x + e)} : Set (Configuration d)) := by
    intro x
    filter_upwards [huniq] with ω hω
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨(mem_uniqueInfiniteComponent_iff h x).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hω, (mem_uniqueInfiniteComponent_iff hω x).mpr h1, h2⟩
  have hAm : ∀ x, NullMeasurableSet (A x) μ := fun x =>
    ((measurableSet_infiniteComponentEvent x).inter
      (measurableSet_openGraph_adj x (x + e))).nullMeasurableSet.congr (hAeq x).symm
  have hgint : ∀ x, Integrable (g x) μ := by
    intro x
    have hm : AEMeasurable (err x) μ := by
      refine aemeasurable_const.min ?_
      refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
      exact ((hgm x (x + e) i).sub
        ((hLC d 0 R).2.2.1 x (x + e) i).aemeasurable).pow_const 2
    refine Integrable.of_bound (C := 1) ((hm.indicator₀ (hAm x)).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hg0 x ω)]
    exact hg1 x ω
  -- the pointwise average
  set r : ℝ := 2 * d * R with hr
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRr : (R : ℝ) ≤ r := by
    rw [hr]
    nlinarith
  have hr0 : 0 < r := lt_of_lt_of_le hR0 hRr
  set bad : Set (Configuration d) := {ω | r < M0 ω} with hbad
  have hbadm : MeasurableSet bad := measurableSet_lt measurable_const hM0m
  set M : ℝ := Cq * r ^ (1 / 4 : ℝ) with hMdef
  set B : ℝ := d * (CA * M ^ 2 * (R : ℝ) ^ ((d : ℝ) - 2)) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg hd0.le (mul_nonneg (mul_nonneg hCA.le (sq_nonneg _))
      (Real.rpow_nonneg hR0.le _))
  have hpoint : ∀ᵐ ω ∂μ, ∑ x ∈ Qx, g x ω ≤ B + Qx.card * bad.indicator 1 ω := by
    filter_upwards [huniq, hcor, hae, ae_all_iff.mpr fun _ : Unit => hgeq] with ω hu hc hq' hge
    by_cases hb : ω ∈ bad
    · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
      have h1 : ∑ x ∈ Qx, g x ω ≤ ∑ _x ∈ Qx, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg1 x ω
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (le_add_of_nonneg_left hB0)
    rw [Set.indicator_of_notMem hb, mul_zero, add_zero]
    have hM0r : M0 ω ≤ r := not_lt.mp hb
    set C := uniqueInfiniteComponent hu with hC
    obtain ⟨o, ho⟩ := (uniqueInfiniteComponent_infinite hu).nonempty
    have hex : ∀ i : Fin d, ∃ u : C → ℝ, IsCorrectedPlane C (Pi.single i 1) u := by
      intro i
      obtain ⟨u, hu1, -⟩ := (hc hu).1 (Pi.single i 1) ⟨o, ho⟩
      exact ⟨u, hu1.1⟩
    choose Φ hΦ using hex
    have hΦ' : IsHarmonicCoordinates C Φ := hΦ
    have hφex : ∀ i, ∃ φ, IsLocalCoord ω 0 R i φ := fun i =>
      (rb_existsUnique ω 0 R i).exists
    choose φ hφ using hφex
    -- the oscillation of the correctors
    have hnorm : ∀ v : Vertex d, v ∈ cube (0 : Vertex d) (R + 1) →
        ‖latticeEuclideanEmbedding v - latticeEuclideanEmbedding (0 : Vertex d)‖ < r := by
      intro v hv
      have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
        ext i
        simp [latticeEuclideanEmbedding]
      rw [h0, sub_zero]
      have h1 : ‖latticeEuclideanEmbedding v‖ ≤ d * ((R : ℝ) + 1) := by
        have h2 : ‖latticeEuclideanEmbedding v‖ ≤ ∑ i, |(v i : ℝ)| := by
          rw [EuclideanSpace.norm_eq, Real.sqrt_le_left
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          refine le_trans (le_of_eq ?_)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (v i : ℝ))
          exact Finset.sum_congr rfl fun i _ => by
            simp [latticeEuclideanEmbedding, Real.norm_eq_abs]
        refine h2.trans ?_
        have h3 : ∀ i ∈ (Finset.univ : Finset (Fin d)), |(v i : ℝ)| ≤ (R : ℝ) + 1 := by
          intro i _
          have h4 : |v i - (0 : Vertex d) i| ≤ ((R + 1 : ℕ) : ℤ) := hv i
          rw [Pi.zero_apply, sub_zero] at h4
          exact_mod_cast h4
        refine (Finset.sum_le_card_nsmul _ _ _ h3).trans_eq ?_
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine h1.trans_lt ?_
      have h5 : (8 : ℝ) ≤ R := by exact_mod_cast hR
      rw [hr]
      nlinarith
    have hQR : ∀ v : Vertex d, v ∈ cube (0 : Vertex d) R → v ∈ cube (0 : Vertex d) (R + 1) := by
      intro v hv i
      exact (hv i).trans (by exact_mod_cast R.le_succ)
    have hosc : ∀ i : Fin d, ∀ a b : C, a.val ∈ cube (0 : Vertex d) R →
        b.val ∈ cube (0 : Vertex d) R →
        |(Φ i a - (a.val i : ℝ)) - (Φ i b - (b.val i : ℝ))| ≤ M := by
      intro i a b ha hb'
      obtain ⟨w, hw⟩ : ∃ w, (openGraph ω).Adj a.val w := by
        obtain ⟨z, hz, hza⟩ := (uniqueInfiniteComponent_infinite hu).exists_notMem_finset {a.val}
        have hza' : a.val ≠ z := fun h => hza (Finset.mem_singleton.mpr h.symm)
        obtain ⟨q⟩ : (openGraph ω).Reachable a.val z := C.reachable_of_mem_supp a.2 hz
        cases q with
        | nil => exact absurd rfl hza'
        | cons h _ => exact ⟨_, h⟩
      have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp a.2 hw
      have hwQ : w ∈ cube (0 : Vertex d) (R + 1) := by
        intro j
        have h1 := rb_nbr hw j
        have h2 : |a.val j - (0 : Vertex d) j| ≤ (R : ℤ) := ha j
        have h3 := abs_sub_le (w j) (a.val j) ((0 : Vertex d) j)
        push_cast
        omega
      have h := hq' hu (Pi.single i 1) (Φ i) (hΦ i) r hM0r a b a ⟨w, hwC⟩
        (hnorm _ (hQR _ ha)) (hnorm _ (hQR _ hb')) (hnorm _ (hQR _ ha)) (hnorm _ hwQ) hw
      have hsum : ∀ v : C, ∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j * (v.val j : ℝ)
          = (v.val i : ℝ) := by
        intro v
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, one_mul]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, zero_mul]
        · exact fun h => absurd (Finset.mem_univ i) h
      have hone : ∑ j, |(Pi.single i (1 : ℝ) : Fin d → ℝ) j| = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, abs_one]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, abs_zero]
        · exact fun h => absurd (Finset.mem_univ i) h
      rw [hsum, hsum, hsum, hone, mul_one] at h
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
    -- the energy bound
    set V : Finset (Vertex d) :=
      (rb_cube_finite (0 : Vertex d) (R / 2)).toFinset.filter (· ∈ C.supp) with hV
    have hVm : ∀ v, v ∈ V ↔ v ∈ cube (0 : Vertex d) (R / 2) ∧ v ∈ C.supp := fun v => by
      rw [hV, Finset.mem_filter, Set.Finite.mem_toFinset]
    set F : Fin d → Vertex d → ℝ := fun i v =>
      if hv : v ∈ C.supp then Φ i ⟨v, hv⟩ else 0 with hF
    have hFC : ∀ i (z : C), F i z.val = Φ i z := fun i z => by
      have hz : z.val ∈ C.supp := z.2
      simp only [hF, dif_pos hz, Subtype.coe_eta]
    set H : Fin d → Vertex d × Vertex d → ℝ := fun i q =>
      if (openGraph ω).Adj q.1 q.2 then
        ((F i q.2 - F i q.1) - (φ i q.2 - φ i q.1)) ^ 2 else 0 with hH
    have hH0 : ∀ i q, 0 ≤ H i q := fun i q => by
      simp only [hH]
      split
      · exact sq_nonneg _
      · exact le_rfl
    have henergy : ∀ i, ∑ q ∈ V ×ˢ V, H i q ≤ CA * M ^ 2 * (R : ℝ) ^ ((d : ℝ) - 2) := by
      intro i
      have hVs : ∀ v ∈ V, v ∈ C.supp := fun v hv => ((hVm v).mp hv).2
      have h := hLA' ω hu Φ hΦ' R hR M i (φ i) (hφ i) (hosc i)
        (V.subtype (· ∈ C.supp)) (fun x hx => by
          rw [Finset.mem_subtype] at hx
          exact ((hVm _).mp hx).1)
      refine le_trans (le_of_eq ?_) h
      rw [Finset.sum_product, ← Finset.sum_subtype_of_mem
        (fun u => ∑ v ∈ V, H i (u, v)) hVs]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subtype_of_mem (fun v => H i (x.val, v)) hVs]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hH, hFC]
    set T : Finset (Vertex d) := Qx.filter (fun x => x ∈ C.supp ∧ (openGraph ω).Adj x (x + e))
      with hT
    have hTV : ∀ x ∈ T, (x, x + e) ∈ V ×ˢ V := by
      intro x hx
      rw [hT, Finset.mem_filter] at hx
      obtain ⟨hxQ, hxC, hxa⟩ := hx
      have hxQ' := (hQm x).mp hxQ
      rw [Finset.mem_product, hVm, hVm]
      refine ⟨⟨fun i => (hxQ' i).trans ?_, hxC⟩, fun i => ?_,
        C.mem_supp_of_adj_mem_supp hxC hxa⟩
      · exact_mod_cast (show R / 8 ≤ R / 2 by omega)
      · have h1 : |x i - (0 : Vertex d) i| ≤ ((R / 8 : ℕ) : ℤ) := hxQ' i
        have h2 := hecoord i
        rw [Pi.zero_apply, sub_zero] at h1 ⊢
        have h3 := abs_add_le (x i) (e i)
        change |x i + e i| ≤ ((R / 2 : ℕ) : ℤ)
        omega
    have hgT : ∀ x ∈ Qx, x ∉ T → g x ω = 0 := by
      intro x hx hxT
      refine Set.indicator_of_notMem (fun hm => hxT ?_) _
      have hm' : ω ∈ A x := hm
      obtain ⟨h, h1, h2⟩ := hm'
      rw [hT, Finset.mem_filter]
      exact ⟨hx, h1, h2⟩
    have hgH : ∀ x ∈ T, g x ω ≤ ∑ i, H i (x, x + e) := by
      intro x hx
      rw [hT, Finset.mem_filter] at hx
      obtain ⟨-, hxC, hxa⟩ := hx
      have hyC : x + e ∈ C.supp := C.mem_supp_of_adj_mem_supp hxC hxa
      have hgr : grad ω x (x + e) = fun i => Φ i ⟨x + e, hyC⟩ - Φ i ⟨x, hxC⟩ :=
        hge () hu Φ hΦ' ⟨x, hxC⟩ ⟨x + e, hyC⟩
      have hmem : ω ∈ A x := ⟨hu, hxC, hxa⟩
      rw [hg]
      dsimp only
      rw [Set.indicator_of_mem hmem, herr]
      refine (min_le_right _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
      have h1 : F i x = Φ i ⟨x, hxC⟩ := hFC i ⟨x, hxC⟩
      have h2 : F i (x + e) = Φ i ⟨x + e, hyC⟩ := hFC i ⟨x + e, hyC⟩
      simp only [hH, if_pos hxa, hgr, rb_localGrad_eq (hφ i), h1, h2]
    calc ∑ x ∈ Qx, g x ω = ∑ x ∈ T, g x ω :=
          (Finset.sum_subset (by rw [hT]; exact Finset.filter_subset _ _) hgT).symm
      _ ≤ ∑ x ∈ T, ∑ i, H i (x, x + e) := Finset.sum_le_sum hgH
      _ = ∑ i, ∑ x ∈ T, H i (x, x + e) := Finset.sum_comm
      _ ≤ ∑ _i : Fin d, CA * M ^ 2 * (R : ℝ) ^ ((d : ℝ) - 2) := by
          refine Finset.sum_le_sum fun i _ => le_trans ?_ (henergy i)
          rw [← Finset.sum_image (g := fun x => (x, x + e)) (f := H i)
            (fun a _ b _ h => (Prod.ext_iff.mp h).1)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq'' => ?_) fun _ _ _ => hH0 i _
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq''
          exact hTV x hx
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
  -- choose the best translate
  have hsumint : ∑ x ∈ Qx, ∫ ω, g x ω ∂μ ≤ B + Qx.card * μ.real bad := by
    rw [← integral_finsetSum _ fun x _ => hgint x]
    have hbi : Integrable (fun ω => (Qx.card : ℝ) * bad.indicator (1 : Configuration d → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hbadm).const_mul _
    refine (integral_mono_ae (integrable_finsetSum _ fun x _ => hgint x)
      ((integrable_const B).add hbi) hpoint).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const B) hbi, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_indicator_one hbadm]
  have hQc : (0 : ℝ) < Qx.card := by exact_mod_cast hQne.card_pos
  obtain ⟨x, hxQ, hx⟩ : ∃ x ∈ Qx, ∫ ω, g x ω ∂μ ≤ B / Qx.card + μ.real bad := by
    refine Finset.exists_le_of_sum_le hQne (hsumint.trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hQcard : ((R : ℝ) / 8) ^ d ≤ Qx.card := by
    have h1 : (Fintype.piFinset fun _ : Fin d =>
        Finset.Icc (-((R / 8 : ℕ) : ℤ)) ((R / 8 : ℕ) : ℤ)) ⊆ Qx := by
      intro v hv
      rw [hQm]
      intro i
      rw [Fintype.mem_piFinset] at hv
      have h2 := Finset.mem_Icc.mp (hv i)
      rw [Pi.zero_apply, sub_zero, abs_le]
      exact h2
    have h3 := Finset.card_le_card h1
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc] at h3
    have h4 : (((R / 8 : ℕ) : ℤ) + 1 - -((R / 8 : ℕ) : ℤ)).toNat = 2 * (R / 8) + 1 := by omega
    rw [h4] at h3
    have h5 : (R : ℝ) / 8 ≤ ((2 * (R / 8) + 1 : ℕ) : ℝ) := by
      have h6 : R ≤ 8 * (2 * (R / 8) + 1) := by omega
      have h7 : (R : ℝ) ≤ 8 * ((2 * (R / 8) + 1 : ℕ) : ℝ) := by exact_mod_cast h6
      linarith
    refine (pow_le_pow_left₀ (by positivity) h5 d).trans ?_
    exact_mod_cast h3
  have hBQ : B / Qx.card ≤ Kg * (R : ℝ) ^ (-(3 / 2) : ℝ) := by
    have h1 : B / Qx.card ≤ B / ((R : ℝ) / 8) ^ d :=
      div_le_div_of_nonneg_left hB0 (by positivity) hQcard
    refine h1.trans_eq ?_
    have hM2 : M ^ 2 = Cq ^ 2 * ((2 * d : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [hMdef, mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr0.le,
        ← Real.mul_rpow (by positivity) hR0.le, ← hr]
      norm_num
    have hRd : (R : ℝ) ^ ((d : ℝ) - 2) = (R : ℝ) ^ d / (R : ℝ) ^ 2 := by
      rw [Real.rpow_sub hR0, Real.rpow_natCast, Real.rpow_two]
    have h32 : (R : ℝ) ^ (-(3 / 2) : ℝ) = (R : ℝ) ^ (1 / 2 : ℝ) / (R : ℝ) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_sub hR0]
      norm_num
    have hRdpos : (0 : ℝ) < (R : ℝ) ^ d := pow_pos hR0 d
    rw [hB, hM2, hRd, h32, hKg, div_pow]
    field_simp
  -- the two bounds for this translate
  set y0 : Vertex d := s - x with hy0
  have hxQ' := (hQm x).mp hxQ
  have hy0Q : y0 ∈ cube (0 : Vertex d) (R / 4) := by
    intro i
    have h1 : |x i - (0 : Vertex d) i| ≤ ((R / 8 : ℕ) : ℤ) := hxQ' i
    have h2 : |s i - (0 : Vertex d) i| ≤ ((R / 8 : ℕ) : ℤ) := hsQ i
    rw [Pi.zero_apply, sub_zero] at h1 h2 ⊢
    rw [hy0, Pi.sub_apply]
    have h3 := abs_sub (s i) (x i)
    omega
  refine ⟨y0, hy0Q, ?_, ?_⟩
  · set z : Vertex d := x - s with hz
    have hmp := measurePreserving_configurationTranslation (d := d) p z
    have hsz : ∀ ω : Configuration d, (configurationTranslation z ω ∈ infiniteComponentEvent x
        ↔ ω ∈ infiniteComponentEvent s) := by
      intro ω
      have h := l3_infinite_shift (-z) x ω
      rwa [neg_neg, show -z + x = s by rw [hz]; abel] at h
    have hadjz : ∀ ω : Configuration d, ((openGraph (configurationTranslation z ω)).Adj x (x + e)
        ↔ (openGraph ω).Adj s t) := by
      intro ω
      have h := openGraph_adj_translation_iff z ω s t
      rwa [show s + z = x by rw [hz]; abel, show t + z = x + e by rw [hz, he]; abel] at h
    have htr : (fun ω => Set.indicator
          {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
            s ∈ (uniqueInfiniteComponent h).supp ∧ (openGraph ω).Adj s t}
          (fun ω => min 1 (∑ i, (grad ω s t i - localGrad ω y0 R s t i) ^ 2)) ω)
        =ᵐ[μ] fun ω => g x (configurationTranslation z ω) := by
      filter_upwards [huniq, hmp.quasiMeasurePreserving.ae huniq, hgst z] with ω h1 h2 h3
      have hiff : configurationTranslation z ω ∈ A x ↔
          ω ∈ {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
            s ∈ (uniqueInfiniteComponent h).supp ∧ (openGraph ω).Adj s t} := by
        constructor
        · rintro ⟨h, ha, hb⟩
          refine ⟨h1, (mem_uniqueInfiniteComponent_iff h1 s).mpr ((hsz ω).mp ?_),
            (hadjz ω).mp hb⟩
          exact (mem_uniqueInfiniteComponent_iff h x).mp ha
        · rintro ⟨h, ha, hb⟩
          refine ⟨h2, (mem_uniqueInfiniteComponent_iff h2 x).mpr ((hsz ω).mpr ?_),
            (hadjz ω).mpr hb⟩
          exact (mem_uniqueInfiniteComponent_iff h s).mp ha
      have herrz : err x (configurationTranslation z ω)
          = min 1 (∑ i, (grad ω s t i - localGrad ω y0 R s t i) ^ 2) := by
        have hxz : x - z = s := by rw [hz]; abel
        have hyz : x + e - z = t := by rw [hz, he]; abel
        have h0z : (0 : Vertex d) - z = y0 := by rw [hz, hy0]; abel
        simp only [herr]
        rw [h3 x (x + e), rb_grad_translation z ω 0 R x (x + e), hxz, hyz, h0z]
      by_cases hm : configurationTranslation z ω ∈ A x
      · rw [hg]
        dsimp only
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm), herrz]
      · rw [hg]
        dsimp only
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm (hiff.mpr h))]
    have hcomp : ∫ ω, g x (configurationTranslation z ω) ∂μ = ∫ ω, g x ω ∂μ :=
      hmp.integral_comp (configurationTranslationMeasurableEquiv z).measurableEmbedding (g x)
    rw [integral_congr_ae htr, hcomp]
    refine hx.trans ((add_le_add hBQ (htail R r hR1 hRr)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCF.le) (Real.rpow_nonneg hR0.le _)
  · refine le_trans (measure_mono ?_) ((hfin s R (by omega)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hKg0 hKt))
        (Real.exp_pos _).le)))
    rintro ω ⟨h, -, hbc, hns⟩
    have hfinite : {y | (openGraph ω).Reachable s y}.Finite := by
      have h1 : ¬ ((openGraph ω).connectedComponentMk s).supp.Infinite := fun hinf =>
        hns ((mem_uniqueInfiniteComponent_iff h s).mpr hinf)
      refine (Set.not_infinite.mp h1).subset fun y hy => ?_
      exact (SimpleGraph.ConnectedComponent.sound hy).symm
    obtain ⟨z, hzQ, hzi, w, -⟩ := hbc
    obtain ⟨i, hi⟩ := not_forall.mp hzi
    refine ⟨hfinite, z, w.reachable, i, ?_⟩
    have h1 : |y0 i - (0 : Vertex d) i| ≤ ((R / 4 : ℕ) : ℤ) := hy0Q i
    have h2 : |s i - (0 : Vertex d) i| ≤ ((R / 8 : ℕ) : ℤ) := hsQ i
    rw [Pi.zero_apply, sub_zero] at h1 h2
    have h3 := abs_sub_le (z i) (s i) (y0 i)
    have h4 := abs_sub (s i) (y0 i)
    omega

end IntegerRigidity.CutR
