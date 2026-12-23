import RigidityAllD.StatementsA

/-!
# Many points in every distant ball give positive lower density

For large `N` take the dyadic `T` with `N/4 < T ≤ N/2`. The ball of radius `a T` around `T e_1`
lies in `B_N` and has at least `c T^d` points, which is a fixed fraction of `|B_N|`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- The lattice ball is contained in the box of the same radius. -/
private lemma latticeBall_subset_box (d N : ℕ) :
    latticeBall d N ⊆ ↑(Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N)) := by
  intro y hy
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
  have h1 : |(y i : ℝ)| ≤ N := by
    have h2 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hy
    rw [Real.norm_eq_abs] at h2
    exact h2
  have h3 := abs_le.1 h1
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

private lemma ncard_latticeBall_le (d N : ℕ) : (latticeBall d N).ncard ≤ (2 * N + 1) ^ d := by
  refine (Set.ncard_le_ncard (latticeBall_subset_box d N) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset]
  have h1 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]

private lemma sitesIn_finite {d : ℕ} {ω : Configuration d} (K : OpenComponent ω) (A : Set K)
    (N : ℕ) : (sitesIn K A N).Finite := by
  have h1 : (latticeBall d N).Finite :=
    (Finset.finite_toSet _).subset (latticeBall_subset_box d N)
  refine Set.Finite.subset (h1.preimage (f := fun x : K => x.val)
    (Set.injOn_of_injective Subtype.val_injective)) fun x hx => hx.2

/-- At least a constant times `T^d` points in every distant ball give positive lower density. -/
theorem densityFromCount : DensityFromCount := by
  intro d hd a c ha ha1 hc ω K T₀ h
  refine ⟨c / 12 ^ d, by positivity, ?_⟩
  refine eventually_atTop.2 ⟨4 * (T₀ + 1), fun N hN => ?_⟩
  set T : ℕ := 2 ^ Nat.log 2 (N / 2) with hT
  have hN2 : N / 2 ≠ 0 := by omega
  have hTle : T ≤ N / 2 := Nat.pow_log_le_self 2 hN2
  have hTlt : N / 2 < 2 * T := by
    have := Nat.lt_pow_succ_log_self one_lt_two (N / 2)
    rw [pow_succ] at this
    omega
  have hT0 : T₀ ≤ T := by omega
  have hcount := h T ⟨_, hT⟩ hT0
  have hbasis : ‖basis d 0‖ = 1 := by
    have h0 : 0 < d := hd
    have h1 : basis d 0 = EuclideanSpace.single (⟨0, h0⟩ : Fin d) (1 : ℝ) := by
      ext j
      simp [basis, Fin.ext_iff]
    rw [h1, PiLp.norm_single, norm_one]
  have hsub : {x : K | ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T}
      ⊆ sitesIn K (farBalls K a T₀) N := by
    intro x hx
    refine ⟨⟨T, ⟨_, hT⟩, hT0, hx⟩, ?_⟩
    have h1 : ‖pos x‖ ≤ (N : ℝ) := by
      have h2 := norm_le_norm_sub_add (pos x) ((T : ℝ) • basis d 0)
      rw [norm_smul, hbasis, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h2
      have h3 : a * (T : ℝ) ≤ T := by
        have := mul_le_mul_of_nonneg_right ha1.le (Nat.cast_nonneg (α := ℝ) T)
        linarith
      have h4 : (2 : ℝ) * T ≤ N := by exact_mod_cast (show 2 * T ≤ N by omega)
      have h5 : ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T := hx
      linarith
    exact h1
  have hle : c * (T : ℝ) ^ d ≤ ((sitesIn K (farBalls K a T₀) N).ncard : ℝ) :=
    hcount.trans (by exact_mod_cast Set.ncard_le_ncard hsub (sitesIn_finite K _ N))
  refine le_trans ?_ hle
  have h1 : ((latticeBall d N).ncard : ℝ) ≤ (12 * (T : ℝ)) ^ d := by
    have h2 : (latticeBall d N).ncard ≤ (12 * T) ^ d :=
      (ncard_latticeBall_le d N).trans (Nat.pow_le_pow_left (by omega) d)
    exact_mod_cast h2
  have h3 : c / 12 ^ d * (12 * (T : ℝ)) ^ d = c * (T : ℝ) ^ d := by
    rw [mul_pow]; field_simp
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end RigidityAllD

#print axioms RigidityAllD.densityFromCount
