/-
From the lattice points back to the continuum, over triadic cubes.
-/
import RigidityAllD.CubeValues

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

open CubeTools

theorem cubeLaplace : CubeLaplace := by
  intro d hd Cw θ hCw hθ
  set M : ℝ := Real.exp (3 * (Cw * Real.sqrt d)) with hM
  have hM0 : 0 < M := Real.exp_pos _
  set A : ℝ := 4 * M ^ 2 / θ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.sqrt (A + 2 * d), 576 * d, Real.sqrt_pos.2 (by positivity),
    fun Φ L R _ hR hΦ ω K hdens m hm1 hm2 f N hf hN hDf hint => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by omega) hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set b : ℝ := (3 : ℝ) ^ m with hb
  have hb0 : 0 < b := by positivity
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hsR : 24 * Real.sqrt d ≤ Real.sqrt R := by
    have h : (576 : ℝ) * d ≤ R := by exact_mod_cast hR
    have h2 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul (by norm_num), show (576 : ℝ) = 24 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h2
  have hsmall : Real.sqrt d * b ≤ R / 8 := by
    have h1 : Real.sqrt d * b ≤ Real.sqrt d * (3 * Real.sqrt R) :=
      mul_le_mul_of_nonneg_left hm2.le hsd0
    have h2 := mul_le_mul_of_nonneg_right hsR (Real.sqrt_nonneg (R : ℝ))
    rw [Real.mul_self_sqrt hR0.le] at h2
    linarith
  have hbs : b ≤ 3 * scale R := by
    have h1 : Real.sqrt R ≤ scale R := by
      rw [scale_eq hR1, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1) (by norm_num)
    linarith
  have hsc : 0 < scale R := by linarith
  set c : Vertex d → Rd d := fun k => b • latticeEuclideanEmbedding k with hc
  have hci : ∀ k i, c k i = b * (k i : ℝ) := fun k i => rfl
  set N0 : ℤ := 8 * R + 1 with hN0
  set S : Finset (Vertex d) := (Fintype.piFinset fun _ : Fin d => Finset.Icc (-N0) N0).filter
    (fun k => (box (c k) b ∩ annulus d L R 2).Nonempty) with hS
  -- the cubes cover `A_2`
  have hcover : annulus d L R 2 ⊆ ⋃ k ∈ S, box (c k) b := by
    intro z hz
    set k : Vertex d := fun i => ⌊z i / b + 1 / 2⌋ with hk
    have hzk : z ∈ box (c k) b := by
      refine mem_box.2 fun i => ?_
      have h1 := Int.floor_le (z i / b + 1 / 2)
      have h2 := Int.lt_floor_add_one (z i / b + 1 / 2)
      have h3 : b * (z i / b) = z i := mul_div_cancel₀ _ hb0.ne'
      have h4 := mul_le_mul_of_nonneg_left h1 hb0.le
      have h5 := mul_lt_mul_of_pos_left h2 hb0
      rw [mul_add, h3] at h4
      rw [mul_add, h3, mul_add] at h5
      rw [hci]
      simp only [hk]
      exact ⟨by linarith, by linarith⟩
    refine mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
      ⟨z, hzk, hz⟩⟩, hzk⟩
    have hzi : |z i| ≤ 8 * R := by
      have h1 := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at h1
      have h2 := (norm_le_radius L z).trans hz.2
      norm_num at h2
      linarith
    have hq : |z i / b| ≤ 8 * R := by
      rw [abs_div, abs_of_pos hb0]
      exact (div_le_self (abs_nonneg _) hb1).trans hzi
    rw [abs_le] at hq
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · simp only [hN0]
      push_cast
      linarith [hq.1]
    · simp only [hN0]
      push_cast
      linarith [hq.2]
  have hhalf : ∀ k, ∀ z ∈ box (c k) b, ‖z - c k‖ ≤ Real.sqrt d * (b / 2) :=
    fun k z hz => norm_sub_le_of_mem_box hb0.le hz
  have hdiam : ∀ k, ∀ z ∈ box (c k) b, ∀ w ∈ box (c k) b, ‖z - w‖ ≤ Real.sqrt d * b := by
    intro k z hz w hw
    have h1 := hhalf k z hz
    have h2 := hhalf k w hw
    rw [norm_sub_rev] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (c k) w
    linarith
  have hsub : ∀ k ∈ S, box (c k) b ⊆ annulus d L R 3 := by
    intro k hk z hz
    obtain ⟨z0, hz0, hz0A⟩ := (Finset.mem_filter.1 hk).2
    have h1 := hz0A.1
    have h2 := hz0A.2
    norm_num at h1 h2
    have h3 := radius_le_add L z0 z
    have h4 := radius_le_add L z z0
    have h5 := (hdiam k z hz z0 hz0).trans hsmall
    rw [norm_sub_rev] at h3
    refine ⟨?_, ?_⟩
    · norm_num
      linarith
    · norm_num
      linarith
  -- the vertices of the cubes
  have hfin := finite_pos_mem_annulus K L R 3
  set V : Vertex d → Finset K := fun k =>
    hfin.toFinset.filter (fun x => x.val ∈ triadicCube d m k) with hV
  have hbox : ∀ k, ∀ y ∈ triadicCube d m k, latticeEuclideanEmbedding y ∈ box (c k) b := by
    intro k y hy
    refine mem_box.2 fun i => ?_
    have h := abs_lt.1 (hy i)
    rw [← hb] at h
    rw [hci]
    change b * (k i : ℝ) - b / 2 ≤ (y i : ℝ) ∧ (y i : ℝ) < b * (k i : ℝ) + b / 2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcard : ∀ k ∈ S, θ * b ^ d / 2 ≤ ((V k).card : ℝ) := by
    intro k hk
    have hy0 : ∃ y ∈ triadicCube d m k, ‖latticeEuclideanEmbedding y‖ ≤ 100 * R := by
      refine ⟨fun i => 3 ^ m * k i, fun i => ?_, ?_⟩
      · push_cast
        rw [sub_self, abs_zero]
        positivity
      · have he : latticeEuclideanEmbedding (fun i => (3 : ℤ) ^ m * k i) = c k := by
          ext i
          change (((3 : ℤ) ^ m * k i : ℤ) : ℝ) = b * (k i : ℝ)
          push_cast
          rw [hb]
        rw [he]
        obtain ⟨z0, hz0, hz0A⟩ := (Finset.mem_filter.1 hk).2
        have h1 := (norm_le_radius L z0).trans hz0A.2
        norm_num at h1
        have h2 := hhalf k z0 hz0
        rw [norm_sub_rev] at h2
        have h3 := norm_le_norm_add_norm_sub' (c k) z0
        have h4 : (0 : ℝ) ≤ Real.sqrt d * b := mul_nonneg hsd0 hb0.le
        linarith
    have h := hdens m hm1 hm2 k hy0
    have himg : K.supp ∩ triadicCube d m k = Subtype.val '' (↑(V k) : Set K) := by
      ext y
      constructor
      · rintro ⟨hyK, hyT⟩
        refine ⟨⟨y, hyK⟩, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ?_, hyT⟩, rfl⟩
        exact hsub k hk (hbox k y hyT)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.prop, (Finset.mem_filter.1 hx).2⟩
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      pow_mul] at h
    have hbd : b ^ d = ((3 : ℝ) ^ d) ^ m := by rw [hb, ← pow_mul, ← pow_mul, mul_comm]
    have hbd' : ((3 : ℝ) ^ d) ^ m = (3 : ℝ) ^ (d * m) := (pow_mul _ _ _).symm
    rw [hbd, hbd', pow_mul]
    exact h
  -- integrability
  have hIf : IntegrableOn (fun x => (Real.exp (Φ x) * f x) ^ 2) (annulus d L R 3) :=
    (((Real.continuous_exp.comp hΦ.cont).mul hf.continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_annulus L R 3)
  set F : K → ℝ := fun x => (Real.exp (Φ (pos x)) * f (pos x)) ^ 2 with hF
  have hcube : ∀ k ∈ S, ∫ z in box (c k) b, (Real.exp (Φ z) * f z) ^ 2 ≤
      A * (∑ x ∈ V k, F x) +
        2 * d * b ^ 2 * ∫ z in box (c k) b, (Real.exp (Φ z) * N z) ^ 2 := by
    intro k hk
    set Sk := ∑ x ∈ V k, F x with hSk
    have hSk0 : 0 ≤ Sk := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hbd : 0 < b ^ d := pow_pos hb0 d
    have hn := hcard k hk
    have hn0 : (0 : ℝ) < (V k).card := lt_of_lt_of_le (by positivity) hn
    have hpt : ∀ z ∈ box (c k) b, (Real.exp (Φ z) * f z) ^ 2 ≤
        A * Sk / b ^ d + 2 * d * b ^ 2 * (Real.exp (Φ z) * N z) ^ 2 := by
      intro z hz
      have hzA := hsub k hk hz
      set T : ℝ := 2 * d * b ^ 2 * (Real.exp (Φ z) * N z) ^ 2 with hT
      have hone : ∀ x ∈ V k, (Real.exp (Φ z) * f z) ^ 2 ≤ 2 * M ^ 2 * F x + T := by
        intro x hx
        have hxT := (Finset.mem_filter.1 hx).2
        have hxbox : pos x ∈ box (c k) b := hbox k x.val hxT
        have hxA : pos x ∈ annulus d L R 3 := hsub k hk hxbox
        have hdist : ‖pos x - z‖ ≤ Real.sqrt d * b := hdiam k _ hxbox _ hz
        have hdist' : ‖z - pos x‖ ≤ Real.sqrt d * b := by rwa [norm_sub_rev]
        have h2b : Real.sqrt d * b ≤ 2 * Real.sqrt d * b := by
          have := mul_nonneg hsd0 hb0.le
          linarith
        have hmv : ‖f (pos x) - f z‖ ≤ N z * ‖pos x - z‖ :=
          (convex_closedBall z (2 * Real.sqrt d * b)).norm_image_sub_le_of_norm_fderiv_le
            (fun w _ => (hf.differentiable (by simp)).differentiableAt)
            (fun w hw => hDf z hzA w (by rwa [← dist_eq_norm]))
            (Metric.mem_closedBall_self (by positivity))
            (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.trans h2b)
        have hfz : |f z| ≤ |f (pos x)| + Real.sqrt d * b * N z := by
          have h1 := hmv.trans (mul_le_mul_of_nonneg_left hdist (hN z))
          rw [Real.norm_eq_abs, abs_sub_comm] at h1
          have h2 := abs_sub_abs_le_abs_sub (f z) (f (pos x))
          rw [mul_comm (Real.sqrt d * b)]
          linarith
        have hΦz : Real.exp (Φ z) ≤ M * Real.exp (Φ (pos x)) := by
          rw [hM, ← Real.exp_add, Real.exp_le_exp]
          have hlip := hΦ.lip z (annulus_mono L R (by norm_num) hzA) (pos x)
            (annulus_mono L R (by norm_num) hxA)
          have h1 : Cw * ‖z - pos x‖ / scale R ≤ 3 * (Cw * Real.sqrt d) := by
            rw [div_le_iff₀ hsc]
            have h2 := mul_le_mul_of_nonneg_left
              (hdist'.trans (mul_le_mul_of_nonneg_left hbs hsd0)) hCw.le
            exact h2.trans (le_of_eq (by ring))
          linarith [(abs_le.1 hlip).2]
        have hmain : Real.exp (Φ z) * |f z| ≤
            M * (Real.exp (Φ (pos x)) * |f (pos x)|) +
              Real.sqrt d * b * (Real.exp (Φ z) * N z) := by
          refine (mul_le_mul_of_nonneg_left hfz (Real.exp_pos _).le).trans ?_
          rw [mul_add]
          refine add_le_add ?_ (le_of_eq (by ring))
          exact (mul_le_mul_of_nonneg_right hΦz (abs_nonneg _)).trans (le_of_eq (by ring))
        have hsq := pow_le_pow_left₀ (by positivity) hmain 2
        rw [mul_pow, sq_abs, ← mul_pow] at hsq
        refine hsq.trans (add_sq_le.trans (le_of_eq ?_))
        rw [mul_pow M, mul_pow (Real.exp (Φ (pos x))) |f (pos x)|, sq_abs,
          ← mul_pow (Real.exp (Φ (pos x))), mul_pow (Real.sqrt d * b), mul_pow (Real.sqrt d),
          Real.sq_sqrt (Nat.cast_nonneg d)]
        simp only [hF, hT]
        ring
      have hsum := Finset.sum_le_sum hone
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← hSk] at hsum
      have h1 : (Real.exp (Φ z) * f z) ^ 2 ≤ 2 * M ^ 2 * Sk / (V k).card + T := by
        rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
        linarith
      refine h1.trans (add_le_add ?_ le_rfl)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hn).trans (le_of_eq ?_)
      rw [hA]
      field_simp
      ring
    have hIfk := hIf.mono_set (hsub k hk)
    have hINk := hint.mono_set (hsub k hk)
    have hconst : IntegrableOn (fun _ : Rd d => A * Sk / b ^ d) (box (c k) b) :=
      integrableOn_const (volume_box_lt_top _ _).ne
    have h := setIntegral_mono_on hIfk (hconst.add (hINk.const_mul (2 * d * b ^ 2)))
      (measurableSet_box _ _) hpt
    simp only [Pi.add_apply] at h
    rw [integral_add hconst (hINk.const_mul (2 * d * b ^ 2)), setIntegral_const,
      volume_real_box _ hb0.le, integral_const_mul, smul_eq_mul,
      mul_div_cancel₀ _ hbd.ne'] at h
    exact h
  -- the sum over the cubes
  have hdisj : (S : Set (Vertex d)).Pairwise (Function.onFun Disjoint fun k => box (c k) b) :=
    fun k _ k' _ h => disjoint_box hb0 h (hci k) (hci k')
  have hU : (⋃ k ∈ S, box (c k) b) ⊆ annulus d L R 3 := iUnion₂_subset hsub
  have hVd : (S : Set (Vertex d)).PairwiseDisjoint V := by
    intro k hk k' hk' h
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    exact (Set.disjoint_left.1 (hdisj hk hk' h)) (hbox k _ (Finset.mem_filter.1 hx).2)
      (hbox k' _ (Finset.mem_filter.1 hx').2)
  have hsumF : ∑ k ∈ S, ∑ x ∈ V k, F x ≤ ∑ x ∈ hfin.toFinset, F x := by
    rw [← Finset.sum_biUnion hVd]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.2 fun k _ => Finset.filter_subset _ _) fun x _ _ => sq_nonneg _
  have hsumN : ∑ k ∈ S, ∫ z in box (c k) b, (Real.exp (Φ z) * N z) ^ 2 ≤
      ∫ z in annulus d L R 3, (Real.exp (Φ z) * N z) ^ 2 := by
    rw [← integral_biUnion_finset S (fun k _ => measurableSet_box _ _) hdisj
      (fun k hk => hint.mono_set (hsub k hk))]
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hU)
  have hmain : ∫ z in annulus d L R 2, (Real.exp (Φ z) * f z) ^ 2 ≤
      A * (∑ x ∈ hfin.toFinset, F x) +
        2 * d * b ^ 2 * ∫ z in annulus d L R 3, (Real.exp (Φ z) * N z) ^ 2 := by
    refine (setIntegral_mono_set (hIf.mono_set hU) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hcover)).trans ?_
    rw [integral_biUnion_finset S (fun k _ => measurableSet_box _ _) hdisj
      (fun k hk => hIf.mono_set (hsub k hk))]
    refine (Finset.sum_le_sum hcube).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hsumF hA0)
      (mul_le_mul_of_nonneg_left hsumN (by positivity))
  rw [normK_eq_sum hfin, normL2, normL2]
  set s3 := ∑ x ∈ hfin.toFinset, F x with hs3
  set t3 := ∫ z in annulus d L R 3, (Real.exp (Φ z) * N z) ^ 2 with ht3
  have hs0 : 0 ≤ s3 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have ht0 : 0 ≤ t3 := integral_nonneg fun _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hmain.trans ?_
  have h1 : s3 + b ^ 2 * t3 ≤ (Real.sqrt s3 + b * Real.sqrt t3) ^ 2 := by
    rw [add_sq, mul_pow, Real.sq_sqrt hs0, Real.sq_sqrt ht0]
    have : 0 ≤ 2 * Real.sqrt s3 * (b * Real.sqrt t3) := by positivity
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h2 : 0 ≤ A * (b ^ 2 * t3) := by positivity
  have h3 : 0 ≤ 2 * (d : ℝ) * s3 := by positivity
  nlinarith [h2, h3]

end RigidityAllD

#print axioms RigidityAllD.cubeLaplace
