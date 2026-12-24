import IntegerRigidity.CutR

/-!
Size and variation of the dipole profile `c (a . x) / |x|^d` and of its gradient away from the
origin. Calculus along the segment from `x` to `y`, on which the norm is at least three quarters
of the norm of `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutR

variable {d : ℕ}

private lemma norm2_eq (v : Fin d → ℝ) :
    norm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [norm2, Real.norm_eq_abs, sq_abs]

private lemma norm2_nonneg' (v : Fin d → ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma abs_coord_le (v : Fin d → ℝ) (k : Fin d) : |v k| ≤ norm2 v := by
  unfold norm2
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)

private lemma abs_dot_le (u v : Fin d → ℝ) : |∑ i, u i * v i| ≤ norm2 u * norm2 v := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |u i|) (fun i => |v i|)
  simp only [sq_abs] at h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, norm2] using h

private lemma norm2_sq (v : Fin d → ℝ) : norm2 v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm2_segment (x h : Fin d → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hh : norm2 h ≤ norm2 x / 4) : 3 / 4 * norm2 x ≤ norm2 (fun i => x i + t * h i) := by
  have e : (WithLp.toLp 2 (fun i => x i + t * h i) : EuclideanSpace ℝ (Fin d))
      = WithLp.toLp 2 x + t • WithLp.toLp 2 h := by
    ext i
    simp
  rw [norm2_eq (fun i => x i + t * h i), e]
  have h1 := norm_sub_le_norm_add (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
    (t • WithLp.toLp 2 h)
  rw [norm_smul, Real.norm_of_nonneg ht0, ← norm2_eq, ← norm2_eq] at h1
  have h2 : t * norm2 h ≤ norm2 h := mul_le_of_le_one_left (norm2_nonneg' h) ht1
  linarith

/-- The derivative of `|x + t h|^{-m}`. -/
private lemma hasDerivAt_invPow (x h : Fin d → ℝ) (t : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hpos : 0 < norm2 (fun i => x i + t * h i)) :
    HasDerivAt (fun s => (norm2 (fun i => x i + s * h i) ^ m)⁻¹)
      (-(m : ℝ) * (∑ i, (x i + t * h i) * h i) / norm2 (fun i => x i + t * h i) ^ (m + 2)) t := by
  have hq : HasDerivAt (fun s => ∑ i, (x i + s * h i) ^ 2)
      (∑ i, 2 * (x i + t * h i) * h i) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s => x i + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (x i)
    simpa using h1.fun_pow 2
  have hne : (∑ i, (x i + t * h i) ^ 2) ≠ 0 := by
    have : 0 < ∑ i, (x i + t * h i) ^ 2 := by
      have h2 := pow_pos hpos 2
      rwa [norm2_sq] at h2
    exact this.ne'
  have hr : HasDerivAt (fun s => norm2 (fun i => x i + s * h i))
      ((∑ i, 2 * (x i + t * h i) * h i) / (2 * norm2 (fun i => x i + t * h i))) t :=
    hq.sqrt hne
  have h2 : (∑ i, 2 * (x i + t * h i) * h i) = 2 * ∑ i, (x i + t * h i) * h i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at hr
  have h3 := (hr.fun_pow m).fun_inv (pow_ne_zero m hpos.ne')
  refine h3.congr_deriv ?_
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hr0 : norm2 (fun i => x i + t * h i) ≠ 0 := hpos.ne'
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma term_le {T B r : ℝ} {m n : ℕ} (hr : 0 < r) (hmn : m = n + 1)
    (hT : |T| ≤ B * r) : |T / r ^ m| ≤ B / r ^ n := by
  rw [abs_div, abs_of_pos (pow_pos hr m), hmn, pow_succ,
    div_le_div_iff₀ (mul_pos (pow_pos hr n) hr) (pow_pos hr n)]
  have h := mul_le_mul_of_nonneg_right hT (pow_nonneg hr.le n)
  linarith [show B * r * r ^ n = B * (r ^ n * r) by ring]

theorem profileCalculus_holds : ProfileCalculus := by
  intro d hd c
  set M : ℝ := d * (d + 5) * (4 / 3) ^ (d + 1) with hM
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hc0 : 0 ≤ |c| := abs_nonneg c
  refine ⟨|c| * (d * M + d + 1 + M), by positivity, fun a x y hx hy => ?_⟩
  set h : Fin d → ℝ := fun i => y i - x i with hh
  have hyx : y - x = h := rfl
  have hyval : ∀ i, x i + 1 * h i = y i := fun i => by rw [hh]; ring
  have hxval : ∀ i, x i + 0 * h i = x i := fun i => by ring
  have hhx : norm2 h ≤ norm2 x / 4 := hy
  set ρ := norm2 x with hρ
  set H := norm2 h with hH
  set A := norm2 a with hA
  have hA0 : 0 ≤ A := norm2_nonneg' a
  have hH0 : 0 ≤ H := norm2_nonneg' h
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hx
  set r : ℝ → ℝ := fun t => norm2 (fun i => x i + t * h i) with hr
  set S : ℝ → ℝ := fun t => ∑ i, a i * (x i + t * h i) with hS
  set ah : ℝ := ∑ i, a i * h i with hah
  set g : Fin d → ℝ → ℝ := fun k t =>
    c * (a k * (r t ^ d)⁻¹ - d * (S t * (x k + t * h k) * (r t ^ (d + 2))⁻¹)) with hg
  set f : ℝ → ℝ := fun t => c * (S t * (r t ^ d)⁻¹) with hf
  have hrpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 3 / 4 * ρ ≤ r t ∧ 0 < r t := by
    intro t ht
    have h1 := norm2_segment x h t ht.1 ht.2 hhx
    exact ⟨h1, lt_of_lt_of_le (by positivity) h1⟩
  have hSd : ∀ t, HasDerivAt S ah t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s => x i + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (x i)
    exact h1.const_mul (a i)
  have hxd : ∀ (k : Fin d) t, HasDerivAt (fun s => x k + s * h k) (h k) t := by
    intro k t
    simpa using ((hasDerivAt_id t).mul_const (h k)).const_add (x k)
  have hgr : ∀ t, ∑ k, g k t * h k
      = c * (ah * (r t ^ d)⁻¹ - d * (S t * (∑ i, (x i + t * h i) * h i) * (r t ^ (d + 2))⁻¹)) := by
    intro t
    have e : ∀ k, g k t * h k
        = c * (r t ^ d)⁻¹ * (a k * h k)
          - c * d * S t * (r t ^ (d + 2))⁻¹ * ((x k + t * h k) * h k) := by
      intro k
      simp only [hg]
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hah]
    ring
  -- the derivative of the profile along the segment
  have hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (∑ k, g k t * h k) t := by
    intro t ht
    have h1 := hasDerivAt_invPow x h t d (by omega) (hrpos t ht).2
    have h2 := ((hSd t).fun_mul h1).const_mul c
    refine h2.congr_deriv ?_
    rw [hgr]
    simp only [hr]
    ring
  -- the derivative of the gradient along the segment
  have hgd : ∀ (k : Fin d), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ g' : ℝ, HasDerivAt (g k) g' t ∧
      |g'| ≤ |c| * (M * A * H / ρ ^ (d + 1)) := by
    intro k t ht
    obtain ⟨hr34, hr0⟩ := hrpos t ht
    have h1 := hasDerivAt_invPow x h t d (by omega) hr0
    have h2 := hasDerivAt_invPow x h t (d + 2) (by omega) hr0
    have h3 := ((h1.const_mul (a k)).fun_sub
      ((((hSd t).fun_mul (hxd k t)).fun_mul h2).const_mul (d : ℝ))).const_mul c
    refine ⟨_, h3, ?_⟩
    set P : ℝ := ∑ i, (x i + t * h i) * h i with hP
    have hrt : norm2 (fun i => x i + t * h i) = r t := rfl
    rw [hrt, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hPle : |P| ≤ r t * H := abs_dot_le _ _
    have hSle : |S t| ≤ A * r t := abs_dot_le _ _
    have hxk : |x k + t * h k| ≤ r t := abs_coord_le (fun i => x i + t * h i) k
    have hak : |a k| ≤ A := abs_coord_le a k
    have hhk : |h k| ≤ H := abs_coord_le h k
    have hahle : |ah| ≤ A * H := abs_dot_le _ _
    have e : a k * (-(d : ℝ) * P / r t ^ (d + 2))
          - d * ((ah * (x k + t * h k) + S t * h k) * (r t ^ (d + 2))⁻¹
              + S t * (x k + t * h k) * (-((d + 2 : ℕ) : ℝ) * P / r t ^ (d + 2 + 2)))
        = -(d * a k * P / r t ^ (d + 2)) - d * ah * (x k + t * h k) / r t ^ (d + 2)
          - d * S t * h k / r t ^ (d + 2)
          + d * (d + 2) * S t * (x k + t * h k) * P / r t ^ (d + 4) := by
      push_cast
      ring
    rw [e]
    have t1 : |d * a k * P / r t ^ (d + 2)| ≤ d * A * H / r t ^ (d + 1) := by
      refine term_le hr0 rfl ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc (d : ℝ) * |a k| * |P| ≤ d * A * (r t * H) := by gcongr
        _ = d * A * H * r t := by ring
    have t2 : |d * ah * (x k + t * h k) / r t ^ (d + 2)| ≤ d * A * H / r t ^ (d + 1) := by
      refine term_le hr0 rfl ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc (d : ℝ) * |ah| * |x k + t * h k| ≤ d * (A * H) * r t := by gcongr
        _ = d * A * H * r t := by ring
    have t3 : |d * S t * h k / r t ^ (d + 2)| ≤ d * A * H / r t ^ (d + 1) := by
      refine term_le hr0 rfl ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc (d : ℝ) * |S t| * |h k| ≤ d * (A * r t) * H := by gcongr
        _ = d * A * H * r t := by ring
    have t4 : |d * (d + 2) * S t * (x k + t * h k) * P / r t ^ (d + 4)|
        ≤ d * (d + 2) * A * H / r t ^ (d + 1) := by
      have h5 : |d * (d + 2) * S t * (x k + t * h k) * P / r t ^ (d + 4)|
          ≤ d * (d + 2) * A * H * r t ^ 2 / r t ^ (d + 3) := by
        refine term_le hr0 rfl ?_
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ d * (d + 2) by positivity)]
        calc (d : ℝ) * (d + 2) * |S t| * |x k + t * h k| * |P|
            ≤ d * (d + 2) * (A * r t) * r t * (r t * H) := by gcongr
          _ = d * (d + 2) * A * H * r t ^ 2 * r t := by ring
      refine h5.trans (le_of_eq ?_)
      rw [show d + 3 = (d + 1) + 2 by ring, pow_add (r t) (d + 1) 2]
      field_simp
    have hsum : |-(d * a k * P / r t ^ (d + 2)) - d * ah * (x k + t * h k) / r t ^ (d + 2)
          - d * S t * h k / r t ^ (d + 2)
          + d * (d + 2) * S t * (x k + t * h k) * P / r t ^ (d + 4)|
        ≤ d * (d + 5) * A * H / r t ^ (d + 1) := by
      have u1 := abs_le.1 t1
      have u2 := abs_le.1 t2
      have u3 := abs_le.1 t3
      have u4 := abs_le.1 t4
      have esum : (d : ℝ) * (d + 5) * A * H / r t ^ (d + 1)
          = d * A * H / r t ^ (d + 1) + d * A * H / r t ^ (d + 1) + d * A * H / r t ^ (d + 1)
            + d * (d + 2) * A * H / r t ^ (d + 1) := by ring
      rw [esum, abs_le]
      constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2]
    refine hsum.trans ?_
    have hpow : (3 / 4 * ρ) ^ (d + 1) ≤ r t ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) hr34 _
    calc (d : ℝ) * (d + 5) * A * H / r t ^ (d + 1)
        ≤ d * (d + 5) * A * H / (3 / 4 * ρ) ^ (d + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = M * A * H / ρ ^ (d + 1) := by
          rw [hM, mul_pow, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, inv_pow]
          field_simp
  -- the gradient differs little along the segment
  have hgdiff : ∀ (k : Fin d), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |g k t - g k 0| ≤ |c| * (M * A * H / ρ ^ (d + 1)) := by
    intro k t ht
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g k)
      (f' := fun s => deriv (g k) s) (s := Set.Icc (0 : ℝ) 1)
      (C := |c| * (M * A * H / ρ ^ (d + 1)))
      (fun s hs => by
        obtain ⟨g', hg', -⟩ := hgd k s hs
        exact (hg'.differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun s hs => by
        obtain ⟨g', hg', hb⟩ := hgd k s hs
        rw [hg'.deriv, Real.norm_eq_abs]
        exact hb)
      (convex_Icc 0 1) h0 ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
    exact hmv.trans (mul_le_of_le_one_right
      (mul_nonneg hc0 (div_nonneg (by positivity) (by positivity))) ht.2)
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr0x : r 0 = ρ := by
    simp only [hr, hxval]
    exact hρ.symm
  have hr1y : r 1 = norm2 y := by simp only [hr, hyval]
  have hS0 : S 0 = ∑ i, a i * x i := by simp only [hS, hxval]
  have hS1 : S 1 = ∑ i, a i * y i := by simp only [hS, hyval]
  have hg0 : ∀ k, g k 0 = profileGrad c a x k := by
    intro k
    simp only [hg, profileGrad, hr0x, hS0, hxval, ← hρ]
    ring
  have hg1 : ∀ k, g k 1 = profileGrad c a y k := by
    intro k
    simp only [hg, profileGrad, hr1y, hS1, hyval]
    ring
  have hρd1 : 0 < ρ ^ (d + 1) := pow_pos hρ0 _
  have hmono : ∀ {u v q : ℝ}, 0 ≤ u → u ≤ v → 0 ≤ q → |c| * (u * q) ≤ |c| * v * q := by
    intro u v q _ huv hq
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv hq) hc0
  have hdM : (0 : ℝ) ≤ d * M := mul_nonneg hd0 hM0
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · have hf0 : f 0 = profile c a x := by
      simp only [hf, profile, hr0x, hS0, ← hρ]
      ring
    have hf1 : f 1 = profile c a y := by
      simp only [hf, profile, hr1y, hS1]
      ring
    have hlin : ∑ k, profileGrad c a x k * (y k - x k) = ∑ k, g k 0 * h k :=
      Finset.sum_congr rfl fun k _ => by rw [hg0]
    set L := ∑ k, g k 0 * h k with hL
    set B := (d : ℝ) * (|c| * (M * A * H / ρ ^ (d + 1)) * H) with hB
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f t - t * L) (f' := fun t => (∑ k, g k t * h k) - L)
      (s := Set.Icc (0 : ℝ) 1) (C := B)
      (fun s hs => by
        have h1 := (hfd s hs).fun_sub ((hasDerivAt_id s).mul_const L)
        simp only [id_eq, one_mul] at h1
        exact h1.hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, hL, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum
          (g := fun _ => |c| * (M * A * H / ρ ^ (d + 1)) * H) fun k _ => ?_).trans
          (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]))
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hgdiff k s hs) (abs_coord_le h k) (abs_nonneg _)
          (mul_nonneg hc0 (div_nonneg (by positivity) hρd1.le)))
      (convex_Icc 0 1) h0mem h1mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one, one_mul, zero_mul,
      sub_zero] at hmv
    rw [hf0, hf1] at hmv
    have e : profile c a y - profile c a x - ∑ k, profileGrad c a x k * (y k - x k)
        = profile c a y - L - profile c a x := by
      rw [hlin]
      ring
    rw [e, hyx, ← hH]
    refine hmv.trans ?_
    have e2 : B = |c| * ((d * M) * (A * H ^ 2 / ρ ^ (d + 1))) := by
      rw [hB]
      ring
    have e3 : |c| * (d * M + d + 1 + M) * A * H ^ 2 / ρ ^ (d + 1)
        = |c| * (d * M + d + 1 + M) * (A * H ^ 2 / ρ ^ (d + 1)) := by ring
    rw [e2, e3]
    exact hmono hdM (by linarith) (div_nonneg (by positivity) hρd1.le)
  · have h1 := hgdiff k 1 h1mem
    rw [hg1, hg0] at h1
    rw [hyx, ← hH]
    refine h1.trans ?_
    have e2 : |c| * (M * A * H / ρ ^ (d + 1)) = |c| * (M * (A * H / ρ ^ (d + 1))) := by ring
    have e3 : |c| * (d * M + d + 1 + M) * A * H / ρ ^ (d + 1)
        = |c| * (d * M + d + 1 + M) * (A * H / ρ ^ (d + 1)) := by ring
    rw [e2, e3]
    exact hmono hM0 (by linarith) (div_nonneg (by positivity) hρd1.le)
  · have hρd : 0 < ρ ^ d := pow_pos hρ0 _
    have t1 : |a k / ρ ^ d| ≤ A / ρ ^ d := by
      rw [abs_div, abs_of_pos hρd]
      exact div_le_div_of_nonneg_right (abs_coord_le a k) hρd.le
    have t2 : |d * (∑ i, a i * x i) * x k / ρ ^ (d + 2)| ≤ d * A / ρ ^ d := by
      have h5 : |d * (∑ i, a i * x i) * x k / ρ ^ (d + 2)| ≤ d * A * ρ / ρ ^ (d + 1) := by
        refine term_le hρ0 rfl ?_
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hs : |∑ i, a i * x i| ≤ A * ρ := abs_dot_le _ _
        have hxk : |x k| ≤ ρ := abs_coord_le x k
        calc (d : ℝ) * |∑ i, a i * x i| * |x k| ≤ d * (A * ρ) * ρ := by gcongr
          _ = d * A * ρ * ρ := by ring
      refine h5.trans (le_of_eq ?_)
      rw [pow_succ]
      field_simp
    have h2 : |profileGrad c a x k| ≤ |c| * ((d + 1) * (A / ρ ^ d)) := by
      unfold profileGrad
      rw [abs_mul, ← hρ]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hc0
      refine (add_le_add t1 t2).trans (le_of_eq (by ring))
    refine h2.trans ?_
    have e3 : |c| * (d * M + d + 1 + M) * A / ρ ^ d
        = |c| * (d * M + d + 1 + M) * (A / ρ ^ d) := by ring
    rw [e3]
    exact hmono (by positivity) (by linarith) (div_nonneg hA0 hρd.le)

end IntegerRigidity.CutR
