/-
Values at the lattice points are controlled by the values on unit cubes. The cube tools of the first
part are also used for the triadic cubes.
-/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

namespace CubeTools

variable {d : ℕ}

/-! ### The radius and the annuli -/

theorem norm_le_radius (L : ℕ) (x : Rd d) : ‖x‖ ≤ radius L x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (L : ℝ)])

theorem radius_le_add (L : ℕ) (x y : Rd d) : radius L x ≤ radius L y + ‖x - y‖ := by
  have hr : 0 ≤ radius L y := Real.sqrt_nonneg _
  have hy : ‖y‖ ≤ radius L y := norm_le_radius L y
  have hsq : radius L y ^ 2 = (L : ℝ) ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hxy : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
  refine Real.sqrt_le_iff.2 ⟨add_nonneg hr (norm_nonneg _), ?_⟩
  nlinarith [mul_le_mul hxy hxy (norm_nonneg x) (by positivity : (0 : ℝ) ≤ ‖y‖ + ‖x - y‖),
    mul_le_mul_of_nonneg_right hy (norm_nonneg (x - y))]

theorem continuous_radius (L : ℕ) : Continuous (radius (d := d) L) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

theorem isClosed_annulus (L R j : ℕ) : IsClosed (annulus d L R j) :=
  (isClosed_le continuous_const (continuous_radius L)).inter
    (isClosed_le (continuous_radius L) continuous_const)

theorem measurableSet_annulus (L R j : ℕ) : MeasurableSet (annulus d L R j) :=
  (isClosed_annulus L R j).measurableSet

theorem isCompact_annulus (L R j : ℕ) : IsCompact (annulus d L R j) := by
  refine (isCompact_closedBall (0 : Rd d) (2 ^ (j + 1) * R)).of_isClosed_subset
    (isClosed_annulus L R j) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_radius L x).trans hx.2

theorem annulus_mono (L R : ℕ) {i j : ℕ} (h : i ≤ j) : annulus d L R i ⊆ annulus d L R j := by
  intro x hx
  have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ one_le_two h
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  exact ⟨(div_le_div_of_nonneg_left hR (by positivity) h2).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hR)⟩

theorem scale_eq {R : ℕ} (hR : 1 ≤ R) : scale R = (R : ℝ) ^ (7 / 8 : ℝ) := by
  have h : (0 : ℝ) < R := by exact_mod_cast hR
  rw [scale, tau, div_eq_iff (Real.rpow_pos_of_pos h _).ne', ← Real.rpow_add h]
  norm_num

/-! ### Half-open cubes -/

/-- The half-open cube with centre `c` and side `b`. -/
def box (c : Rd d) (b : ℝ) : Set (Rd d) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Ico (c i - b / 2) (c i + b / 2))

theorem mem_box {c : Rd d} {b : ℝ} {z : Rd d} :
    z ∈ box c b ↔ ∀ i, c i - b / 2 ≤ z i ∧ z i < c i + b / 2 := by
  simp [box, Set.mem_pi]

theorem measurableSet_box (c : Rd d) (b : ℝ) : MeasurableSet (box c b) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

theorem volume_box (c : Rd d) (b : ℝ) : volume (box c b) = ENNReal.ofReal b ^ d := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have h : ∀ i : Fin d, c i + b / 2 - (c i - b / 2) = b := fun i => by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_box_lt_top (c : Rd d) (b : ℝ) : volume (box c b) < ⊤ := by
  rw [volume_box]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem volume_real_box (c : Rd d) {b : ℝ} (hb : 0 ≤ b) : volume.real (box c b) = b ^ d := by
  rw [Measure.real, volume_box, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb]

theorem norm_sub_le_of_mem_box {c : Rd d} {b : ℝ} (hb : 0 ≤ b) {z : Rd d} (hz : z ∈ box c b) :
    ‖z - c‖ ≤ Real.sqrt d * (b / 2) := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖(z - c) i‖ ^ 2 ≤ (d : ℝ) * (b / 2) ^ 2 := by
    have : ∀ i : Fin d, ‖(z - c) i‖ ^ 2 ≤ (b / 2) ^ 2 := fun i => by
      have hi := mem_box.1 hz i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ b / 2)]

/-- Cubes of one side `b` around different points of `b ℤ^d` do not meet. -/
theorem disjoint_box {b : ℝ} (hb : 0 < b) {k k' : Vertex d} (h : k ≠ k') {c c' : Rd d}
    (hc : ∀ i, c i = b * (k i : ℝ)) (hc' : ∀ i, c' i = b * (k' i : ℝ)) :
    Disjoint (box c b) (box c' b) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  refine h (funext fun i => ?_)
  have h1 := mem_box.1 hz i
  have h2 := mem_box.1 hz' i
  rw [hc] at h1
  rw [hc'] at h2
  have h3 : b * ((k i : ℝ) - (k' i : ℝ)) < b * 1 := by linarith [h1.1, h2.2]
  have h4 : b * ((k' i : ℝ) - (k i : ℝ)) < b * 1 := by linarith [h1.2, h2.1]
  have h5 : k i - k' i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h3 hb.le
  have h6 : k' i - k i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h4 hb.le
  omega

/-! ### Vertices of a component in a bounded set -/

theorem pos_apply {ω : Configuration d} {K : OpenComponent ω} (x : K) (i : Fin d) :
    pos x i = (x.val i : ℝ) := rfl

theorem finite_vertices_norm_le (M : ℝ) :
    {y : Vertex d | ‖latticeEuclideanEmbedding y‖ ≤ M}.Finite := by
  refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset fun y hy => ?_
  intro i _
  have h : |(y i : ℝ)| ≤ M := by
    have h1 := PiLp.norm_apply_le (latticeEuclideanEmbedding y) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hy
  have h2 : |(y i : ℝ)| ≤ (⌈M⌉ : ℝ) := h.trans (Int.le_ceil M)
  rw [abs_le] at h2
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

theorem finite_pos_mem_annulus {ω : Configuration d} (K : OpenComponent ω) (L R j : ℕ) :
    {x : K | pos x ∈ annulus d L R j}.Finite := by
  refine ((finite_vertices_norm_le (d := d) (2 ^ (j + 1) * R)).preimage
    Subtype.val_injective.injOn).subset fun x hx => ?_
  exact (norm_le_radius L (pos x)).trans hx.2

theorem normK_eq_sum {ω : Configuration d} {K : OpenComponent ω} {A : Set (Rd d)}
    (h : {x : K | pos x ∈ A}.Finite) (g : K → ℝ) :
    normK A g = Real.sqrt (∑ x ∈ h.toFinset, g x ^ 2) := by
  rw [normK]
  congr 1
  rw [tsum_eq_sum (s := h.toFinset) fun x hx => by
    exact Set.indicator_of_notMem (fun hx' => hx (h.mem_toFinset.2 hx')) _]
  exact Finset.sum_congr rfl fun x hx =>
    Set.indicator_of_mem (show x ∈ {x : K | pos x ∈ A} from h.mem_toFinset.1 hx) _

end CubeTools

open CubeTools

theorem cubeValues : CubeValues := by
  intro d _ Cw hCw
  set M : ℝ := Real.exp (Cw * Real.sqrt d) with hM
  have hM0 : 0 < M := Real.exp_pos _
  refine ⟨Real.sqrt (2 * M ^ 2 * (1 + d)), 2 * d + 1, by positivity,
    fun Φ L R _ hR hΦ ω K U N hU hN hDU hint => ?_⟩
  have hR1 : 1 ≤ R := le_trans (Nat.le_add_left 1 (2 * d)) hR
  have hRr : 2 * (d : ℝ) + 1 ≤ R := by exact_mod_cast hR
  have hsd : Real.sqrt d ≤ (d : ℝ) :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg d, by exact_mod_cast Nat.le_self_pow two_ne_zero d⟩
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsc : (1 : ℝ) ≤ scale R := by
    rw [scale_eq hR1]
    exact Real.one_le_rpow (by exact_mod_cast hR1) (by norm_num)
  set A1 := annulus d L R 1 with hA1
  -- integrability on `A_1`
  have hIU : IntegrableOn (fun x => (Real.exp (Φ x) * U x) ^ 2) A1 :=
    (((Real.continuous_exp.comp hΦ.cont).mul hU.continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_annulus L R 1)
  set g : Rd d → ℝ := fun z =>
    2 * M ^ 2 * ((Real.exp (Φ z) * U z) ^ 2 + d * (Real.exp (Φ z) * N z) ^ 2) with hg
  have hIg : IntegrableOn g A1 := (hIU.add (hint.const_mul (d : ℝ))).const_mul (2 * M ^ 2)
  have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
  -- the unit cubes
  set Q : K → Set (Rd d) := fun x => box (pos x) 1 with hQ
  have hfin := finite_pos_mem_annulus K L R 0
  have hmem : ∀ x ∈ hfin.toFinset, pos x ∈ annulus d L R 0 := fun x hx => hfin.mem_toFinset.1 hx
  have hnear : ∀ x : K, ∀ z ∈ Q x, ‖z - pos x‖ ≤ Real.sqrt d := fun x z hz =>
    (norm_sub_le_of_mem_box zero_le_one hz).trans (mul_le_of_le_one_right hsd0 (by norm_num))
  have hsub : ∀ x ∈ hfin.toFinset, Q x ⊆ A1 := by
    intro x hx z hz
    have h0 := hmem x hx
    have h1 := h0.1
    have h2 := h0.2
    rw [pow_zero, div_one] at h1
    rw [zero_add, pow_one] at h2
    have hz1 := hnear x z hz
    have h3 := radius_le_add L z (pos x)
    have h4 := radius_le_add L (pos x) z
    rw [norm_sub_rev] at h4
    refine ⟨?_, ?_⟩
    · rw [pow_one]
      linarith
    · norm_num
      linarith
  have hpt : ∀ x ∈ hfin.toFinset, ∀ z ∈ Q x, (Real.exp (Φ (pos x)) * U (pos x)) ^ 2 ≤ g z := by
    intro x hx z hz
    have hzA := hsub x hx hz
    have hz1 := hnear x z hz
    have hz2 : ‖pos x - z‖ ≤ Real.sqrt d := by rwa [norm_sub_rev]
    have hmv : ‖U (pos x) - U z‖ ≤ N z * ‖pos x - z‖ :=
      (convex_closedBall z (Real.sqrt d)).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => (hU.differentiable (by simp)).differentiableAt)
        (fun w hw => hDU z hzA w (by rwa [← dist_eq_norm]))
        (Metric.mem_closedBall_self hsd0) (by rwa [Metric.mem_closedBall, dist_eq_norm])
    have hUx : |U (pos x)| ≤ |U z| + Real.sqrt d * N z := by
      have h1 := hmv.trans (mul_le_mul_of_nonneg_left hz2 (hN z))
      rw [Real.norm_eq_abs] at h1
      have h2 := abs_sub_abs_le_abs_sub (U (pos x)) (U z)
      rw [mul_comm (Real.sqrt d)]
      linarith
    have hΦx : Real.exp (Φ (pos x)) ≤ M * Real.exp (Φ z) := by
      rw [hM, ← Real.exp_add, Real.exp_le_exp]
      have hlip := hΦ.lip (pos x) (annulus_mono L R (by norm_num) (hmem x hx)) z
        (annulus_mono L R (by norm_num) hzA)
      have h1 : Cw * ‖pos x - z‖ / scale R ≤ Cw * Real.sqrt d :=
        (div_le_self (mul_nonneg hCw.le (norm_nonneg _)) hsc).trans
          (mul_le_mul_of_nonneg_left hz2 hCw.le)
      linarith [(abs_le.1 hlip).2]
    have hmain : Real.exp (Φ (pos x)) * |U (pos x)| ≤
        M * (Real.exp (Φ z) * |U z| + Real.sqrt d * (Real.exp (Φ z) * N z)) := by
      refine (mul_le_mul hΦx hUx (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have hsq := pow_le_pow_left₀ (by positivity) hmain 2
    rw [mul_pow, sq_abs, ← mul_pow] at hsq
    refine hsq.trans ?_
    have h2 := add_sq_le (a := Real.exp (Φ z) * |U z|)
      (b := Real.sqrt d * (Real.exp (Φ z) * N z))
    rw [mul_pow (Real.sqrt d), Real.sq_sqrt (Nat.cast_nonneg d), mul_pow (Real.exp (Φ z)) |U z|,
      sq_abs, ← mul_pow (Real.exp (Φ z)) (U z)] at h2
    refine (le_of_eq (mul_pow _ _ 2)).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg M)).trans (le_of_eq ?_)
    simp only [hg]
    ring
  have hcube : ∀ x ∈ hfin.toFinset,
      (Real.exp (Φ (pos x)) * U (pos x)) ^ 2 ≤ ∫ z in Q x, g z := by
    intro x hx
    have hvol : volume.real (Q x) = 1 := by
      simp only [hQ]
      rw [volume_real_box _ zero_le_one, one_pow]
    have h := setIntegral_mono_on (μ := volume) (s := Q x)
      (f := fun _ => (Real.exp (Φ (pos x)) * U (pos x)) ^ 2) (g := g)
      (integrableOn_const (volume_box_lt_top _ _).ne) (hIg.mono_set (hsub x hx))
      (measurableSet_box _ _) (hpt x hx)
    rwa [setIntegral_const, hvol, one_smul] at h
  have hsum : ∑ x ∈ hfin.toFinset, (Real.exp (Φ (pos x)) * U (pos x)) ^ 2 ≤ ∫ z in A1, g z := by
    refine (Finset.sum_le_sum hcube).trans ?_
    rw [← integral_biUnion_finset hfin.toFinset (fun x _ => measurableSet_box _ _)
      (fun x _ y _ hxy => disjoint_box one_pos (fun h => hxy (Subtype.ext h))
        (fun i => by rw [pos_apply, one_mul]) (fun i => by rw [pos_apply, one_mul]))
      (fun x hx => hIg.mono_set (hsub x hx))]
    exact setIntegral_mono_set hIg (Eventually.of_forall hg0)
      (Eventually.of_forall (iUnion₂_subset hsub))
  have hIN : ∫ z in A1, g z = 2 * M ^ 2 * ((∫ z in A1, (Real.exp (Φ z) * U z) ^ 2) +
      d * ∫ z in A1, (Real.exp (Φ z) * N z) ^ 2) := by
    simp only [hg]
    rw [integral_const_mul, integral_add hIU (hint.const_mul (d : ℝ)), integral_const_mul]
  rw [normK_eq_sum hfin, normL2, normL2]
  set a := ∫ z in A1, (Real.exp (Φ z) * U z) ^ 2 with ha
  set b := ∫ z in A1, (Real.exp (Φ z) * N z) ^ 2 with hb
  have ha0 : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have hab : a + d * b ≤ (1 + d) * (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
      nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    have h2 : a + d * b ≤ (1 + d) * (a + b) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ha0]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hsum.trans (hIN.le.trans ?_)
  rw [mul_assoc (2 * M ^ 2)]
  exact mul_le_mul_of_nonneg_left hab (by positivity)

end RigidityAllD

#print axioms RigidityAllD.cubeValues
