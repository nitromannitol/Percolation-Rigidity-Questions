/- The choice of `δ`: the two shifted weights keep the derivative bounds and the trace bound, have
a gradient away from their axis, and the larger one has the larger transverse distance. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

/-- `Y(x) = x + a r(x) e₂`. -/
private def shiftMap (L : ℕ) (a : ℝ) (x : Rd d) : Rd d := x + (a * radius L x) • basis d 1

private lemma contDiff_shiftMap {L : ℕ} (hL : 1 ≤ L) (a : ℝ) :
    ContDiff ℝ ∞ (shiftMap (d := d) L a) :=
  contDiff_id.add ((contDiff_const.mul (contDiff_radius hL)).smul contDiff_const)

private lemma hasDerivAt_radius_line {L : ℕ} (hL : 1 ≤ L) (x u : Rd d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => radius L (x + t • u))
      ((inner ℝ x u + t * ‖u‖ ^ 2) / radius L (x + t • u)) t := by
  set c : ℝ := inner ℝ x u with hc
  set S : ℝ := (L : ℝ) ^ 2 + ‖x‖ ^ 2 with hS
  set q : ℝ → ℝ := fun t => S + 2 * t * c + t ^ 2 * ‖u‖ ^ 2 with hq
  have hqe : ∀ t : ℝ, (L : ℝ) ^ 2 + ‖x + t • u‖ ^ 2 = q t := by
    intro t
    rw [norm_add_smul_sq_line]
    simp only [hq, hS, hc]
    ring
  have hqpos : 0 < q t := hqe t ▸ sq_add_pos hL _
  have hq' : HasDerivAt q (2 * c + 2 * t * ‖u‖ ^ 2) t := by
    have h1 : HasDerivAt (fun t : ℝ => S + 2 * t * c + t ^ 2 * ‖u‖ ^ 2)
        (0 + 2 * 1 * c + 2 * t ^ 1 * 1 * ‖u‖ ^ 2) t :=
      ((hasDerivAt_const t S).add (((hasDerivAt_id t).const_mul 2).mul_const c)).add
        (((hasDerivAt_id t).pow 2).mul_const _)
    exact h1.congr_deriv (by ring)
  have e : ∀ s : ℝ, radius L (x + s • u) = Real.sqrt (q s) := by
    intro s
    unfold radius
    rw [hqe]
  have e' : (fun t : ℝ => radius L (x + t • u)) = fun s => Real.sqrt (q s) := funext e
  rw [e', e]
  refine (hq'.sqrt hqpos.ne').congr_deriv ?_
  have h2 : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.2 hqpos).ne'
  field_simp

private lemma hasDerivAt_shift_line {L : ℕ} (hL : 1 ≤ L) (a : ℝ) (x u : Rd d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => shiftMap L a (x + t • u))
      (u + (a * ((inner ℝ x u + t * ‖u‖ ^ 2) / radius L (x + t • u))) • basis d 1) t :=
  (line_hasDerivAt x u t).add (((hasDerivAt_radius_line hL x u t).const_mul a).smul_const _)

private lemma fderiv_shiftMap {L : ℕ} (hL : 1 ≤ L) (a : ℝ) (x w : Rd d) :
    fderiv ℝ (shiftMap L a) x w = w + (a * (inner ℝ x w / radius L x)) • basis d 1 := by
  have h1 := (((contDiff_shiftMap (d := d) hL a).differentiable (by simp))
    (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt x w 0)
  have h2 := h1.unique (hasDerivAt_shift_line hL a x w 0)
  simpa using h2

/-- The second derivative of `φ ∘ Y` along a line. -/
private lemma D2_comp_shift {L : ℕ} (hL : 1 ≤ L) (a : ℝ) {φ : Rd d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x u : Rd d) (hu : ‖u‖ = 1) :
    D2 (fun z => φ (shiftMap L a z)) x u u =
      fderiv ℝ (fderiv ℝ φ) (shiftMap L a x)
          (u + (a * (inner ℝ x u / radius L x)) • basis d 1)
          (u + (a * (inner ℝ x u / radius L x)) • basis d 1)
        + fderiv ℝ φ (shiftMap L a x)
          ((a * ((radius L x - inner ℝ x u * (inner ℝ x u / radius L x)) / radius L x ^ 2))
            • basis d 1) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le two_le_smooth
  have hdφ : Differentiable ℝ φ := hφ2.differentiable (by norm_num)
  have hddφ : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hcd : ContDiff ℝ 2 (fun z => φ (shiftMap L a z)) :=
    hφ2.comp ((contDiff_shiftMap hL a).of_le two_le_smooth)
  set ℓ : ℝ → Rd d := fun t => shiftMap L a (x + t • u) with hℓ
  set ℓ' : ℝ → Rd d := fun t =>
    u + (a * ((inner ℝ x u + t * ‖u‖ ^ 2) / radius L (x + t • u))) • basis d 1 with hℓ'
  have h1 : ∀ t, HasDerivAt ℓ (ℓ' t) t := fun t => hasDerivAt_shift_line hL a x u t
  have hr0 : 0 < radius L x := radius_pos hL x
  have hnum : HasDerivAt (fun t : ℝ => inner ℝ x u + t * ‖u‖ ^ 2) 1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (‖u‖ ^ 2)).const_add (inner ℝ x u : ℝ)
    rw [hu] at this ⊢
    simpa using this
  have hden : HasDerivAt (fun t : ℝ => radius L (x + t • u)) (inner ℝ x u / radius L x) 0 := by
    simpa using hasDerivAt_radius_line hL x u 0
  have h2 : HasDerivAt ℓ'
      ((a * ((radius L x - inner ℝ x u * (inner ℝ x u / radius L x)) / radius L x ^ 2))
        • basis d 1) 0 := by
    have h3 := hnum.div hden (by simpa using hr0.ne')
    have h4 := ((h3.const_mul a).smul_const (basis d 1)).const_add u
    refine h4.congr_deriv ?_
    simp [hu]
  have h5 : HasDerivAt (fun t => fderiv ℝ φ (ℓ t) (ℓ' t))
      (fderiv ℝ (fderiv ℝ φ) (ℓ 0) (ℓ' 0) (ℓ' 0) + fderiv ℝ φ (ℓ 0)
        ((a * ((radius L x - inner ℝ x u * (inner ℝ x u / radius L x)) / radius L x ^ 2))
          • basis d 1)) 0 :=
    ((hddφ (ℓ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1 0)).clm_apply h2
  have h6 := D2_of_line hcd x u (g := fun t => fderiv ℝ φ (ℓ t) (ℓ' t))
    (fun t => (hdφ (ℓ t)).hasFDerivAt.comp_hasDerivAt t (h1 t)) h5
  have e0 : ℓ 0 = shiftMap L a x := by simp [hℓ]
  have e1 : ℓ' 0 = u + (a * (inner ℝ x u / radius L x)) • basis d 1 := by simp [hℓ']
  rw [h6, e0, e1]

set_option maxHeartbeats 800000 in
theorem pShifted_of : PParams → PPhiBounds → PShifted := by
  intro hPar hB d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨μ, ε, hμ, hε, hε', hlog, hpar⟩ := hPar d hd
  obtain ⟨CB, hCB, hbd⟩ := hB d hd1 ⟨μ, ε, 0⟩ hε hε'
  obtain ⟨Cr, hCr, hrb⟩ := radius_rpow_bound d 1
  set δ : ℝ := min (ε / 20) (min (1 / (131072 * CB)) (min (1 / Cr) (1 / 320))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by norm_num)))
  have hδε : δ < ε / 10 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδB : δ ≤ 1 / (131072 * CB) := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ 1 / Cr :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ320 : δ ≤ 1 / 320 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδCB : δ * CB ≤ 1 / 131072 := by
    have h1 := mul_le_mul_of_nonneg_right hδB hCB.le
    have h2 : 1 / (131072 * CB) * CB = 1 / 131072 := by field_simp
    linarith
  have hδCr : δ * Cr ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hδr hCr.le
    rwa [one_div_mul_cancel hCr.ne'] at h1
  refine ⟨⟨μ, ε, δ⟩, ⟨hμ, hε, hε', hδ0, hδε⟩, hlog, ?_⟩
  set P : WeightParams := ⟨μ, ε, δ⟩ with hP
  set c : ℝ := min (1 / 1024) (δ / 256) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨6144 * CB, c, by positivity, hc0, fun L hLd i hi => ?_⟩
  have hL1 := isDyadic_one_le hLd
  set a : ℝ := (i : ℝ) * δ with haδ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hδ0.le
  have haδ' : a ≤ δ := by
    have h1 : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hi
    have h2 := mul_le_mul_of_nonneg_right h1 hδ0.le
    rw [one_mul] at h2
    exact h2
  obtain ⟨φ, hφdef⟩ : ∃ φ : Rd d → ℝ, φ = phi P L := ⟨_, rfl⟩
  have hφ0 : φ = phi ⟨μ, ε, 0⟩ L := by
    rw [hφdef]
    rfl
  have hφ : ContDiff ℝ ∞ φ := hφ0 ▸ (hbd L hLd).1
  have hφb : ∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j φ x‖ ≤ CB * radius L x ^ ((1 / 8 : ℝ) - j) :=
    hφ0 ▸ (hbd L hLd).2
  have hSh : phiShift (d := d) P L i = fun z => φ (shiftMap L a z) := by
    rw [hφdef]
    rfl
  have hYsh : ∀ x : Rd d, shifted P L i x = shiftMap L a x := fun _ => rfl
  have hYcd : ContDiff ℝ ∞ (shiftMap (d := d) L a) := contDiff_shiftMap hL1 a
  have hcomp : ContDiff ℝ ∞ (fun z => φ (shiftMap L a z)) := hφ.comp hYcd
  have he2 : ‖basis d 1‖ = 1 := norm_basis (by omega)
  -- the radius at the shifted point
  have hrY : ∀ x : Rd d, radius L x / 2 ≤ radius L (shiftMap L a x) ∧
      radius L (shiftMap L a x) ≤ 2 * radius L x := by
    intro x
    have hr0 : 0 < radius L x := radius_pos hL1 x
    have hdist : ‖shiftMap L a x - x‖ = a * radius L x := by
      unfold shiftMap
      rw [add_sub_cancel_left, norm_smul, he2, mul_one,
        Real.norm_of_nonneg (mul_nonneg ha0 hr0.le)]
    have h1 := weight_radius_le_add L x (shiftMap L a x)
    have h2 := weight_radius_le_add L (shiftMap L a x) x
    rw [norm_sub_rev] at h2
    rw [hdist] at h1 h2
    have h3 : a * radius L x ≤ 1 / 320 * radius L x :=
      mul_le_mul_of_nonneg_right (haδ'.trans hδ320) hr0.le
    constructor <;> linarith
  have hpow : ∀ x : Rd d, ∀ β : ℝ, -4 ≤ β → β ≤ 1 →
      radius L (shiftMap L a x) ^ β ≤ 16 * radius L x ^ β := fun x β h1 h2 =>
    rpow_comparable (radius_pos hL1 x) (hrY x).1 (hrY x).2 h1 h2
  have hφY : ∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j φ (shiftMap L a x)‖ ≤ 16 * CB * radius L x ^ ((1 / 8 : ℝ) - j) := by
    intro x j hj
    have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine (hφb _ j hj).trans ?_
    have := mul_le_mul_of_nonneg_left (hpow x ((1 / 8 : ℝ) - j) (by linarith) (by linarith)) hCB.le
    linarith
  rw [hSh]
  refine ⟨hcomp, fun x j hj => ?_, fun x u v huv => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- derivative bounds, by rescaling
    set R : ℝ := radius L x with hR
    have hR0 : 0 < R := radius_pos hL1 x
    set f : Rd d → Rd d := fun z => R⁻¹ • shiftMap L a z with hf
    set g : Rd d → ℝ := fun w => φ (R • w) with hg
    have hfcd : ContDiff ℝ ∞ f := hYcd.const_smul _
    have hgcd : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.const_smul _)
    have hgf : (fun z => φ (shiftMap L a z)) = g ∘ f := by
      funext z
      simp only [hg, hf, Function.comp_apply, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have hfx : R • f x = shiftMap L a x := by
      simp only [hf, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have hC : ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k g (f x)‖ ≤ 16 * CB * R ^ (1 / 8 : ℝ) := by
      intro k hk
      have hk4 : k ≤ 4 := hk.trans hj
      have h1 := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := k) (f := φ) R
        (hφ.of_le (by exact_mod_cast le_top))
      rw [hg, h1]
      simp only
      rw [hfx, norm_smul, Real.norm_of_nonneg (pow_nonneg hR0.le _)]
      have h2 := mul_le_mul_of_nonneg_left (hφY x k hk4) (pow_nonneg hR0.le k)
      refine h2.trans_eq ?_
      rw [← hR, Real.rpow_sub hR0, Real.rpow_natCast]
      field_simp
    have hD : ∀ k : ℕ, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k f x‖ ≤ (2 / R) ^ k := by
      intro k hk1 hk
      have hk4 : k ≤ 4 := hk.trans hj
      set Λ : ℝ →L[ℝ] Rd d := (ContinuousLinearMap.id ℝ ℝ).smulRight (a • basis d 1) with hΛ
      have hΛn : ‖Λ‖ ≤ a := by
        refine ContinuousLinearMap.opNorm_le_bound _ ha0 (fun t => ?_)
        simp only [hΛ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          norm_smul, he2, mul_one, Real.norm_of_nonneg ha0]
        exact (mul_comm _ _).le
      have hYe : shiftMap (d := d) L a = (fun z => z) + (Λ ∘ fun z => radius L z) := by
        funext z
        simp only [shiftMap, hΛ, Pi.add_apply, Function.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
        rw [mul_comm]
      have hrk : ContDiffAt ℝ k (fun z : Rd d => radius L z) x :=
        ((contDiff_radius hL1).of_le (by exact_mod_cast le_top)).contDiffAt
      have hid : ContDiffAt ℝ k (fun z : Rd d => z) x := contDiffAt_id
      have hYk : ContDiffAt ℝ k (shiftMap (d := d) L a) x :=
        (hYcd.of_le (by exact_mod_cast le_top)).contDiffAt
      have hfe : f = R⁻¹ • shiftMap (d := d) L a := rfl
      have h1 : ‖iteratedFDeriv ℝ k (Λ ∘ fun z : Rd d => radius L z) x‖ ≤
          a * (Cr * R ^ ((1 : ℝ) - k)) := by
        refine (Λ.norm_iteratedFDeriv_comp_left hrk le_rfl).trans ?_
        have h2 := hrb L hL1 x k hk4
        simp only [Real.rpow_one] at h2
        exact mul_le_mul hΛn h2 (norm_nonneg _) ha0
      have h3 : ‖iteratedFDeriv ℝ k (fun z : Rd d => z) x‖ ≤ if k = 1 then 1 else 0 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [← norm_iteratedFDeriv_fderiv]
        have e : fderiv ℝ (fun z : Rd d => z) =
            fun _ => ContinuousLinearMap.id ℝ (Rd d) := by
          funext z
          exact fderiv_fun_id
        rw [e]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [ite_eq_left rfl, norm_iteratedFDeriv_zero]
          exact ContinuousLinearMap.norm_id_le
        · rw [iteratedFDeriv_const_of_ne (by omega), ite_eq_right (by omega)]
          simp
      have h4 : ‖iteratedFDeriv ℝ k (shiftMap (d := d) L a) x‖ ≤
          (if k = 1 then 1 else 0) + a * (Cr * R ^ ((1 : ℝ) - k)) := by
        have hcl : ContDiffAt ℝ k (Λ ∘ fun z : Rd d => radius L z) x :=
          Λ.contDiff.contDiffAt.comp x hrk
        rw [hYe, iteratedFDeriv_add_apply hid hcl]
        exact (norm_add_le _ _).trans (add_le_add h3 h1)
      have h5 : a * Cr ≤ 1 := (mul_le_mul_of_nonneg_right haδ' hCr.le).trans hδCr
      have e2 : R ^ ((1 : ℝ) - k) = R * (R⁻¹) ^ k := by
        rw [Real.rpow_sub hR0, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
      rw [hfe, iteratedFDeriv_const_smul_apply hYk, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
      refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hR0.le)).trans ?_
      have h6 : R⁻¹ * (a * (Cr * R ^ ((1 : ℝ) - k))) ≤ (R⁻¹) ^ k := by
        have e3 : R⁻¹ * (a * (Cr * R ^ ((1 : ℝ) - k))) = a * Cr * (R⁻¹) ^ k := by
          rw [e2]
          field_simp
        rw [e3]
        exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.2 hR0.le) _) h5
      have e4 : (2 / R) ^ k = 2 ^ k * (R⁻¹) ^ k := by rw [div_eq_mul_inv, mul_pow]
      have h7 : (2 : ℝ) ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
      have h8 : 0 ≤ (R⁻¹) ^ k := pow_nonneg (inv_nonneg.2 hR0.le) _
      have h9 : R⁻¹ * (if k = 1 then (1 : ℝ) else 0) ≤ (R⁻¹) ^ k := by
        split_ifs with h
        · rw [h, pow_one, mul_one]
        · rw [mul_zero]
          exact h8
      rw [mul_add, e4]
      nlinarith [mul_le_mul_of_nonneg_right h7 h8]
    have h := norm_iteratedFDeriv_comp_le hgcd hfcd
      (n := j) (by exact_mod_cast le_top) x hC hD
    rw [hgf]
    refine h.trans ?_
    have hfac : (j.factorial : ℝ) ≤ 24 := by
      have : j.factorial ≤ 24 := (Nat.factorial_le hj).trans_eq (by decide)
      exact_mod_cast this
    have h2j : (2 : ℝ) ^ j ≤ 16 := by
      refine (pow_le_pow_right₀ one_le_two hj).trans_eq ?_
      norm_num
    have e5 : R ^ (1 / 8 : ℝ) * (2 / R) ^ j = 2 ^ j * R ^ ((1 / 8 : ℝ) - j) := by
      rw [Real.rpow_sub hR0, Real.rpow_natCast, div_pow]
      ring
    have hRp : 0 ≤ R ^ ((1 / 8 : ℝ) - j) := Real.rpow_nonneg hR0.le _
    calc (j.factorial : ℝ) * (16 * CB * R ^ (1 / 8 : ℝ)) * (2 / R) ^ j
        = (j.factorial : ℝ) * 2 ^ j * (16 * CB * R ^ ((1 / 8 : ℝ) - j)) := by
          linear_combination ((j.factorial : ℝ) * 16 * CB) * e5
      _ ≤ 24 * 16 * (16 * CB * R ^ ((1 / 8 : ℝ) - j)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hfac h2j (by positivity) (by norm_num)) ?_
          positivity
      _ = 6144 * CB * R ^ ((1 / 8 : ℝ) - j) := by ring
  · -- the trace on two-planes
    set r : ℝ := radius L x with hr
    have hr0 : 0 < r := radius_pos hL1 x
    set y : Rd d := shiftMap L a x with hy
    set ρ : ℝ := r ^ ((1 / 8 : ℝ) - 2) with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
    set B := fderiv ℝ (fderiv ℝ φ) y with hBdef
    have hBb : ∀ z w : Rd d, |B z w| ≤ 16 * CB * ρ * (‖z‖ * ‖w‖) := by
      intro z w
      have h1 := (iteratedFDeriv ℝ 2 φ y).le_opNorm ![z, w]
      rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h2 := hφY x 2 (by norm_num)
      rw [Nat.cast_ofNat] at h2
      exact h2
    have hD1 : ‖fderiv ℝ φ y‖ ≤ 16 * CB * r ^ ((1 / 8 : ℝ) - 1) := by
      have h1 := hφY x 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one, Nat.cast_one] at h1
    have hone : ∀ w : Rd d, ‖w‖ = 1 →
        D2 φ y w w - 64 * (δ * CB) * ρ ≤ D2 (fun z => φ (shiftMap L a z)) x w w := by
      intro w hw
      rw [D2_comp_shift hL1 a hφ x w hw, D2_eq_fderiv, ← hr, ← hy, ← hBdef]
      set s : ℝ := inner ℝ x w with hs
      have hsr : |s| ≤ r := by
        have h1 := abs_real_inner_le_norm x w
        rw [hw, mul_one] at h1
        exact h1.trans (weight_norm_le_radius L x)
      set p : ℝ := a * (s / r) with hp
      have hpδ : |p| ≤ δ := by
        rw [hp, abs_mul, abs_of_nonneg ha0, abs_div, abs_of_pos hr0]
        have h1 : |s| / r ≤ 1 := (div_le_one hr0).2 hsr
        exact (mul_le_of_le_one_right ha0 h1).trans haδ'
      set m : ℝ := a * ((r - s * (s / r)) / r ^ 2) with hm
      have hmδ : |m| ≤ δ / r := by
        have h1 : 0 ≤ r - s * (s / r) := by
          have h2 : s ^ 2 ≤ r ^ 2 := by
            rw [← sq_abs s]
            exact pow_le_pow_left₀ (abs_nonneg _) hsr 2
          have e : s * (s / r) = s ^ 2 / r := by ring
          rw [e, sub_nonneg, div_le_iff₀ hr0]
          nlinarith
        have h3 : r - s * (s / r) ≤ r := by
          have e : s * (s / r) = s ^ 2 / r := by ring
          have := div_nonneg (sq_nonneg s) hr0.le
          linarith
        rw [hm, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (div_nonneg h1 (sq_nonneg _))]
        have h4 : (r - s * (s / r)) / r ^ 2 ≤ 1 / r := by
          rw [div_le_div_iff₀ (pow_pos hr0 2) hr0]
          nlinarith [mul_le_mul_of_nonneg_right h3 hr0.le]
        have h5 := mul_le_mul haδ' h4 (div_nonneg h1 (sq_nonneg _)) hδ0.le
        rwa [mul_one_div] at h5
      have hexp : B (w + p • basis d 1) (w + p • basis d 1) =
          B w w + p * B w (basis d 1) + p * B (basis d 1) w
            + p * p * B (basis d 1) (basis d 1) := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul]
        ring
      have hK : 0 ≤ 16 * CB * ρ := by positivity
      have hsmall : ∀ t z : ℝ, |t| ≤ δ → |z| ≤ 16 * CB * ρ → -(δ * (16 * CB * ρ)) ≤ t * z := by
        intro t z ht hz
        have h1 : |t * z| ≤ δ * (16 * CB * ρ) := by
          rw [abs_mul]
          exact mul_le_mul ht hz (abs_nonneg _) hδ0.le
        exact neg_le_of_abs_le h1
      have hunit : ∀ z z' : Rd d, ‖z‖ = 1 → ‖z'‖ = 1 → |B z z'| ≤ 16 * CB * ρ := by
        intro z z' hz hz'
        have := hBb z z'
        rwa [hz, hz', mul_one, mul_one] at this
      have h1 := hsmall p _ hpδ (hunit w (basis d 1) hw he2)
      have h2 := hsmall p _ hpδ (hunit (basis d 1) w he2 hw)
      have h3 : -(δ * (16 * CB * ρ)) ≤ p * p * B (basis d 1) (basis d 1) := by
        have h4 : |p * p| ≤ δ := by
          rw [abs_mul]
          have h5 : |p| * |p| ≤ δ * 1 :=
            mul_le_mul hpδ (hpδ.trans (hδ320.trans (by norm_num))) (abs_nonneg _) hδ0.le
          rwa [mul_one] at h5
        exact hsmall _ _ h4 (hunit _ _ he2 he2)
      have h6 : -(δ * (16 * CB * ρ)) ≤ fderiv ℝ φ y (m • basis d 1) := by
        have h7 : |fderiv ℝ φ y (m • basis d 1)| ≤
            16 * CB * r ^ ((1 / 8 : ℝ) - 1) * (δ / r) := by
          have h8 := (fderiv ℝ φ y).le_opNorm (m • basis d 1)
          rw [norm_smul, he2, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h8
          exact h8.trans (mul_le_mul hD1 hmδ (abs_nonneg _) (by positivity))
        have e : 16 * CB * r ^ ((1 / 8 : ℝ) - 1) * (δ / r) = δ * (16 * CB * ρ) := by
          have e1 : r ^ ((1 / 8 : ℝ) - 1) = ρ * r := by
            rw [hρ, ← Real.rpow_add_one hr0.ne']
            norm_num
          rw [e1]
          field_simp
        rw [e] at h7
        exact neg_le_of_abs_le h7
      rw [hexp]
      have e9 : δ * (16 * CB * ρ) = 16 * (δ * CB) * ρ := by ring
      rw [e9] at h1 h2 h3 h6
      linarith
    have htr := (hpar δ L hLd).1 y u v huv
    have htr' : (1 / 128 : ℝ) * radius L y ^ ((1 / 8 : ℝ) - 2) ≤ D2 φ y u u + D2 φ y v v := by
      rw [hφdef]
      exact htr
    have hyr : (1 / 4 : ℝ) * ρ ≤ radius L y ^ ((1 / 8 : ℝ) - 2) := by
      have h1 : (2 * r) ^ ((1 / 8 : ℝ) - 2) ≤ radius L y ^ ((1 / 8 : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (radius_pos hL1 y) (hrY x).2 (by norm_num)
      have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) - 2) := by
        have h3 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) - 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        have h4 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_two]
          norm_num
        linarith
      rw [Real.mul_rpow (by norm_num) hr0.le] at h1
      exact (mul_le_mul_of_nonneg_right h2 hρ0).trans h1
    have h1 := hone u huv.1
    have h2 := hone v huv.2.1
    have h3 := mul_le_mul_of_nonneg_right hδCB hρ0
    have h4 := mul_le_mul_of_nonneg_right (min_le_left (1 / 1024 : ℝ) (δ / 256)) hρ0
    rw [← hc] at h4
    linarith
  · -- the gradient away from the axis
    set r : ℝ := radius L x with hr
    have hr0 : 0 < r := radius_pos hL1 x
    set y : Rd d := shiftMap L a x with hy
    change δ / 4 * r ≤ ‖perp y‖ at hx
    set e : Rd d := perp y with hedef
    have he0 : 0 < ‖e‖ := lt_of_lt_of_le (by positivity) hx
    set p : ℝ := inner ℝ x e / r with hp
    set q : ℝ := inner ℝ x (basis d 1) / r with hq
    have hxr : ‖x‖ ≤ r := weight_norm_le_radius L x
    have hpe : |p| ≤ ‖e‖ := by
      rw [hp, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
      refine (abs_real_inner_le_norm x e).trans ?_
      rw [mul_comm ‖e‖]
      exact mul_le_mul_of_nonneg_right hxr (norm_nonneg _)
    have hq1 : |q| ≤ 1 := by
      rw [hq, abs_div, abs_of_pos hr0, div_le_one hr0]
      refine (abs_real_inner_le_norm x _).trans ?_
      rwa [he2, mul_one]
    have haq : |a * q| ≤ 1 / 320 := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 hq1).trans (haδ'.trans hδ320)
    have hden : 1 / 2 ≤ 1 + a * q := by
      have := neg_le_of_abs_le haq
      linarith
    have hden0 : (1 : ℝ) + a * q ≠ 0 := by positivity
    set lam : ℝ := a * p / (1 + a * q) with hlam
    set w : Rd d := e - lam • basis d 1 with hw
    have hlame : |lam| ≤ ‖e‖ := by
      rw [hlam, abs_div, abs_of_pos (show (0 : ℝ) < 1 + a * q by linarith),
        div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg ha0]
      have h1 : a * |p| ≤ 1 / 320 * ‖e‖ :=
        mul_le_mul (haδ'.trans hδ320) hpe (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hden (norm_nonneg e)
      nlinarith [norm_nonneg e]
    have hwn : ‖w‖ ≤ 2 * ‖e‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he2, mul_one, Real.norm_eq_abs]
      linarith
    have hDY : fderiv ℝ (shiftMap L a) x w = e := by
      rw [fderiv_shiftMap hL1, ← hr]
      have h1 : inner ℝ x w / r = p - lam * q := by
        rw [hw, inner_sub_right, real_inner_smul_right, hp, hq]
        ring
      have h2 : a * (p - lam * q) = lam := by
        rw [hlam]
        field_simp
        ring
      rw [h1, h2, hw, sub_add_cancel]
    have hchain : fderiv ℝ (fun z => φ (shiftMap L a z)) x w = fderiv ℝ φ y e := by
      have h1 : fderiv ℝ (φ ∘ shiftMap L a) x =
          (fderiv ℝ φ (shiftMap L a x)).comp (fderiv ℝ (shiftMap L a) x) :=
        fderiv_comp x ((hφ.differentiable (by simp)) _) ((hYcd.differentiable (by simp)) _)
      have h2 : (fun z => φ (shiftMap L a z)) = φ ∘ shiftMap L a := rfl
      rw [h2, h1, ContinuousLinearMap.comp_apply, hDY]
    have htr := (hpar δ L hLd).2.2 y
    have htr' : (1 / 8 : ℝ) * radius L y ^ ((1 / 8 : ℝ) - 2) * ‖e‖ ^ 2 ≤ fderiv ℝ φ y e := by
      rw [hφdef]
      exact htr
    set ry : ℝ := radius L y ^ ((1 / 8 : ℝ) - 2) with hry
    have hry0 : 0 ≤ ry := Real.rpow_nonneg (radius_nonneg' L y) _
    set ρ : ℝ := r ^ ((1 / 8 : ℝ) - 2) with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
    have hyr : (1 / 4 : ℝ) * ρ ≤ ry := by
      have h1 : (2 * r) ^ ((1 / 8 : ℝ) - 2) ≤ ry :=
        Real.rpow_le_rpow_of_nonpos (radius_pos hL1 y) (hrY x).2 (by norm_num)
      have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) - 2) := by
        have h3 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) - 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        have h4 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_two]
          norm_num
        linarith
      rw [Real.mul_rpow (by norm_num) hr0.le] at h1
      exact (mul_le_mul_of_nonneg_right h2 hρ0).trans h1
    have hop := (fderiv ℝ (fun z => φ (shiftMap L a z)) x).le_opNorm w
    rw [hchain, Real.norm_eq_abs] at hop
    have h1 : (1 / 8 : ℝ) * ry * ‖e‖ ^ 2 ≤
        ‖fderiv ℝ (fun z => φ (shiftMap L a z)) x‖ * (2 * ‖e‖) :=
      htr'.trans ((le_abs_self _).trans (hop.trans (mul_le_mul_of_nonneg_left hwn (norm_nonneg _))))
    have h2 : (1 / 16 : ℝ) * ry * ‖e‖ ≤ ‖fderiv ℝ (fun z => φ (shiftMap L a z)) x‖ := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * ‖e‖ by positivity)
      have e1 : (1 / 16 : ℝ) * ry * ‖e‖ * (2 * ‖e‖) = (1 / 8) * ry * ‖e‖ ^ 2 := by ring
      rw [e1]
      exact h1
    have h3 : (1 / 16 : ℝ) * (1 / 4 * ρ) * (δ / 4 * r) ≤ (1 / 16) * ry * ‖e‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hyr (by norm_num)) hx (by positivity)
        (mul_nonneg (by norm_num) hry0)
    have e2 : r ^ ((1 / 8 : ℝ) - 1) = ρ * r := by
      rw [hρ, ← Real.rpow_add_one hr0.ne']
      norm_num
    have h4 : c * r ^ ((1 / 8 : ℝ) - 1) ≤ δ / 256 * (ρ * r) := by
      rw [e2]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hρ0 hr0.le)
    have e3 : (1 / 16 : ℝ) * (1 / 4 * ρ) * (δ / 4 * r) = δ / 256 * (ρ * r) := by ring
    linarith
  · -- the shifted weight which attains the maximum
    have hr0 : 0 < radius L x := radius_pos hL1 x
    have hstrict : ∀ x y : Rd d, (inner ℝ (basis d 0) x : ℝ) = inner ℝ (basis d 0) y →
        ‖perp x‖ < ‖perp y‖ → φ x < φ y := by
      rw [hφdef]
      exact (hpar δ L hLd).2.1
    have hY0 : shifted P L 0 x = x := by simp [shifted]
    have hY1 : shifted P L 1 x = x + (δ * radius L x) • basis d 1 := by simp [shifted, hP]
    have h01 := inner_basis_zero_one (d := d) hd
    have hi1 : (inner ℝ (basis d 0) (x + (δ * radius L x) • basis d 1) : ℝ) =
        inner ℝ (basis d 0) x := by
      rw [inner_add_right, real_inner_smul_right, h01, mul_zero, add_zero]
    have hp1 : perp (x + (δ * radius L x) • basis d 1) =
        perp x + (δ * radius L x) • basis d 1 := by
      unfold perp
      rw [hi1]
      abel
    have hsn : ‖(δ * radius L x) • basis d 1‖ = δ * radius L x := by
      rw [norm_smul, he2, mul_one, Real.norm_of_nonneg (mul_nonneg hδ0.le hr0.le)]
    have hPhi : φ (shifted P L i x) = Phi P L x := hx
    have hle : ∀ k : ℕ, k < 2 → φ (shifted P L k x) ≤ φ (shifted P L i x) := by
      intro k hk
      rw [hPhi]
      unfold Phi
      rw [hφdef]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ hk) with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    change δ / 2 * radius L x ≤ ‖perp (shifted P L i x)‖
    by_contra hcon
    rw [not_le] at hcon
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ hi) with h0 | h1
    · subst h0
      rw [hY0] at hcon
      have h2 := hle 1 (by norm_num)
      rw [hY0, hY1] at h2
      refine absurd h2 (not_le.2 (hstrict x _ hi1.symm ?_))
      have h3 := norm_sub_norm_le ((δ * radius L x) • basis d 1) (-perp x)
      rw [norm_neg, sub_neg_eq_add, add_comm, hsn] at h3
      rw [hp1]
      linarith
    · subst h1
      rw [hY1, hp1] at hcon
      have h2 := hle 0 (by norm_num)
      rw [hY0, hY1] at h2
      refine absurd h2 (not_le.2 (hstrict _ x hi1 ?_))
      have h3 := norm_sub_norm_le ((δ * radius L x) • basis d 1) (-perp x)
      rw [norm_neg, sub_neg_eq_add, add_comm, hsn] at h3
      rw [hp1]
      linarith

end RigidityAllD

#print axioms RigidityAllD.pShifted_of
