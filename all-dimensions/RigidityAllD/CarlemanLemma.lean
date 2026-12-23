/-
The Carleman lemma in the continuum: conjugate by `exp (τψ)`, integrate the square of the sum of
the symmetric and skew parts, and absorb the errors for large `τ`.
-/
import RigidityAllD.PIntegrated
import RigidityAllD.PQBounds

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ} {U : Set (Rd d)} {x : Rd d} {w ψ : Rd d → ℝ} {m M τ : ℝ}

/-- `exp (τψ) Δw = (S + A) (exp (τψ) w)` on `U`. -/
theorem conj_laplacian (hU : IsOpen U) (hψ : ContDiffOn ℝ 2 ψ U) (hw : ContDiff ℝ 2 w)
    (hx : x ∈ U) :
    Real.exp (τ * ψ x) * Δ w x =
      opS τ ψ (fun y => Real.exp (τ * ψ y) * w y) x
        + opA τ ψ (fun y => Real.exp (τ * ψ y) * w y) x := by
  set E : Rd d → ℝ := fun y => Real.exp (τ * ψ y) with hE
  have hEc : ContDiffOn ℝ 2 E U := (contDiffOn_const.mul hψ).exp
  have hwU : ContDiffOn ℝ 2 w U := hw.contDiffOn
  have dψ : ∀ y ∈ U, DifferentiableAt ℝ ψ y := fun y hy =>
    differentiableAt_of_contDiffOn hU hy hψ two_ne_zero
  have dw : ∀ y, DifferentiableAt ℝ w y := fun y => hw.differentiable two_ne_zero y
  have dE : ∀ y ∈ U, DifferentiableAt ℝ E y := fun y hy =>
    differentiableAt_of_contDiffOn hU hy hEc two_ne_zero
  have dp : ∀ i, DifferentiableAt ℝ (pd i ψ) x := fun i =>
    differentiableAt_of_contDiffOn hU hx
      (contDiffOn_pd (m := 1) hU i hψ (by norm_num)) one_ne_zero
  have dv : ∀ i, DifferentiableAt ℝ (pd i w) x := fun i =>
    differentiableAt_of_contDiffOn hU hx
      (contDiffOn_pd (m := 1) hU i hwU (by norm_num)) one_ne_zero
  have pE : ∀ i, ∀ y ∈ U, pd i E y = τ * pd i ψ y * E y := by
    intro i y hy
    have h : HasFDerivAt E (Real.exp (τ * ψ y) • τ • fderiv ℝ ψ y) y :=
      ((dψ y hy).hasFDerivAt.const_mul τ).exp
    unfold pd
    rw [h.fderiv]
    simp only [smul_apply, smul_eq_mul, hE]
    ring
  have pg : ∀ i, ∀ y ∈ U, pd i (fun z => E z * w z) y =
      E y * (τ * pd i ψ y * w y + pd i w y) := by
    intro i y hy
    rw [pd_mul i (dE y hy) (dw y), pE i y hy]
    ring
  have ppg : ∀ i, pd i (pd i fun z => E z * w z) x =
      E x * (τ ^ 2 * pd i ψ x ^ 2 * w x + 2 * τ * pd i ψ x * pd i w x
        + τ * pd i (pd i ψ) x * w x + pd i (pd i w) x) := by
    intro i
    have a1 : DifferentiableAt ℝ (fun z => τ * pd i ψ z) x := (dp i).const_mul τ
    have a2 : DifferentiableAt ℝ (fun z => τ * pd i ψ z * w z) x := a1.mul (dw x)
    have a3 : DifferentiableAt ℝ (fun z => τ * pd i ψ z * w z + pd i w z) x := a2.add (dv i)
    have c1 : pd i (fun z => τ * pd i ψ z) x = τ * pd i (pd i ψ) x := by
      rw [pd_mul i (differentiableAt_const _) (dp i), pd_const]
      ring
    rw [pd_congr i (eventually_of_mem (hU.mem_nhds hx) (pg i)), pd_mul i (dE x hx) a3,
      pd_add i a2 (dv i), pd_mul i a1 (dw x), c1, pE i x hx]
    ring
  have hg : ContDiffOn ℝ 2 (fun z => E z * w z) U := hEc.mul hwU
  have key : ∀ i, pd i (pd i fun z => E z * w z) x
      = E x * pd i (pd i w) x
        + (τ ^ 2 * (E x * w x) * pd i ψ x ^ 2
        + (2 * τ * E x * (pd i ψ x * pd i w x) + τ * (E x * w x) * pd i (pd i ψ) x)) := by
    intro i
    rw [ppg]
    ring
  have key2 : ∀ i, pd i ψ x * pd i (fun z => E z * w z) x
      = τ * (E x * w x) * pd i ψ x ^ 2 + E x * (pd i ψ x * pd i w x) := by
    intro i
    rw [pg i x hx]
    ring
  change E x * Δ w x = opS τ ψ (fun z => E z * w z) x + opA τ ψ (fun z => E z * w z) x
  rw [opS, opA, laplacian_eq_sum_pd hU hx hg, laplacian_eq_sum_pd hU hx hψ,
    laplacian_eq_sum_pd hU hx hwU, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_congr rfl fun i _ => key2 i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The absorption, between the values at one point: `S`, `A` the two parts, `z = |∇ψ|`,
`zg = ∇ψ·∇g`, `L = Δψ`, `LL = Δ²ψ`, `BGG = D²ψ(∇g,∇g)`, `G2 = |∇g|²`, `D` the divergence. -/
private theorem absorb {τ m K Cq P Q S A z zg L LL BGG q Δq g Δg G2 main D : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hCq : 0 < Cq) (hQ : 0 ≤ Q) (hτ1 : 1 ≤ τ)
    (hτ2 : 2 * K ≤ τ * m ^ 2)
    (hτ3 : 8 * Cq ^ 2 + (2 * K * P ^ 2 / m ^ 2 + 2 * Cq + Q) ≤ τ * (2 * m ^ 3))
    (hlin : -K * (z⁻¹ * zg) ^ 2 ≤ BGG + q * G2)
    (hA : A = -2 * τ * zg - τ * L * g) (hS : S = Δg + τ ^ 2 * z ^ 2 * g)
    (hmain : main = 4 * τ * BGG + 4 * τ ^ 3 * ((q + m) * z ^ 2) * g ^ 2 - τ * LL * g ^ 2)
    (hdiv : q * G2 + q * g * Δg - 1 / 2 * Δq * g ^ 2 = D)
    (hL : |L| ≤ P) (hLL : |LL| ≤ Q) (hq : |q| ≤ Cq) (hqΔ : |Δq| ≤ Cq) (hz : m ≤ z) :
    2 * m ^ 3 * τ ^ 3 * g ^ 2 ≤ S ^ 2 + A ^ 2 + main + 4 * τ * D := by
  set E : ℝ := 2 * K * P ^ 2 / m ^ 2 + 2 * Cq + Q with hE
  have hτ0 : 0 < τ := by linarith
  have hE0 : 0 ≤ E := by positivity
  have b1 : -(4 * τ * K * (z⁻¹ * zg) ^ 2) ≤ 4 * τ * (BGG + q * G2) := by
    have := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 4 * τ)
    linarith
  have b2 : 4 * τ * K * (z⁻¹ * zg) ^ 2 ≤
      2 * K / (τ * m ^ 2) * A ^ 2 + 2 * τ * K * P ^ 2 / m ^ 2 * g ^ 2 := by
    have h1 : 4 * τ ^ 2 * zg ^ 2 ≤ 2 * A ^ 2 + 2 * τ ^ 2 * (P ^ 2 * g ^ 2) := by
      have e : 2 * τ * zg = -(A + τ * L * g) := by rw [hA]; ring
      have h3 : L ^ 2 ≤ P ^ 2 := sq_le_sq' (abs_le.1 hL).1 (abs_le.1 hL).2
      have h5 : τ ^ 2 * (L ^ 2 * g ^ 2) ≤ τ ^ 2 * (P ^ 2 * g ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
          (sq_nonneg _)
      have h6 : 4 * τ ^ 2 * zg ^ 2 = (A + τ * L * g) ^ 2 := by
        rw [show 4 * τ ^ 2 * zg ^ 2 = (2 * τ * zg) ^ 2 by ring, e, neg_sq]
      nlinarith [sq_nonneg (A - τ * L * g)]
    have h7 : (z⁻¹ * zg) ^ 2 ≤ zg ^ 2 / m ^ 2 := by
      rw [mul_pow, inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm 2)
        (pow_le_pow_left₀ hm.le hz 2)
    refine (mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 4 * τ * K)).trans ?_
    have h8 : 4 * τ * K * (zg ^ 2 / m ^ 2) = K / (τ * m ^ 2) * (4 * τ ^ 2 * zg ^ 2) := by
      field_simp
    have h9 : 2 * K / (τ * m ^ 2) * A ^ 2 + 2 * τ * K * P ^ 2 / m ^ 2 * g ^ 2
        = K / (τ * m ^ 2) * (2 * A ^ 2 + 2 * τ ^ 2 * (P ^ 2 * g ^ 2)) := by
      field_simp
    rw [h8, h9]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have b3 : -(1 / 2 * S ^ 2) - 8 * τ ^ 2 * Cq ^ 2 * g ^ 2 ≤ 4 * τ * (q * g * S) := by
    have h1 : q ^ 2 ≤ Cq ^ 2 := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
    have h3 : 8 * τ ^ 2 * (q ^ 2 * g ^ 2) ≤ 8 * τ ^ 2 * (Cq ^ 2 * g ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
        (by positivity)
    nlinarith [sq_nonneg (S + 4 * τ * q * g)]
  have b4 : -(2 * τ * Cq * g ^ 2) ≤ -(2 * τ * Δq * g ^ 2) := by
    have : Δq * (2 * τ * g ^ 2) ≤ Cq * (2 * τ * g ^ 2) :=
      mul_le_mul_of_nonneg_right (abs_le.1 hqΔ).2 (by positivity)
    linarith
  have b5 : -(τ * Q * g ^ 2) ≤ -(τ * LL * g ^ 2) := by
    have : LL * (τ * g ^ 2) ≤ Q * (τ * g ^ 2) :=
      mul_le_mul_of_nonneg_right (abs_le.1 hLL).2 (by positivity)
    linarith
  have b6 : 4 * τ ^ 3 * m ^ 3 * g ^ 2 ≤ 4 * τ ^ 3 * m * z ^ 2 * g ^ 2 := by
    have h1 : m ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hm.le hz 2
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * τ ^ 3 * m * g ^ 2)
    linarith
  have b7 : 2 * K / (τ * m ^ 2) * A ^ 2 ≤ A ^ 2 := by
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [div_le_one (by positivity)]
    exact hτ2
  have b8 : 2 * m ^ 3 * τ ^ 3 * g ^ 2 ≤
      (4 * τ ^ 3 * m ^ 3 - 8 * τ ^ 2 * Cq ^ 2 - τ * E) * g ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : τ * E ≤ τ ^ 2 * E :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hτ1 two_ne_zero) hE0
    have h3 := mul_le_mul_of_nonneg_left hτ3 (sq_nonneg τ)
    linarith
  have eE : τ * E * g ^ 2 = 2 * τ * K * P ^ 2 / m ^ 2 * g ^ 2
      + 2 * τ * Cq * g ^ 2 + τ * Q * g ^ 2 := by
    rw [hE]
    ring
  have total : main + 4 * τ * D =
      4 * τ * (BGG + q * G2) + 4 * τ ^ 3 * m * z ^ 2 * g ^ 2
        + 4 * τ * (q * g * S) - 2 * τ * Δq * g ^ 2 - τ * LL * g ^ 2 := by
    rw [hmain, ← hdiv, hS]
    ring
  have hS2 := sq_nonneg S
  linarith

theorem abs_laplacian_le (hU : IsOpen U) (hx : x ∈ U) (hψ : ContDiffOn ℝ 4 ψ U)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) :
    |Δ ψ x| ≤ d * M := by
  have h2 : ContDiffOn ℝ 2 ψ U := hψ.of_le (by norm_num)
  rw [laplacian_eq_sum_pd hU hx h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => M) fun i _ => ?_).trans (by simp)
  exact (abs_pd_pd_le hU hx h2 i i le_rfl).trans (hb 2 (by norm_num) (by norm_num))

theorem abs_laplacian_laplacian_le (hU : IsOpen U) (hx : x ∈ U) (hψ : ContDiffOn ℝ 4 ψ U)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) :
    |Δ (Δ ψ) x| ≤ d * (d * M) := by
  have h2 : ContDiffOn ℝ 2 ψ U := hψ.of_le (by norm_num)
  have hLψ : ContDiffOn ℝ 2 (Δ ψ) U := contDiffOn_laplacian hU hψ
  rw [laplacian_eq_sum_pd hU hx hLψ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (d : ℝ) * M) fun k _ => ?_).trans (by simp)
  have dj : ∀ j, ∀ z ∈ U, DifferentiableAt ℝ (pd j (pd j ψ)) z := fun j z hz =>
    differentiableAt_of_contDiffOn hU hz (contDiffOn_pd (m := 1) hU j
      (contDiffOn_pd (m := 2) hU j hψ (by norm_num)) (by norm_num)) one_ne_zero
  have dkj : ∀ j, DifferentiableAt ℝ (pd k (pd j (pd j ψ))) x := fun j =>
    differentiableAt_of_contDiffOn hU hx (contDiffOn_pd (m := 1) hU k
      (contDiffOn_pd (m := 2) hU j
        (contDiffOn_pd (m := 3) hU j hψ (by norm_num)) (by norm_num)) (by norm_num))
      one_ne_zero
  have e1 : ∀ z ∈ U, pd k (Δ ψ) z = ∑ j, pd k (pd j (pd j ψ)) z := by
    intro z hz
    have hev : Δ ψ =ᶠ[𝓝 z] fun v => ∑ j, pd j (pd j ψ) v :=
      eventually_of_mem (hU.mem_nhds hz) fun v hv => laplacian_eq_sum_pd hU hv h2
    rw [pd_congr k hev, pd_sum k fun j => dj j z hz]
  have e2 : pd k (pd k (Δ ψ)) x = ∑ j, pd k (pd k (pd j (pd j ψ))) x := by
    rw [pd_congr k (eventually_of_mem (hU.mem_nhds hx) e1), pd_sum k dkj]
  rw [e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => M) fun j _ => ?_).trans (by simp)
  exact (abs_pd_pd_pd_pd_le hU hx hψ k k j j).trans (hb 4 (by norm_num) le_rfl)

/-- The divergence field of the added and subtracted term. -/
def flux2 (q g : Rd d → ℝ) (i : Fin d) (y : Rd d) : ℝ :=
  q y * g y * pd i g y - 1 / 2 * g y ^ 2 * pd i q y

/-- The lower bound at a point of `U`. -/
theorem carleman_pointwise (hLin : PLinAlg) (hI2 : PIdentity2) {g : Rd d → ℝ} {y : Rd d}
    {Cq : ℝ} (hU : IsOpen U) (hy : y ∈ U) (hψ : CarlemanWeight U ψ m M) (hm : 0 < m)
    (hM : 0 < M) (hCq : 0 < Cq) (hg : ContDiffOn ℝ 2 g U)
    (hqc : ContDiffOn ℝ 2 (qfun m ψ) U) (hqa : |qfun m ψ y| ≤ Cq)
    (hqΔ : |Δ (qfun m ψ) y| ≤ Cq) (hτ1 : 1 ≤ τ)
    (hτ2 : 2 * (2 * M + m + M ^ 2 / m) ≤ τ * m ^ 2)
    (hτ3 : 8 * Cq ^ 2 + (2 * (2 * M + m + M ^ 2 / m) * (d * M) ^ 2 / m ^ 2 + 2 * Cq
      + d * (d * M)) ≤ τ * (2 * m ^ 3)) :
    2 * m ^ 3 * τ ^ 3 * g y ^ 2 ≤
      opS τ ψ g y ^ 2 + opA τ ψ g y ^ 2 + mainTerm τ ψ g y
        + 4 * τ * ∑ i, pd i (flux2 (qfun m ψ) g i) y := by
  have h4 := hψ.smooth
  have h2 : ContDiffOn ℝ 2 ψ U := h4.of_le (by norm_num)
  have hK0 : 0 < 2 * M + m + M ^ 2 / m := by
    have : 0 ≤ M ^ 2 / m := div_nonneg (sq_nonneg M) hm.le
    linarith
  obtain ⟨G, hG⟩ : ∃ G : Rd d, G = gradient g y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Rd d, Z = gradient ψ y := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Rd d →L[ℝ] Rd d →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ ψ) y :=
    ⟨_, rfl⟩
  have hZm : m ≤ ‖Z‖ := by rw [hZ, norm_gradient]; exact hψ.grad y hy
  have hZ0 : 0 < ‖Z‖ := hm.trans_le hZm
  obtain ⟨ν, hν⟩ : ∃ ν : Rd d, ν = ‖Z‖⁻¹ • Z := ⟨_, rfl⟩
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hZ0.ne']
  have hBsym : ∀ u v, B u v = B v u := fun u v => by
    rw [hBdef]
    exact ((h2.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp)).eq u v
  have hBM : ‖B‖ ≤ M := by
    have h1 : ‖fderiv ℝ (fderiv ℝ ψ) y‖ = ‖iteratedFDeriv ℝ 2 ψ y‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ ψ)) (x := y),
        norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    rw [hBdef, h1]
    exact hψ.bound y hy 2 (by norm_num) (by norm_num)
  have hconv : ∀ ξ, OrthoPair ν ξ → 2 * m ≤ B ν ν + B ξ ξ := by
    intro ξ hξ
    have h := hψ.convex y hy ν ξ hξ
    rwa [D2_eq, D2_eq, ← hBdef] at h
  have hlin := hLin d B ν m M hBsym hν1 hm hBM hconv G
  have hBνν : B ν ν = B Z Z / ‖Z‖ ^ 2 := by
    rw [hν]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  have hqy : qfun m ψ y = B ν ν - m := by
    rw [hBνν, qfun, D2_eq, ← hZ, ← hBdef]
  have eG : ‖G‖ ^ 2 = ∑ i, pd i g y ^ 2 := by
    rw [hG, norm_gradient_sq]
    simp only [sq]
  have eZ : ‖Z‖ ^ 2 = ∑ i, pd i ψ y ^ 2 := by
    rw [hZ, norm_gradient_sq]
    simp only [sq]
  have eHG : B G G = ∑ i, ∑ j, pd i (pd j ψ) y * pd i g y * pd j g y := by
    rw [bilin_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hBdef, ← pd_pd_eq hU hy h2, hG, gradient_apply, gradient_apply]
  have eHZ : B Z Z = ∑ i, ∑ j, pd i (pd j ψ) y * pd i ψ y * pd j ψ y := by
    rw [bilin_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hBdef, ← pd_pd_eq hU hy h2, hZ, gradient_apply, gradient_apply]
  have eHZ' : B Z Z = (qfun m ψ y + m) * ‖Z‖ ^ 2 := by
    rw [hqy, sub_add_cancel, hBνν, div_mul_cancel₀ _ (pow_ne_zero 2 hZ0.ne')]
  have eνG : (inner ℝ ν G : ℝ) = ‖Z‖⁻¹ * ∑ i, pd i ψ y * pd i g y := by
    rw [hν, real_inner_smul_left, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZ, hG, gradient_apply, gradient_apply]
    simp [mul_comm]
  have hmain : mainTerm τ ψ g y =
      4 * τ * B G G + 4 * τ ^ 3 * ((qfun m ψ y + m) * ‖Z‖ ^ 2) * g y ^ 2
        - τ * Δ (Δ ψ) y * g y ^ 2 := by
    rw [← eHZ', eHG, eHZ, mainTerm]
  have hdiv : qfun m ψ y * ‖G‖ ^ 2 + qfun m ψ y * g y * Δ g y
      - 1 / 2 * Δ (qfun m ψ) y * g y ^ 2 = ∑ i, pd i (flux2 (qfun m ψ) g i) y := by
    rw [eG]
    exact hI2 d U (qfun m ψ) g hU hqc hg y hy
  have hSy : opS τ ψ g y = Δ g y + τ ^ 2 * ‖Z‖ ^ 2 * g y := by rw [eZ, opS]
  have hAy : opA τ ψ g y = -2 * τ * (∑ i, pd i ψ y * pd i g y) - τ * Δ ψ y * g y := rfl
  have hlin' : -(2 * M + m + M ^ 2 / m) * (‖Z‖⁻¹ * ∑ i, pd i ψ y * pd i g y) ^ 2
      ≤ B G G + qfun m ψ y * ‖G‖ ^ 2 := by
    rw [← eνG, hqy]
    exact hlin
  have hdM : (0 : ℝ) ≤ d * (d * M) := mul_nonneg d.cast_nonneg (mul_nonneg d.cast_nonneg hM.le)
  exact absorb hm hK0 hCq hdM hτ1 hτ2 hτ3 hlin' hAy hSy hmain hdiv
    (abs_laplacian_le hU hy h4 (hψ.bound y hy))
    (abs_laplacian_laplacian_le hU hy h4 (hψ.bound y hy)) hqa hqΔ hZm

/-- Continuity of a function which is continuous on `U` and vanishes off `tsupport g`. -/
theorem continuous_of_zero_off {g G : Rd d → ℝ} (hU : IsOpen U) (hgs : tsupport g ⊆ U)
    (hG : ContinuousOn G U) (h0 : ∀ y ∉ tsupport g, G y = 0) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hG.continuousAt (hU.mem_nhds hy)
  · have : G =ᶠ[𝓝 y] fun _ => 0 := by
      have hy' : y ∉ tsupport g := fun h => hy (hgs h)
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy'] with z hz
      exact h0 z hz
    exact continuousAt_const.congr this.symm

/-- `g`, its partials and its Laplacian vanish off its support. -/
theorem zero_off_tsupport {g : Rd d → ℝ} (hg : ContDiff ℝ 2 g) {y : Rd d} (hy : y ∉ tsupport g) :
    g y = 0 ∧ (∀ i, pd i g y = 0) ∧ Δ g y = 0 := by
  have hg0 : g =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
  refine ⟨hg0.eq_of_nhds, fun i => (eventuallyEq_pd_zero i hg0).eq_of_nhds, ?_⟩
  rw [laplacian_eq_sum_pd isOpen_univ (Set.mem_univ y) hg.contDiffOn]
  exact Finset.sum_eq_zero fun i _ =>
    (eventuallyEq_pd_zero i (eventuallyEq_pd_zero i hg0)).eq_of_nhds

/-- The estimate for the conjugated function `g`. -/
theorem carleman_conjugated (hLin : PLinAlg) (hI2 : PIdentity2) (hInt : PIntegrated)
    {g : Rd d → ℝ} {Cq : ℝ} (hU : IsOpen U) (hψ : CarlemanWeight U ψ m M) (hm : 0 < m)
    (hM : 0 < M) (hCq : 0 < Cq) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ U) (hqc : ContDiffOn ℝ 2 (qfun m ψ) U)
    (hqb : ∀ x ∈ U, |qfun m ψ x| ≤ Cq ∧ |Δ (qfun m ψ) x| ≤ Cq) (hτ1 : 1 ≤ τ)
    (hτ2 : 2 * (2 * M + m + M ^ 2 / m) ≤ τ * m ^ 2)
    (hτ3 : 8 * Cq ^ 2 + (2 * (2 * M + m + M ^ 2 / m) * (d * M) ^ 2 / m ^ 2 + 2 * Cq
      + d * (d * M)) ≤ τ * (2 * m ^ 3)) :
    2 * m ^ 3 * τ ^ 3 * ∫ y, g y ^ 2 ≤ ∫ y, (opS τ ψ g y + opA τ ψ g y) ^ 2 := by
  have h4 := hψ.smooth
  have h2 : ContDiffOn ℝ 2 ψ U := h4.of_le (by norm_num)
  have hgU : ContDiffOn ℝ 2 g U := hg.contDiffOn
  have hzero : ∀ y ∉ tsupport g, g y = 0 ∧ (∀ i, pd i g y = 0) ∧ Δ g y = 0 := fun y hy =>
    zero_off_tsupport hg hy
  have hF0 : ∀ i, ∀ y ∉ tsupport g, flux2 (qfun m ψ) g i =ᶠ[𝓝 y] fun _ => 0 := by
    intro i y hy
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp [flux2, hz]
  have cF : ∀ i, ContDiff ℝ 1 (flux2 (qfun m ψ) g i) := by
    intro i
    refine contDiff_of_contDiffOn_of_eventuallyEq_zero hU hgs ?_ (hF0 i)
    have q1 : ContDiffOn ℝ 1 (qfun m ψ) U := hqc.of_le (by norm_num)
    have g1 : ContDiffOn ℝ 1 g U := hgU.of_le (by norm_num)
    exact ((q1.mul g1).mul (contDiffOn_pd hU i hgU (by norm_num))).sub
      ((contDiffOn_const.mul (g1.pow 2)).mul (contDiffOn_pd hU i hqc (by norm_num)))
  have sF : ∀ i, HasCompactSupport (flux2 (qfun m ψ) g i) := fun i =>
    HasCompactSupport.intro hgc fun y hy => (hF0 i y hy).eq_of_nhds
  have idF : ∀ i, Integrable (pd i (flux2 (qfun m ψ) g i)) := fun i =>
    (((cF i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((sF i).fderiv_apply ℝ _)
  have iD : Integrable (fun y => ∑ i, pd i (flux2 (qfun m ψ) g i) y) :=
    integrable_finsetSum _ fun i _ => idF i
  have hD : ∫ y, ∑ i, pd i (flux2 (qfun m ψ) g i) y = 0 := by
    rw [integral_finsetSum _ fun i _ => idF i]
    exact Finset.sum_eq_zero fun i _ => integral_pd_eq_zero i (cF i) (sF i)
  have cg : ContinuousOn g U := hg.continuous.continuousOn
  have cp : ∀ i, ContinuousOn (pd i ψ) U := fun i =>
    (contDiffOn_pd (m := 0) hU i h2 (by norm_num)).continuousOn
  have ca : ∀ i, ContinuousOn (pd i g) U := fun i =>
    (contDiffOn_pd (m := 0) hU i hgU (by norm_num)).continuousOn
  have cP : ∀ i j, ContinuousOn (pd i (pd j ψ)) U := fun i j =>
    (contDiffOn_pd (m := 0) hU i (contDiffOn_pd (m := 1) hU j h2 (by norm_num))
      (by norm_num)).continuousOn
  have hLψ : ContDiffOn ℝ 2 (Δ ψ) U := contDiffOn_laplacian hU h4
  have cL : ContinuousOn (Δ ψ) U := hLψ.continuousOn
  have cΔg : ContinuousOn (Δ g) U :=
    (continuousOn_finsetSum _ fun i _ => (contDiffOn_pd (m := 0) hU i
      (contDiffOn_pd (m := 1) hU i hgU (by norm_num)) (by norm_num)).continuousOn).congr
      fun y hy => laplacian_eq_sum_pd hU hy hgU
  have cΔL : ContinuousOn (Δ (Δ ψ)) U :=
    (continuousOn_finsetSum _ fun i _ => (contDiffOn_pd (m := 0) hU i
      (contDiffOn_pd (m := 1) hU i hLψ (by norm_num)) (by norm_num)).continuousOn).congr
      fun y hy => laplacian_eq_sum_pd hU hy hLψ
  have zS : ∀ y ∉ tsupport g, opS τ ψ g y = 0 := fun y hy => by
    obtain ⟨a1, -, a3⟩ := hzero y hy
    simp [opS, a1, a3]
  have zA : ∀ y ∉ tsupport g, opA τ ψ g y = 0 := fun y hy => by
    obtain ⟨a1, a2, -⟩ := hzero y hy
    simp [opA, a1, a2]
  have zM : ∀ y ∉ tsupport g, mainTerm τ ψ g y = 0 := fun y hy => by
    obtain ⟨a1, a2, -⟩ := hzero y hy
    simp [mainTerm, a1, a2]
  have cS : Continuous (opS τ ψ g) := by
    refine continuous_of_zero_off hU hgs ?_ zS
    unfold opS
    exact cΔg.add ((continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ => (cp i).pow 2)).mul cg)
  have cA : Continuous (opA τ ψ g) := by
    refine continuous_of_zero_off hU hgs ?_ zA
    unfold opA
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (cp i).mul (ca i))).sub
      ((continuousOn_const.mul cL).mul cg)
  have cM : Continuous (mainTerm τ ψ g) := by
    refine continuous_of_zero_off hU hgs ?_ zM
    unfold mainTerm
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ((continuousOn_const.mul cΔL).mul (cg.pow 2))
    · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ((cP i j).mul (ca i)).mul (ca j))
    · exact (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ((cP i j).mul (cp i)).mul (cp j))).mul (cg.pow 2)
  have iS : Integrable (fun y => opS τ ψ g y ^ 2) :=
    (cS.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun y hy => by simp [zS y hy])
  have iA : Integrable (fun y => opA τ ψ g y ^ 2) :=
    (cA.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun y hy => by simp [zA y hy])
  have iM : Integrable (mainTerm τ ψ g) :=
    cM.integrable_of_hasCompactSupport (HasCompactSupport.intro hgc zM)
  have ig : Integrable (fun y => g y ^ 2) :=
    (hg.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun y hy => by simp [(hzero y hy).1])
  have hpt : ∀ y, 2 * m ^ 3 * τ ^ 3 * g y ^ 2 ≤
      opS τ ψ g y ^ 2 + opA τ ψ g y ^ 2 + mainTerm τ ψ g y
        + 4 * τ * ∑ i, pd i (flux2 (qfun m ψ) g i) y := by
    intro y
    by_cases hy : y ∈ tsupport g
    · exact carleman_pointwise hLin hI2 hU (hgs hy) hψ hm hM hCq hgU hqc (hqb y (hgs hy)).1
        (hqb y (hgs hy)).2 hτ1 hτ2 hτ3
    · have hdiv : ∑ i, pd i (flux2 (qfun m ψ) g i) y = 0 :=
        Finset.sum_eq_zero fun i _ => (eventuallyEq_pd_zero i (hF0 i y hy)).eq_of_nhds
      rw [(hzero y hy).1, zS y hy, zA y hy, zM y hy, hdiv]
      simp
  have iSA : Integrable (fun y => opS τ ψ g y ^ 2 + opA τ ψ g y ^ 2) := iS.add iA
  have iSAM : Integrable
      (fun y => opS τ ψ g y ^ 2 + opA τ ψ g y ^ 2 + mainTerm τ ψ g y) := iSA.add iM
  have iD' : Integrable (fun y => 4 * τ * ∑ i, pd i (flux2 (qfun m ψ) g i) y) :=
    iD.const_mul (4 * τ)
  have h1 := integral_mono (ig.const_mul (2 * m ^ 3 * τ ^ 3)) (iSAM.add iD') hpt
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add iSAM iD', integral_add iSA iM, integral_add iS iA,
    integral_const_mul (4 * τ), hD, mul_zero, add_zero] at h1
  rwa [hInt d U ψ g τ hU h4 hg hgc hgs]

theorem carlemanLemma_of : PLinAlg → PQBounds → PIdentity2 → PIntegrated → CarlemanLemma := by
  intro hLin hQ hI2 hInt d m M hm hM
  obtain ⟨Cq, hCq, hq⟩ := hQ d m M hm hM
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * M + m + M ^ 2 / m := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * K * (d * M) ^ 2 / m ^ 2 + 2 * Cq + d * (d * M) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have : 0 ≤ M ^ 2 / m := div_nonneg (sq_nonneg M) hm.le
    linarith
  have hE0 : 0 ≤ E := by
    have hd : (0 : ℝ) ≤ d := d.cast_nonneg
    rw [hE]
    positivity
  have n1 : 0 ≤ 2 * K / m ^ 2 := by positivity
  have n2 : 0 ≤ (8 * Cq ^ 2 + E) / (2 * m ^ 3) := by positivity
  have n3 := Real.sqrt_nonneg (1 / (2 * m ^ 3))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 2 * K / m ^ 2 + (8 * Cq ^ 2 + E) / (2 * m ^ 3)
    + Real.sqrt (1 / (2 * m ^ 3)) := ⟨_, rfl⟩
  refine ⟨C, by linarith, fun U ψ hU hψ τ hτ w hw hwc hsupp => ?_⟩
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hτ2 : 2 * K ≤ τ * m ^ 2 := by
    have : 2 * K / m ^ 2 ≤ τ := by linarith
    exact (div_le_iff₀ (pow_pos hm 2)).1 this
  have hτ3 : 8 * Cq ^ 2 + E ≤ τ * (2 * m ^ 3) := by
    have : (8 * Cq ^ 2 + E) / (2 * m ^ 3) ≤ τ := by linarith
    exact (div_le_iff₀ (by positivity)).1 this
  have h2 : ContDiffOn ℝ 2 ψ U := hψ.smooth.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := contDiff_infty.1 hw 2
  obtain ⟨g, hgdef⟩ : ∃ g : Rd d → ℝ, g = fun y => Real.exp (τ * ψ y) * w y := ⟨_, rfl⟩
  have hw0 : ∀ y ∉ tsupport w, w =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.1 hy
  have hg0w : ∀ y ∉ tsupport w, g =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hw0 y hy] with z hz
    simp [hgdef, hz]
  have hg : ContDiff ℝ 2 g := by
    refine contDiff_of_contDiffOn_of_eventuallyEq_zero hU hsupp ?_ hg0w
    rw [hgdef]
    exact (contDiffOn_const.mul h2).exp.mul hw2.contDiffOn
  have htg : tsupport g ⊆ tsupport w := by
    rw [hgdef]
    exact closure_mono (Function.support_mul_subset_right _ _)
  have hgc : HasCompactSupport g := by
    rw [hgdef]
    exact HasCompactSupport.mul_left hwc
  have hgs : tsupport g ⊆ U := htg.trans hsupp
  obtain ⟨hqc, hqb⟩ := hq U ψ hU hψ
  have hineq : 2 * m ^ 3 * τ ^ 3 * ∫ y, g y ^ 2 ≤
      ∫ y, (opS τ ψ g y + opA τ ψ g y) ^ 2 := by
    rw [hE, hK] at hτ3
    rw [hK] at hτ2
    exact carleman_conjugated hLin hI2 hInt hU hψ hm hM hCq hg hgc hgs hqc hqb hτ1 hτ2 hτ3
  have hright : ∫ y, (Real.exp (τ * ψ y) * Δ w y) ^ 2 =
      ∫ y, (opS τ ψ g y + opA τ ψ g y) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · refine congrArg (· ^ 2) ?_
      rw [hgdef]
      exact conj_laplacian hU h2 hw2 hy
    · have hy' : y ∉ tsupport g := fun h => hy (hgs h)
      have hyw : y ∉ tsupport w := fun h => hy (hsupp h)
      obtain ⟨a1, a2, a3⟩ := zero_off_tsupport hg hy'
      have h1 : Δ w y = 0 := (zero_off_tsupport hw2 hyw).2.2
      simp [opS, opA, a1, a2, a3, h1]
  have hsq : ∫ y, (Real.exp (τ * ψ y) * w y) ^ 2 = ∫ y, g y ^ 2 := by rw [hgdef]
  rw [hsq, hright]
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y, g y ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ y, (opS τ ψ g y + opA τ ψ g y) ^ 2 := ⟨_, rfl⟩
  rw [← hI, ← hJ] at hineq ⊢
  have hpow : τ ^ (3 / 2 : ℝ) = Real.sqrt (τ ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast τ 3, ← Real.rpow_mul hτ0.le]
    norm_num
  have hle : τ ^ 3 * I ≤ 1 / (2 * m ^ 3) * J := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  rw [hpow, ← Real.sqrt_mul (by positivity)]
  refine (Real.sqrt_le_sqrt hle).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end RigidityAllD

#print axioms RigidityAllD.carlemanLemma_of
