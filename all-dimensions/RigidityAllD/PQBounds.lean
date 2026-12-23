/-
The function `q = H(ν,ν) - m` is of class `C²` with value and Laplacian bounded in terms of `d`,
`m`, `M`. In coordinates `q = N / D - m` with `D = |∇ψ|² ≥ m²`.
-/
import RigidityAllD.PIdentity1

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ} {U : Set (Rd d)} {x : Rd d} {f g ψ : Rd d → ℝ} {a b : ℝ}

/-! ## Derivatives of a partial derivative -/

theorem norm_iteratedFDeriv_pd_le (hU : IsOpen U) (hx : x ∈ U) {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f U) (i : Fin d) (k : ℕ) (h : (k : ℕ∞ω) + 1 ≤ n) :
    ‖iteratedFDeriv ℝ k (pd i f) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  have hc : ContDiffAt ℝ k (fderiv ℝ f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).of_le h).fderiv_right le_rfl
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
    have := φ.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    simpa using this
  have e : pd i f = ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)) ∘
      fderiv ℝ f := rfl
  rw [e, ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hc le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hL

theorem abs_pd_le (hU : IsOpen U) (hx : x ∈ U) {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (i : Fin d)
    (h : 1 ≤ n) : |pd i f x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  have := norm_iteratedFDeriv_pd_le hU hx hf i 0 (by simpa using h)
  simpa [norm_iteratedFDeriv_zero] using this

theorem abs_pd_pd_le (hU : IsOpen U) (hx : x ∈ U) {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U)
    (i j : Fin d) (h : 2 ≤ n) : |pd i (pd j f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : ContDiffOn ℝ 1 (pd j f) U :=
    contDiffOn_pd hU j (hf.of_le h) (by norm_num)
  refine (abs_pd_le hU hx h1 i le_rfl).trans ?_
  exact norm_iteratedFDeriv_pd_le hU hx hf j 1 (le_trans (by norm_num) h)

theorem abs_pd_pd_pd_le (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 4 f U)
    (i j k : Fin d) : |pd i (pd j (pd k f)) x| ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have h1 : ContDiffOn ℝ 3 (pd k f) U := contDiffOn_pd hU k hf (by norm_num)
  refine (abs_pd_pd_le hU hx h1 i j (by norm_num)).trans ?_
  exact norm_iteratedFDeriv_pd_le hU hx hf k 2 (by norm_num)

theorem abs_pd_pd_pd_pd_le (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 4 f U)
    (i j k l : Fin d) : |pd i (pd j (pd k (pd l f))) x| ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  have h1 : ContDiffOn ℝ 3 (pd l f) U := contDiffOn_pd hU l hf (by norm_num)
  refine (abs_pd_pd_pd_le' hU hx h1 i j k).trans ?_
  exact norm_iteratedFDeriv_pd_le hU hx hf l 3 (by norm_num)
where
  abs_pd_pd_pd_le' (hU : IsOpen U) (hx : x ∈ U) {g : Rd d → ℝ} (hg : ContDiffOn ℝ 3 g U)
      (i j k : Fin d) : |pd i (pd j (pd k g)) x| ≤ ‖iteratedFDeriv ℝ 3 g x‖ := by
    have h1 : ContDiffOn ℝ 2 (pd k g) U := contDiffOn_pd hU k hg (by norm_num)
    refine (abs_pd_pd_le hU hx h1 i j le_rfl).trans ?_
    exact norm_iteratedFDeriv_pd_le hU hx hg k 2 (by norm_num)

/-! ## Bounded second order jets -/

/-- `f` is `C²` on `U`, and `f`, its first and its pure second partials are at most `C` there. -/
def Jet2 (C : ℝ) (U : Set (Rd d)) (f : Rd d → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, |f x| ≤ C ∧ ∀ k, |pd k f x| ≤ C ∧ |pd k (pd k f) x| ≤ C

theorem Jet2.differentiableAt (hf : Jet2 a U f) (hU : IsOpen U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn hU hx hf.1 two_ne_zero

theorem Jet2.differentiableAt_pd (hf : Jet2 a U f) (hU : IsOpen U) (hx : x ∈ U) (k : Fin d) :
    DifferentiableAt ℝ (pd k f) x :=
  differentiableAt_of_contDiffOn hU hx (contDiffOn_pd (m := 1) hU k hf.1 (by norm_num))
    one_ne_zero

theorem pd_congr (k : Fin d) (h : f =ᶠ[𝓝 x] g) : pd k f x = pd k g x := by
  simp only [pd, h.fderiv_eq]

theorem Jet2.const (c : ℝ) : Jet2 |c| U (fun _ : Rd d => c) := by
  refine ⟨contDiffOn_const, fun x _ => ⟨le_rfl, fun k => ?_⟩⟩
  have h : pd k (fun _ : Rd d => c) = fun _ => 0 := funext fun y => pd_const k c
  rw [h, pd_const]
  simp

theorem Jet2.add (hU : IsOpen U) (hf : Jet2 a U f) (hg : Jet2 b U g) :
    Jet2 (a + b) U (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, fun x hx => ?_⟩
  obtain ⟨f0, f1⟩ := hf.2 x hx
  obtain ⟨g0, g1⟩ := hg.2 x hx
  refine ⟨(abs_add_le _ _).trans (add_le_add f0 g0), fun k => ?_⟩
  have first : ∀ y ∈ U, pd k (fun z => f z + g z) y = pd k f y + pd k g y := fun y hy =>
    pd_add k (hf.differentiableAt hU hy) (hg.differentiableAt hU hy)
  have second : pd k (pd k fun z => f z + g z) x = pd k (pd k f) x + pd k (pd k g) x := by
    rw [pd_congr k (eventually_of_mem (hU.mem_nhds hx) first),
      pd_add k (hf.differentiableAt_pd hU hx k) (hg.differentiableAt_pd hU hx k)]
  rw [first x hx, second]
  exact ⟨(abs_add_le _ _).trans (add_le_add (f1 k).1 (g1 k).1),
    (abs_add_le _ _).trans (add_le_add (f1 k).2 (g1 k).2)⟩

theorem Jet2.mul (hU : IsOpen U) (hf : Jet2 a U f) (hg : Jet2 b U g) :
    Jet2 (4 * a * b) U (fun y => f y * g y) := by
  refine ⟨hf.1.mul hg.1, fun x hx => ?_⟩
  obtain ⟨f0, f1⟩ := hf.2 x hx
  obtain ⟨g0, g1⟩ := hg.2 x hx
  have ha : 0 ≤ a := (abs_nonneg _).trans f0
  have hb : 0 ≤ b := (abs_nonneg _).trans g0
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have prod : ∀ u v : ℝ, |u| ≤ a → |v| ≤ b → |u * v| ≤ a * b := fun u v hu hv => by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ha
  refine ⟨(prod _ _ f0 g0).trans (by linarith), fun k => ?_⟩
  have first : ∀ y ∈ U, pd k (fun z => f z * g z) y = pd k f y * g y + f y * pd k g y :=
    fun y hy => pd_mul k (hf.differentiableAt hU hy) (hg.differentiableAt hU hy)
  have second : pd k (pd k fun z => f z * g z) x =
      (pd k (pd k f) x * g x + pd k f x * pd k g x)
        + (pd k f x * pd k g x + f x * pd k (pd k g) x) := by
    have df := hf.differentiableAt hU hx
    have dg := hg.differentiableAt hU hx
    have df' := hf.differentiableAt_pd hU hx k
    have dg' := hg.differentiableAt_pd hU hx k
    rw [pd_congr k (eventually_of_mem (hU.mem_nhds hx) first),
      pd_add (f := fun z => pd k f z * g z) (g := fun z => f z * pd k g z) k (df'.mul dg)
        (df.mul dg'), pd_mul k df' dg, pd_mul k df dg']
  rw [first x hx, second]
  constructor
  · refine (abs_add_le _ _).trans ?_
    linarith [prod _ _ (f1 k).1 g0, prod _ _ f0 (g1 k).1]
  · refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    linarith [prod _ _ (f1 k).2 g0, prod _ _ (f1 k).1 (g1 k).1, prod _ _ f0 (g1 k).2]

theorem Jet2.sum (hU : IsOpen U) {F : Fin d → Rd d → ℝ} (hF : ∀ j, Jet2 a U (F j)) :
    Jet2 (d * a) U (fun y => ∑ j, F j y) := by
  have key : ∀ s : Finset (Fin d), Jet2 (s.card * a) U (fun y => ∑ j ∈ s, F j y) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using Jet2.const (d := d) (U := U) 0
    | cons j s hj ih =>
      have h := Jet2.add hU (hF j) ih
      have e : ((Finset.cons j s hj).card : ℝ) * a = a + s.card * a := by
        rw [Finset.card_cons]
        push_cast
        ring
      rw [e]
      simpa only [Finset.sum_cons] using h
  simpa using key Finset.univ

theorem Jet2.inv (hU : IsOpen U) (hf : Jet2 a U f) {c : ℝ} (hc : 0 < c)
    (hcf : ∀ x ∈ U, c ≤ f x) :
    Jet2 (c⁻¹ + a * c⁻¹ ^ 2 + 2 * a ^ 2 * c⁻¹ ^ 3) U (fun y => (f y)⁻¹) := by
  have hne : ∀ y ∈ U, f y ≠ 0 := fun y hy => (hc.trans_le (hcf y hy)).ne'
  refine ⟨hf.1.inv hne, fun x hx => ?_⟩
  obtain ⟨f0, f1⟩ := hf.2 x hx
  have ha : 0 ≤ a := (abs_nonneg _).trans f0
  have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
  have n1 : 0 ≤ a * c⁻¹ ^ 2 := mul_nonneg ha (pow_nonneg hci _)
  have n2 : 0 ≤ 2 * a ^ 2 * c⁻¹ ^ 3 :=
    mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (pow_nonneg hci _)
  have hu : |(f x)⁻¹| ≤ c⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hc ((hcf x hx).trans (le_abs_self _))
  have first : ∀ k, ∀ y ∈ U, pd k (fun z => (f z)⁻¹) y = -pd k f y * ((f y)⁻¹ * (f y)⁻¹) := by
    intro k y hy
    have h : HasFDerivAt (fun z => (f z)⁻¹) (-(f y ^ 2)⁻¹ • fderiv ℝ f y) y :=
      (hasDerivAt_inv (hne y hy)).comp_hasFDerivAt y (hf.differentiableAt hU hy).hasFDerivAt
    unfold pd
    rw [h.fderiv, smul_apply, smul_eq_mul, sq, mul_inv]
    ring
  refine ⟨by linarith, fun k => ?_⟩
  have di : DifferentiableAt ℝ (fun z => (f z)⁻¹) x :=
    (hf.differentiableAt hU hx).inv (hne x hx)
  have df' := hf.differentiableAt_pd hU hx k
  have second : pd k (pd k fun z => (f z)⁻¹) x =
      -pd k (pd k f) x * ((f x)⁻¹ * (f x)⁻¹) + 2 * pd k f x ^ 2 * (f x)⁻¹ ^ 3 := by
    have neg : pd k (fun z => -pd k f z) x = -pd k (pd k f) x := by
      simp only [pd, fderiv_fun_neg, neg_apply]
      rfl
    rw [pd_congr k (eventually_of_mem (hU.mem_nhds hx) (first k)),
      pd_mul (f := fun z => -pd k f z) (g := fun z => (f z)⁻¹ * (f z)⁻¹) k df'.neg (di.mul di),
      neg, pd_mul k di di, first k x hx]
    ring
  have hsq : |(f x)⁻¹ * (f x)⁻¹| ≤ c⁻¹ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hu hu (abs_nonneg _) hci
  have h1 : |-pd k f x * ((f x)⁻¹ * (f x)⁻¹)| ≤ a * c⁻¹ ^ 2 := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (f1 k).1 hsq (abs_nonneg _) ha
  have h2 : |-pd k (pd k f) x * ((f x)⁻¹ * (f x)⁻¹)| ≤ a * c⁻¹ ^ 2 := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (f1 k).2 hsq (abs_nonneg _) ha
  have h3 : |2 * pd k f x ^ 2 * (f x)⁻¹ ^ 3| ≤ 2 * a ^ 2 * c⁻¹ ^ 3 := by
    rw [abs_mul, abs_mul, abs_two, abs_pow, abs_pow]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (f1 k).1 2
    have h5 := pow_le_pow_left₀ (abs_nonneg _) hu 3
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 two_pos.le) h5
      (pow_nonneg (abs_nonneg _) _) (mul_nonneg two_pos.le (sq_nonneg _))
  rw [first k x hx, second]
  exact ⟨by linarith, (abs_add_le _ _).trans (by linarith)⟩

/-! ## The bound -/

theorem gradient_apply (ψ : Rd d → ℝ) (x : Rd d) (i : Fin d) : gradient ψ x i = pd i ψ x := by
  have h : inner ℝ (gradient ψ x) (EuclideanSpace.single i (1 : ℝ)) = pd i ψ x := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← h, EuclideanSpace.inner_single_right]
  simp

theorem norm_gradient (ψ : Rd d → ℝ) (x : Rd d) : ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem norm_gradient_sq (ψ : Rd d → ℝ) (x : Rd d) :
    ‖gradient ψ x‖ ^ 2 = ∑ i, pd i ψ x * pd i ψ x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gradient_apply, sq]

theorem D2_eq (ψ : Rd d → ℝ) (x u v : Rd d) : D2 ψ x u v = fderiv ℝ (fderiv ℝ ψ) x u v := by
  rw [D2, iteratedFDeriv_two_apply]
  rfl

theorem bilin_eq_sum (B : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) (u v : Rd d) :
    B u v = ∑ i, ∑ j, B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * u i * v j := by
  have e : ∀ w : Rd d, w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := fun w => by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
    simpa using h.symm
  conv_lhs => rw [e u, e v]
  rw [map_sum B, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

theorem qBounds : PQBounds := by
  intro d m M hm hM
  set c : ℝ := m ^ 2 with hc
  set aN : ℝ := d * (d * (4 * (4 * M * M) * M)) with haN
  set aD : ℝ := d * (4 * M * M) with haD
  set aI : ℝ := c⁻¹ + aD * c⁻¹ ^ 2 + 2 * aD ^ 2 * c⁻¹ ^ 3 with haI
  set B : ℝ := 4 * aN * aI + |-m| with hB
  have hcpos : 0 < c := pow_pos hm 2
  have hB0 : 0 < B := by
    have : 0 ≤ 4 * aN * aI := by positivity
    have : 0 < |-m| := by rw [abs_neg]; exact abs_pos.2 hm.ne'
    linarith
  refine ⟨(d + 1) * B, mul_pos (by positivity) hB0, fun U ψ hU hψ => ?_⟩
  have h4 := hψ.smooth
  have hp : ∀ i, Jet2 M U (pd i ψ) := by
    intro i
    refine ⟨contDiffOn_pd hU i h4 (by norm_num), fun x hx => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
    · exact (abs_pd_le hU hx h4 i (by norm_num)).trans (hψ.bound x hx 1 le_rfl (by norm_num))
    · exact (abs_pd_pd_le hU hx h4 k i (by norm_num)).trans
        (hψ.bound x hx 2 (by norm_num) (by norm_num))
    · exact (abs_pd_pd_pd_le hU hx h4 k k i).trans
        (hψ.bound x hx 3 (by norm_num) (by norm_num))
  have hP : ∀ i j, Jet2 M U (pd i (pd j ψ)) := by
    intro i j
    have h3 : ContDiffOn ℝ 3 (pd j ψ) U := contDiffOn_pd hU j h4 (by norm_num)
    refine ⟨contDiffOn_pd hU i h3 (by norm_num), fun x hx => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
    · exact (abs_pd_pd_le hU hx h4 i j (by norm_num)).trans
        (hψ.bound x hx 2 (by norm_num) (by norm_num))
    · exact (abs_pd_pd_pd_le hU hx h4 k i j).trans
        (hψ.bound x hx 3 (by norm_num) (by norm_num))
    · exact (abs_pd_pd_pd_pd_le hU hx h4 k k i j).trans
        (hψ.bound x hx 4 (by norm_num) le_rfl)
  have hN : Jet2 aN U (fun y => ∑ i, ∑ j, pd i (pd j ψ) y * pd i ψ y * pd j ψ y) :=
    Jet2.sum hU fun i => Jet2.sum hU fun j => ((hP i j).mul hU (hp i)).mul hU (hp j)
  have hD : Jet2 aD U (fun y => ∑ i, pd i ψ y * pd i ψ y) :=
    Jet2.sum hU fun i => (hp i).mul hU (hp i)
  have hDc : ∀ y ∈ U, c ≤ ∑ i, pd i ψ y * pd i ψ y := by
    intro y hy
    rw [← norm_gradient_sq, norm_gradient]
    exact pow_le_pow_left₀ hm.le (hψ.grad y hy) 2
  have hq := Jet2.add hU (hN.mul hU (hD.inv hU hcpos hDc)) (Jet2.const (-m))
  rw [← haI, ← hB] at hq
  have e : ∀ y ∈ U, qfun m ψ y =
      (∑ i, ∑ j, pd i (pd j ψ) y * pd i ψ y * pd j ψ y)
        * (∑ i, pd i ψ y * pd i ψ y)⁻¹ + -m := by
    intro y hy
    have h2 : ContDiffOn ℝ 2 ψ U := h4.of_le (by norm_num)
    have hN' : D2 ψ y (gradient ψ y) (gradient ψ y) =
        ∑ i, ∑ j, pd i (pd j ψ) y * pd i ψ y * pd j ψ y := by
      rw [D2_eq, bilin_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← pd_pd_eq hU hy h2, gradient_apply, gradient_apply]
    rw [qfun, hN', norm_gradient_sq, div_eq_mul_inv, sub_eq_add_neg]
  refine ⟨hq.1.congr e, fun x hx => ?_⟩
  have hev := eventually_of_mem (hU.mem_nhds hx) e
  have hBle : B ≤ (d + 1) * B := le_mul_of_one_le_left hB0.le (by simp)
  refine ⟨?_, ?_⟩
  · rw [e x hx]
    exact (hq.2 x hx).1.trans hBle
  · rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, laplacian_eq_sum_pd hU hx hq.1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ((hq.2 x hx).2 k).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simp) hB0.le

end RigidityAllD

#print axioms RigidityAllD.qBounds
