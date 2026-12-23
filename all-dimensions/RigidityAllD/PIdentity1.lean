/-
The pointwise identity of the Carleman computation: `2 (Sg)(Ag)` is the main term plus the
divergence of `flux1`. The first lemmas are the rules for partial derivatives which the other
identities use too.
-/
import RigidityAllD.StatementsB

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ} {U : Set (Rd d)} {x : Rd d} {f g : Rd d → ℝ}

/-! ## Partial derivatives -/

theorem contDiffOn_pd (hU : IsOpen U) (i : Fin d) {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f U)
    (h : m + 1 ≤ n) : ContDiffOn ℝ m (pd i f) U :=
  (hf.fderiv_of_isOpen hU h).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn (hU : IsOpen U) (hx : x ∈ U) {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn hn).differentiableAt (hU.mem_nhds hx)

theorem pd_const (i : Fin d) (c : ℝ) : pd i (fun _ => c) x = 0 := by
  simp [pd]

theorem pd_add (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

theorem pd_sub (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp [pd, fderiv_fun_sub hf hg]

theorem pd_mul (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp [pd, fderiv_fun_mul hf hg]
  ring

theorem pd_sq (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => f y ^ 2) x = 2 * f x * pd i f x := by
  simp only [sq]
  rw [pd_mul i hf hf]
  ring

theorem pd_sum (i : Fin d) {F : Fin d → Rd d → ℝ} (hF : ∀ j, DifferentiableAt ℝ (F j) x) :
    pd i (fun y => ∑ j, F j y) x = ∑ j, pd i (F j) x := by
  simp [pd, fderiv_fun_sum (u := Finset.univ) fun j _ => hF j]

theorem pd_pd_eq (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) (i j : Fin d) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)
  unfold pd
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem pd_comm (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) (i j : Fin d) :
    pd i (pd j f) x = pd j (pd i f) x := by
  rw [pd_pd_eq hU hx hf, pd_pd_eq hU hx hf]
  have h : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  exact h.eq _ _

theorem laplacian_eq_sum_pd (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    Δ f x = ∑ i, pd i (pd i f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, pd_pd_eq hU hx hf]
  simp

/-! ## The identity -/

/-- The identity between the values at one point: `p`, `a` the gradients of `ψ`, `g`; `P`, `H`
their Hessians; `l` the Laplacian of `ψ`, `q` its gradient and `r` its second derivatives. -/
private theorem identity1_algebra (p a q r : Fin d → ℝ) (P H : Fin d → Fin d → ℝ)
    (hH : ∀ i j, H i j = H j i) (g l τ : ℝ) (hl : ∑ i, P i i = l) :
    2 * ((∑ i, H i i) + τ ^ 2 * (∑ i, p i ^ 2) * g)
        * (-2 * τ * (∑ i, p i * a i) - τ * l * g) =
      (4 * τ * (∑ i, ∑ j, P i j * a i * a j)
          + 4 * τ ^ 3 * (∑ i, ∑ j, P i j * p i * p j) * g ^ 2 - τ * (∑ i, r i) * g ^ 2)
        + ∑ i, (-4 * τ * (∑ j, (P i j * a j + p j * H i j)) * a i
            + -4 * τ * (∑ j, p j * a j) * H i i
            + (2 * τ * (∑ j, 2 * a j * H i j) * p i + 2 * τ * (∑ j, a j ^ 2) * P i i)
            - (2 * τ * a i * l * a i + 2 * τ * g * q i * a i + 2 * τ * g * l * H i i)
            + (τ * (2 * g * a i) * q i + τ * g ^ 2 * r i)
            - (2 * τ ^ 3 * (∑ j, 2 * p j * P i j) * g ^ 2 * p i
              + 2 * τ ^ 3 * (∑ j, p j ^ 2) * (2 * g * a i) * p i
              + 2 * τ ^ 3 * (∑ j, p j ^ 2) * g ^ 2 * P i i)) := by
  have e : ∀ i, (-4 * τ * (∑ j, (P i j * a j + p j * H i j)) * a i
        + -4 * τ * (∑ j, p j * a j) * H i i
        + (2 * τ * (∑ j, 2 * a j * H i j) * p i + 2 * τ * (∑ j, a j ^ 2) * P i i)
        - (2 * τ * a i * l * a i + 2 * τ * g * q i * a i + 2 * τ * g * l * H i i)
        + (τ * (2 * g * a i) * q i + τ * g ^ 2 * r i)
        - (2 * τ ^ 3 * (∑ j, 2 * p j * P i j) * g ^ 2 * p i
          + 2 * τ ^ 3 * (∑ j, p j ^ 2) * (2 * g * a i) * p i
          + 2 * τ ^ 3 * (∑ j, p j ^ 2) * g ^ 2 * P i i)) =
      (-4 * τ) * ((∑ j, P i j * a j) * a i) + (-4 * τ) * ((∑ j, p j * H i j) * a i)
        + (-4 * τ * (∑ j, p j * a j)) * H i i
        + (4 * τ) * ((∑ j, a j * H i j) * p i) + (2 * τ * (∑ j, a j ^ 2)) * P i i
        + (-2 * τ * l) * a i ^ 2 + (-2 * τ * g * l) * H i i + (τ * g ^ 2) * r i
        + (-4 * τ ^ 3 * g ^ 2) * ((∑ j, p j * P i j) * p i)
        + (-4 * τ ^ 3 * (∑ j, p j ^ 2) * g) * (p i * a i)
        + (-2 * τ ^ 3 * (∑ j, p j ^ 2) * g ^ 2) * P i i := by
    intro i
    have h1 : ∑ j, 2 * a j * H i j = 2 * ∑ j, a j * H i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, 2 * p j * P i j = 2 * ∑ j, p j * P i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, Finset.sum_add_distrib]
    ring
  have hS : ∑ i, (∑ j, a j * H i j) * p i = ∑ i, (∑ j, p j * H i j) * a i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hH j i]; ring
  have hQ : ∑ i, ∑ j, P i j * a i * a j = ∑ i, (∑ j, P i j * a j) * a i := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ i, ∑ j, P i j * p i * p j = ∑ i, (∑ j, p j * P i j) * p i := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hS, hQ, hR, hl]
  ring

theorem identity1 : PIdentity1 := by
  intro d U ψ g τ hU hψ hg x hx
  have hp : ∀ i, ContDiffOn ℝ 3 (pd i ψ) U := fun i => contDiffOn_pd hU i hψ (by norm_num)
  have ha : ∀ i, ContDiffOn ℝ 1 (pd i g) U := fun i => contDiffOn_pd hU i hg (by norm_num)
  have hψ2 : ContDiffOn ℝ 2 ψ U := hψ.of_le (by norm_num)
  have hL : ContDiffOn ℝ 2 (Δ ψ) U :=
    (ContDiffOn.sum fun j _ => contDiffOn_pd hU j (hp j) (by norm_num)).congr fun y hy =>
      laplacian_eq_sum_pd hU hy hψ2
  have hq : ∀ i, ContDiffOn ℝ 1 (pd i (Δ ψ)) U := fun i => contDiffOn_pd hU i hL (by norm_num)
  have dg : DifferentiableAt ℝ g x := differentiableAt_of_contDiffOn hU hx hg two_ne_zero
  have dp : ∀ i, DifferentiableAt ℝ (pd i ψ) x := fun i =>
    differentiableAt_of_contDiffOn hU hx (hp i) (by norm_num)
  have da : ∀ i, DifferentiableAt ℝ (pd i g) x := fun i =>
    differentiableAt_of_contDiffOn hU hx (ha i) one_ne_zero
  have dL : DifferentiableAt ℝ (Δ ψ) x := differentiableAt_of_contDiffOn hU hx hL two_ne_zero
  have dq : ∀ i, DifferentiableAt ℝ (pd i (Δ ψ)) x := fun i =>
    differentiableAt_of_contDiffOn hU hx (hq i) one_ne_zero
  have key : ∀ i, pd i (flux1 τ ψ g i) x =
      -4 * τ * (∑ j, (pd i (pd j ψ) x * pd j g x + pd j ψ x * pd i (pd j g) x)) * pd i g x
        + -4 * τ * (∑ j, pd j ψ x * pd j g x) * pd i (pd i g) x
        + (2 * τ * (∑ j, 2 * pd j g x * pd i (pd j g) x) * pd i ψ x
          + 2 * τ * (∑ j, pd j g x ^ 2) * pd i (pd i ψ) x)
        - (2 * τ * pd i g x * Δ ψ x * pd i g x + 2 * τ * g x * pd i (Δ ψ) x * pd i g x
          + 2 * τ * g x * Δ ψ x * pd i (pd i g) x)
        + (τ * (2 * g x * pd i g x) * pd i (Δ ψ) x + τ * g x ^ 2 * pd i (pd i (Δ ψ)) x)
        - (2 * τ ^ 3 * (∑ j, 2 * pd j ψ x * pd i (pd j ψ) x) * g x ^ 2 * pd i ψ x
          + 2 * τ ^ 3 * (∑ j, pd j ψ x ^ 2) * (2 * g x * pd i g x) * pd i ψ x
          + 2 * τ ^ 3 * (∑ j, pd j ψ x ^ 2) * g x ^ 2 * pd i (pd i ψ) x) := by
    intro i
    unfold flux1
    simp (disch := fun_prop) only [pd_sub, pd_add, pd_mul, pd_sq, pd_sum, pd_const]
    ring
  have h := identity1_algebra (fun i => pd i ψ x) (fun i => pd i g x) (fun i => pd i (Δ ψ) x)
    (fun i => pd i (pd i (Δ ψ)) x) (fun i j => pd i (pd j ψ) x) (fun i j => pd i (pd j g) x)
    (fun i j => pd_comm hU hx hg i j) (g x) (Δ ψ x) τ (laplacian_eq_sum_pd hU hx hψ2).symm
  rw [Finset.sum_congr rfl fun i _ => key i]
  unfold opS opA mainTerm
  rw [laplacian_eq_sum_pd hU hx hg, laplacian_eq_sum_pd hU hx hL]
  exact h

end RigidityAllD

#print axioms RigidityAllD.identity1
