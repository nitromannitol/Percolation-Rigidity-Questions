import RigidityAllD.StatementsA

/-!
# Small solutions

Duality turns the Carleman estimate into a solution of `Δu = Δχ` with `u e^{-Φ}` small in `ℓ²`.
Then `h = χ - u` is harmonic, close to one near the origin and small on the distant balls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- A stretched exponential beats a power. -/
private lemma pow_exp_small (n : ℕ) {b M ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      M * (L : ℝ) ^ n * Real.exp (-(b * (L : ℝ) ^ (1 / 8 : ℝ))) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => M * (x ^ ((8 * n : ℕ) : ℝ) * Real.exp (-b * x))) atTop
      (𝓝 (M * 0)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ b hb).const_mul M
  have h2 : Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at h1
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((h1.comp h2).eventually_le_const hε)
  refine ⟨L₁, fun L hL => ?_⟩
  have h3 := hL₁ L hL
  have h4 : ((L : ℝ) ^ (1 / 8 : ℝ)) ^ ((8 * n : ℕ) : ℝ) = (L : ℝ) ^ n := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast (L : ℝ) n]
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply, h4, neg_mul] at h3
  rwa [mul_assoc]

/-- On every component where the two bounds hold there is a harmonic function which is at least
`1/2` near the origin and small on the distant balls. -/
theorem smallSolutions_of : SmallSolutionsPiece := by
  intro hdual hsrc d hd P hP hgeo hcarl θ κ C₀ hθ hκ hC₀
  obtain ⟨C, Lc, hC, hcarl⟩ := hcarl θ κ C₀ hθ hκ hC₀
  obtain ⟨Cs, Ls, hCs, hsrc⟩ := hsrc d hd P hgeo
  have hε : 0 < P.ε := hP.2.1
  have hε1 : P.ε < 1 / 32 := hP.2.2.1
  have hlh : bLow < bHigh := by
    unfold bLow bHigh
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hlow : 0 < bLow := by unfold bLow; positivity
  obtain ⟨L₂, hL₂⟩ := pow_exp_small (d + 2) (b := bHigh - bLow) (M := C * Cs) (ε := 1 / 2)
    (by linarith) (by norm_num)
  obtain ⟨L₃, hL₃⟩ := pow_exp_small (d + 2) (b := bHigh) (M := C * Cs) (ε := 1)
    (by linarith) one_pos
  refine ⟨Lc + Ls + L₂ + L₃ + 4, fun ω K L hL hLbig hH => ?_⟩
  have hL4 : 4 ≤ L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL4
  obtain ⟨_, hffin, hfbound⟩ := hsrc ω K L hL (by omega)
  set χ : K → ℝ := ballIndicator K L with hχ
  set w : K → ℝ := fun x => Real.exp (Phi P L (pos x)) with hwdef
  set ρ : K → ℝ := fun x => radius L (pos x) ^ (2 - 3 / 16 : ℝ) with hρdef
  have hrad : ∀ x : K, 0 < radius L (pos x) := by
    intro x
    unfold radius
    rw [Real.sqrt_pos]
    nlinarith [sq_nonneg ‖pos x‖]
  have hw : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hρ : ∀ x, 0 < ρ x := fun x => Real.rpow_pos_of_pos (hrad x) _
  have hest : ∀ v : K → ℝ, (Function.support v).Finite →
      Real.sqrt (∑' x, (w x * v x / ρ x) ^ 2) ≤
        C * Real.sqrt (∑' x, (w x * graphLap (componentGraph K) v x) ^ 2) := by
    intro v hv
    have h1 := hcarl ω K L hL (by omega) hH v hv
    have h2 : ∀ x : K, w x * v x / ρ x
        = radius L (pos x) ^ (-2 + 3 / 16 : ℝ) * Real.exp (Phi P L (pos x)) * v x := by
      intro x
      simp only [hwdef, hρdef]
      rw [show (-2 + 3 / 16 : ℝ) = -(2 - 3 / 16) by ring, Real.rpow_neg (hrad x).le,
        div_eq_inv_mul, mul_assoc]
    simp only [h2]
    exact h1
  obtain ⟨u, hu, husum, hubound⟩ := hdual K (componentGraph K) w ρ hw hρ C hC.le hest
    (componentLaplacian K χ) hffin
  set B : ℝ := C * (Cs * (L : ℝ) ^ (d + 2) * Real.exp (-(bHigh * (L : ℝ) ^ (1 / 8 : ℝ))))
    with hB
  have hB0 : 0 ≤ B := by positivity
  have hux : ∀ x : K, |u x| ≤ B * w x := by
    intro x
    have h1 : (u x / w x) ^ 2 ≤ ∑' y, (u y / w y) ^ 2 :=
      husum.le_tsum x fun _ _ => sq_nonneg _
    have h2 : |u x / w x| ≤ B :=
      (Real.abs_le_sqrt h1).trans (hubound.trans (mul_le_mul_of_nonneg_left hfbound hC.le))
    rwa [abs_div, abs_of_pos (hw x), div_le_iff₀ (hw x)] at h2
  have hbasis : ‖basis d 0‖ = 1 := by
    have h0 : 0 < d := by omega
    have h1 : basis d 0 = EuclideanSpace.single (⟨0, h0⟩ : Fin d) (1 : ℝ) := by
      ext j
      simp [basis, Fin.ext_iff]
    rw [h1, PiLp.norm_single, norm_one]
  refine ⟨fun x => χ x - u x, fun x => ?_, fun x hx => ?_, fun T hTd hT x hx => ?_⟩
  · have h1 : componentLaplacian K (fun x => χ x - u x) x
        = componentLaplacian K χ x - graphLap (componentGraph K) u x := by
      unfold componentLaplacian graphLap
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hu x, sub_self]
  · have hχ1 : χ x = 1 := by
      have : ‖pos x‖ ≤ (L : ℝ) := by linarith
      simp [hχ, ballIndicator, this]
    have h1 : |u x| ≤ 1 / 2 := by
      refine (hux x).trans ?_
      have h2 : w x ≤ Real.exp (bLow * (L : ℝ) ^ (1 / 8 : ℝ)) :=
        Real.exp_le_exp.2 ((hgeo L hL hL4).1 (pos x) hx)
      refine (mul_le_mul_of_nonneg_left h2 hB0).trans (le_of_eq_of_le ?_ (hL₂ L (by omega)))
      rw [hB, show -((bHigh - bLow) * (L : ℝ) ^ (1 / 8 : ℝ))
          = -(bHigh * (L : ℝ) ^ (1 / 8 : ℝ)) + bLow * (L : ℝ) ^ (1 / 8 : ℝ) by ring,
        Real.exp_add]
      ring
    have h3 := (abs_le.1 h1).2
    change 1 / 2 ≤ χ x - u x
    rw [hχ1]; linarith
  · have hTr : 16 * (L : ℝ) ≤ T := by exact_mod_cast hT
    have hfar : (L : ℝ) < ‖pos x‖ := by
      have h1 := norm_le_norm_add_norm_sub (pos x) ((T : ℝ) • basis d 0)
      rw [norm_smul, hbasis, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
      have h2 : P.ε / 2 * (T : ℝ) ≤ 1 / 64 * T :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have hχ0 : χ x = 0 := by
      simp [hχ, ballIndicator, not_le.2 hfar]
    change |χ x - u x| ≤ _
    rw [hχ0, zero_sub, abs_neg]
    refine (hux x).trans ?_
    have h2 : w x ≤ Real.exp (-(T : ℝ) ^ (1 / 8 : ℝ)) :=
      Real.exp_le_exp.2 ((hgeo L hL hL4).2.2 T hTd hT (pos x) hx)
    have h3 : B ≤ 1 := by
      refine le_of_eq_of_le ?_ (hL₃ L (by omega))
      rw [hB]; ring
    refine (mul_le_mul h3 h2 (hw x).le zero_le_one).trans (le_of_eq (one_mul _))

end RigidityAllD

#print axioms RigidityAllD.smallSolutions_of
