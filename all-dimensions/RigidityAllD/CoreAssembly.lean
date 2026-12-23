import RigidityAllD.StatementsA

/-!
# Nonconstancy and positive density

The ball count at the origin and at one distant centre gives two vertices where the harmonic
function takes different values, and at all distant centres it gives positive density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- On one component: the small solution is not constant, and the set where it is small has positive
density. -/
theorem coreAssembly_of : CoreAssembly := by
  intro hSS hball hdens d hd P hP hgeo hcarl θ κ C₀ hθ hκ hC₀
  obtain ⟨La, hS⟩ := hSS d hd P hP hgeo hcarl θ κ C₀ hθ hκ hC₀
  have hε : 0 < P.ε := hP.2.1
  have hε1 : P.ε < 1 / 32 := hP.2.2.1
  set a : ℝ := P.ε / 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 / 64 := by rw [ha]; linarith
  obtain ⟨c, Rb, hc, hball⟩ := hball d hd a θ ha0 (by linarith) hθ
  refine ⟨La + Rb + 1, fun ω K L hL hLbig hH => ?_⟩
  obtain ⟨h, hharm, hnear, hfar⟩ := hS ω K L hL (by omega) hH
  have hL1 : 1 ≤ L := by omega
  have hbasis : ‖basis d 0‖ = 1 := by
    have h0 : 0 < d := by omega
    have h1 : basis d 0 = EuclideanSpace.single (⟨0, h0⟩ : Fin d) (1 : ℝ) := by
      ext j
      simp [basis, Fin.ext_iff]
    rw [h1, PiLp.norm_single, norm_one]
  -- the ball count, for the vertices of the component
  have hcount : ∀ R : ℕ, IsDyadic R → L ≤ R → ∀ z : Rd d, ‖z‖ ≤ 2 * R →
      c * (R : ℝ) ^ d ≤ (({x : K | ‖pos x - z‖ ≤ a * R}).ncard : ℝ) := by
    intro R hR hLR z hz
    refine (hball ω K R hR (by omega) (hH R hR hLR).2 z hz).trans (le_of_eq ?_)
    have h1 : ((fun x : K => x.val) '' {x : K | ‖pos x - z‖ ≤ a * R})
        = K.supp ∩ {y : Vertex d | ‖latticeEuclideanEmbedding y - z‖ ≤ a * R} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · rintro ⟨hyK, hy⟩
        exact ⟨⟨y, hyK⟩, hy, rfl⟩
    rw [← h1, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdy : ∀ T : ℕ, IsDyadic T → L ≤ T → ‖(T : ℝ) • basis d 0‖ ≤ 2 * T := by
    intro T _ _
    rw [norm_smul, hbasis, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) T]
  have hpos : ∀ R : ℕ, 1 ≤ R → ∀ s : Set K, c * (R : ℝ) ^ d ≤ (s.ncard : ℝ) → s.Nonempty := by
    intro R hR s hs
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have h1 : (0 : ℝ) < (s.ncard : ℝ) := lt_of_lt_of_le (by positivity) hs
    exact Set.nonempty_of_ncard_ne_zero (by
      intro h0
      rw [h0, Nat.cast_zero] at h1
      exact lt_irrefl _ h1)
  have h16 : IsDyadic (16 * L) := by
    obtain ⟨n, hn⟩ := hL
    exact ⟨n + 4, by rw [hn, pow_add]; ring⟩
  -- nonconstancy
  have hne : ∃ x y, h x ≠ h y := by
    obtain ⟨x, hx⟩ := hpos L hL1 _ (hcount L hL le_rfl 0 (by simp))
    obtain ⟨y, hy⟩ := hpos (16 * L) (by omega) _
      (hcount (16 * L) h16 (by omega) _ (hdy (16 * L) h16 (by omega)))
    have h1 : 1 / 2 ≤ h x := by
      refine hnear x ?_
      have h2 : ‖pos x - 0‖ ≤ a * L := hx
      rw [sub_zero] at h2
      have h3 : a * (L : ℝ) ≤ 1 / 4 * L :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have h4 : |h y| < 1 / 2 := by
      refine lt_of_le_of_lt (hfar (16 * L) h16 le_rfl y hy) ?_
      have h5 : (1 : ℝ) ≤ ((16 * L : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 16 * L by omega)) (by norm_num)
      refine lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg h5)) ?_
      rw [Real.exp_neg, one_div]
      refine inv_strictAnti₀ two_pos ?_
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
      linarith
    refine ⟨x, y, fun hxy => ?_⟩
    have h6 := (abs_lt.1 h4).2
    rw [← hxy] at h6
    linarith
  refine ⟨h, hharm, hne, hfar, ?_⟩
  refine hdens d (by omega) a c ha0 (by linarith) hc ω K (16 * L) fun T hT hTL => ?_
  exact hcount T hT (by omega) _ (hdy T hT (by omega))

end RigidityAllD

#print axioms RigidityAllD.coreAssembly_of
