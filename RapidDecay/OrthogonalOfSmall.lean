/-
A potential that decays faster than `|x|^(-(d-2+k))` has a source which is orthogonal to the
growth order `k` (`OrthogonalOfSmall` of PiecesRare.lean; this is the direction of the lemma on
moments and decay which goes from decay to orthogonality).

With a cutoff `η` at scale `R`, the pairing `∑ f q` is a sum over the edges of one annulus. It is
bounded by the Caccioppoli inequality for the potential and for `q`, the decay of the potential,
and the growth of `q`.
-/
import RapidDecay.PiecesRare
import RapidDecay.GrowthSpaceBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

namespace OrthogonalOfSmallProof

/-! ### Norms, balls and degrees -/

theorem mem_ball0 (C : OpenComponent ω) (r : ℝ) (x : C) :
    x ∈ componentEuclideanBall C 0 r ↔ enorm' x < r := by
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    simp [latticeEuclideanEmbedding]
  rw [mem_componentEuclideanBall, h0, dist_zero_right]
  rfl

theorem enorm_adj {C : OpenComponent ω} {x y : C} (h : (componentGraph C).Adj x y) :
    |enorm' y - enorm' x| ≤ 1 := by
  have h1 : dist (latticeEuclideanEmbedding y.val) (latticeEuclideanEmbedding x.val) = 1 :=
    dist_embedding_adj h.symm
  unfold enorm'
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← dist_eq_norm, h1]

theorem card_nbr (C : OpenComponent ω) (x : C) :
    (((componentGraph C).neighborFinset x).card : ℝ) ≤ 2 * d := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast componentGraph_degree_le C x

theorem card_ball (C : OpenComponent ω) (r : ℝ) (hr : 1 ≤ r) :
    ((componentEuclideanBall C 0 r).card : ℝ) ≤ (5 * r) ^ d := by
  have hr0 : (0 : ℝ) ≤ r := zero_le_one.trans hr
  refine (componentEuclideanBall_card_le_box C 0 r).trans
    (pow_le_pow_left₀ (by positivity) ?_ d)
  have := (Nat.ceil_lt_add_one hr0).le
  linarith

/-- A sum over the neighbours of the points of `S` is at most `2d` times the sum over a set which
contains all these neighbours. -/
theorem sum_nbr_le (C : OpenComponent ω) (S T : Finset C) (g : C → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hST : ∀ x ∈ S, ∀ y, (componentGraph C).Adj x y → y ∈ T) :
    ∑ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, g y ≤ 2 * d * ∑ y ∈ T, g y := by
  have h1 : ∀ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, g y
      = ∑ y ∈ T, if (componentGraph C).Adj x y then g y else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨hST x hx y h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg y)
  refine le_trans ?_ (card_nbr C y)
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  rw [SimpleGraph.mem_neighborFinset]
  exact ((Finset.mem_filter.mp hx).2).symm

/-! ### The cutoffs -/

/-- `t` cut to the interval `[0, 1]`. -/
noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_lip (a b : ℝ) : |clamp a - clamp b| ≤ |a - b| := by
  unfold clamp
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem clamp_of_one_le {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := by
  unfold clamp
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem clamp_of_nonpos {t : ℝ} (h : t ≤ 0) : clamp t = 0 := by
  unfold clamp
  exact max_eq_left ((min_le_right _ _).trans h)

/-- Equal to `1` on the ball of radius `R`, to `0` outside the ball of radius `2R`. -/
noncomputable def eta {C : OpenComponent ω} (R : ℝ) (x : C) : ℝ := clamp (2 - enorm' x / R)

/-- Equal to `1` on the annulus `3R/4 ≤ |x| ≤ 11R/4`, to `0` outside `R/2 < |x| < 3R`. -/
noncomputable def psi {C : OpenComponent ω} (R : ℝ) (x : C) : ℝ :=
  clamp (min (4 * enorm' x / R - 2) (12 - 4 * enorm' x / R))

theorem eta_lip {C : OpenComponent ω} {R : ℝ} (hR : 0 < R) {x y : C}
    (h : (componentGraph C).Adj x y) : |eta R y - eta R x| ≤ 1 / R := by
  refine (clamp_lip _ _).trans ?_
  have e : (2 - enorm' y / R) - (2 - enorm' x / R) = -((enorm' y - enorm' x) / R) := by ring
  rw [e, abs_neg, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right (enorm_adj h) hR.le

theorem psi_lip {C : OpenComponent ω} {R : ℝ} (hR : 0 < R) {x y : C}
    (h : (componentGraph C).Adj x y) : |psi R x - psi R y| ≤ 4 / R := by
  refine (clamp_lip _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  have h1 : |enorm' x - enorm' y| ≤ 1 := by
    rw [abs_sub_comm]
    exact enorm_adj h
  have h2 : |4 * (enorm' x - enorm' y) / R| ≤ 4 / R := by
    rw [abs_div, abs_of_pos hR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  refine max_le ?_ ?_
  · have e : (4 * enorm' x / R - 2) - (4 * enorm' y / R - 2)
        = 4 * (enorm' x - enorm' y) / R := by ring
    rw [e]
    exact h2
  · have e : (12 - 4 * enorm' x / R) - (12 - 4 * enorm' y / R)
        = -(4 * (enorm' x - enorm' y) / R) := by ring
    rw [e, abs_neg]
    exact h2

theorem psi_eq_one {C : OpenComponent ω} {R : ℝ} (hR : 0 < R) {x : C}
    (h1 : 3 * R / 4 ≤ enorm' x) (h2 : enorm' x ≤ 11 * R / 4) : psi R x = 1 := by
  refine clamp_of_one_le (le_min ?_ ?_)
  · have : 3 ≤ 4 * enorm' x / R := by
      rw [le_div_iff₀ hR]
      linarith
    linarith
  · have : 4 * enorm' x / R ≤ 11 := by
      rw [div_le_iff₀ hR]
      linarith
    linarith

theorem lt_of_psi_ne_zero {C : OpenComponent ω} {R : ℝ} (hR : 0 < R) {x : C}
    (h : psi R x ≠ 0) : R / 2 < enorm' x ∧ enorm' x < 3 * R := by
  constructor
  · by_contra hc
    apply h
    refine clamp_of_nonpos ((min_le_left _ _).trans ?_)
    have : 4 * enorm' x / R ≤ 2 := by
      rw [div_le_iff₀ hR]
      linarith [not_lt.mp hc]
    linarith
  · by_contra hc
    apply h
    refine clamp_of_nonpos ((min_le_right _ _).trans ?_)
    have : 12 ≤ 4 * enorm' x / R := by
      rw [le_div_iff₀ hR]
      linarith [not_lt.mp hc]
    linarith

/-! ### Caccioppoli on an annulus -/

/-- The energy of a function which is harmonic on `R/2 < |x| < 3R`, over the annulus
`3R/4 ≤ |x| ≤ 11R/4`. The bound `g` is used on `|x| ≥ R/4` only. -/
theorem energy_le (C : OpenComponent ω) (w g : C → ℝ) (R : ℝ) (hR : 4 ≤ R)
    (hharm : ∀ x : C, R / 2 < enorm' x → enorm' x < 3 * R → componentLaplacian C w x = 0)
    (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ x : C, R / 4 ≤ enorm' x → w x ^ 2 ≤ g x) :
    ∑ x ∈ (componentEuclideanBall C 0 (4 * R)).filter
          (fun x => 3 * R / 4 ≤ enorm' x ∧ enorm' x ≤ 11 * R / 4),
        ∑ y ∈ (componentGraph C).neighborFinset x, (w y - w x) ^ 2
      ≤ 256 * d / R ^ 2 * ∑ x ∈ componentEuclideanBall C 0 (5 * R), g x := by
  have hR0 : 0 < R := by linarith
  set G := componentGraph C with hG
  set S := componentEuclideanBall C 0 (4 * R) with hS
  set S' := componentEuclideanBall C 0 (5 * R) with hS'
  set B := S.filter (fun x => R / 2 < enorm' x ∧ enorm' x < 3 * R) with hB
  have hnbS : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    have h1 := (Finset.mem_filter.mp hx).2.2
    have h2 := (abs_le.mp (enorm_adj hxy)).2
    exact (mem_ball0 C _ y).mpr (by linarith)
  have hmain := Network.caccioppoli_of_support (Network.isCond_unitCond (G := G)) S B w (psi R)
    (fun x hx => by
      have h := (Finset.mem_filter.mp hx).2
      rw [← componentLaplacian_eq_netLaplacian]
      exact hharm x h.1 h.2)
    (fun x hx => by
      by_cases h0 : psi R x = 0
      · rw [h0]
        ring
      · exfalso
        have h := lt_of_psi_ne_zero hR0 h0
        exact hx (Finset.mem_filter.mpr ⟨(mem_ball0 C _ x).mpr (by linarith [h.2]), h⟩))
    (Finset.filter_subset _ _) hnbS
  have hcond : ∀ x, ∀ y ∈ G.neighborFinset x, Network.unitCond G x y = 1 := by
    intro x y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp [Network.unitCond, hy]
  -- the left side
  have hleft : ∑ x ∈ S.filter (fun x => 3 * R / 4 ≤ enorm' x ∧ enorm' x ≤ 11 * R / 4),
        ∑ y ∈ G.neighborFinset x, (w y - w x) ^ 2
      ≤ ∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
          Network.unitCond G x y * (w x - w y) ^ 2 * psi R x ^ 2 := by
    have e : ∀ x ∈ S.filter (fun x => 3 * R / 4 ≤ enorm' x ∧ enorm' x ≤ 11 * R / 4),
        ∑ y ∈ G.neighborFinset x, (w y - w x) ^ 2
          = ∑ y ∈ G.neighborFinset x,
              Network.unitCond G x y * (w x - w y) ^ 2 * psi R x ^ 2 := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hcond x y hy, psi_eq_one hR0 h.1 h.2]
      ring
    rw [Finset.sum_congr rfl e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
    refine Finset.sum_nonneg fun y hy => ?_
    rw [hcond x y hy]
    positivity
  -- the right side
  have hterm : ∀ x, ∀ y ∈ G.neighborFinset x,
      Network.unitCond G x y * (w x ^ 2 + w y ^ 2) * (psi R x - psi R y) ^ 2
        ≤ 16 / R ^ 2 * g x + 16 / R ^ 2 * g y := by
    intro x y hy
    rw [hcond x y hy, one_mul]
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases heq : psi R x = psi R y
    · rw [heq, sub_self]
      have h1 := hg0 x
      have h2 := hg0 y
      have h3 : (0 : ℝ) ≤ 16 / R ^ 2 := by positivity
      have h4 := mul_nonneg h3 h1
      have h5 := mul_nonneg h3 h2
      nlinarith
    · have hxy := abs_le.mp (enorm_adj hy)
      have hfar : R / 4 ≤ enorm' x ∧ R / 4 ≤ enorm' y := by
        by_cases hx0 : psi R x = 0
        · have hy0 : psi R y ≠ 0 := fun h => heq (hx0.trans h.symm)
          have h := lt_of_psi_ne_zero hR0 hy0
          exact ⟨by linarith [h.1, hxy.2], by linarith [h.1]⟩
        · have h := lt_of_psi_ne_zero hR0 hx0
          exact ⟨by linarith [h.1], by linarith [h.1, hxy.1]⟩
      have h1 := hg x hfar.1
      have h2 := hg y hfar.2
      have h3 : (psi R x - psi R y) ^ 2 ≤ 16 / R ^ 2 := by
        have h4 := psi_lip hR0 hy
        have h5 : (16 : ℝ) / R ^ 2 = (4 / R) ^ 2 := by
          rw [div_pow]
          norm_num
        rw [h5, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [← mul_add, mul_comm (16 / R ^ 2)]
      exact mul_le_mul (add_le_add h1 h2) h3 (sq_nonneg _) (add_nonneg (hg0 x) (hg0 y))
  have hright : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
        Network.unitCond G x y * (w x ^ 2 + w y ^ 2) * (psi R x - psi R y) ^ 2
      ≤ 64 * d / R ^ 2 * ∑ x ∈ S', g x := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum (hterm x)).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSS' : S ⊆ S' := by
      intro x hx
      rw [hS, mem_ball0] at hx
      rw [hS', mem_ball0]
      linarith
    have h1 : ∑ x ∈ S, ∑ _y ∈ G.neighborFinset x, g x ≤ 2 * d * ∑ x ∈ S', g x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun x _ _ => hg0 x) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_nbr C x) (hg0 x)
    have h2 : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, g y ≤ 2 * d * ∑ x ∈ S', g x := by
      refine sum_nbr_le C S S' g hg0 fun x hx y hxy => ?_
      rw [hS, mem_ball0] at hx
      rw [hS', mem_ball0]
      have := (abs_le.mp (enorm_adj hxy)).2
      linarith
    have h3 : (0 : ℝ) ≤ 16 / R ^ 2 := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 h3)
      (mul_le_mul_of_nonneg_left h2 h3)).trans (le_of_eq ?_)
    ring
  refine hleft.trans (hmain.trans ((mul_le_mul_of_nonneg_left hright (by norm_num)).trans
    (le_of_eq ?_)))
  ring

/-! ### The identity -/

/-- The pairing of the source with a harmonic function, written over the edges along which the
cutoff changes. -/
theorem pairing_eq (C : OpenComponent ω) (f u q η : C → ℝ) (S : Finset C)
    (hu : ∀ x, -componentLaplacian C u x = f x) (hq : ∀ x, componentLaplacian C q x = 0)
    (hS : ∀ x, η x ≠ 0 → x ∈ S ∧ ∀ y, (componentGraph C).Adj x y → y ∈ S)
    (hf : ∀ x, f x ≠ 0 → x ∈ S ∧ η x = 1) (T : Finset C) (hfT : ∀ x, f x ≠ 0 → x ∈ T) :
    ∑ x ∈ T, f x * q x
      = (∑ a ∈ (S ×ˢ S).filter (fun a => (componentGraph C).Adj a.1 a.2),
          (η a.2 - η a.1) * (q a.1 * (u a.2 - u a.1) - u a.1 * (q a.2 - q a.1))) / 2 := by
  set P := (S ×ˢ S).filter (fun a => (componentGraph C).Adj a.1 a.2) with hP
  -- sums over `P` of a multiple of the cutoff
  have hsum : ∀ F : C → C → ℝ, ∑ a ∈ P, η a.1 * F a.1 a.2
      = ∑ x ∈ S, η x * ∑ y ∈ (componentGraph C).neighborFinset x, F x y := by
    intro F
    rw [hP, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : η x = 0
    · simp [h0]
    · rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨(hS x h0).2 y h, h⟩⟩
  have hswap : ∀ F : C × C → ℝ, ∑ a ∈ P, F a.swap = ∑ a ∈ P, F a := by
    intro F
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun a _ => Prod.swap_swap a)
      (fun a _ => Prod.swap_swap a) (fun a _ => rfl)
    · intro a ha
      rw [hP, Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨ha.1.2, ha.1.1⟩, ha.2.symm⟩
    · intro a ha
      rw [hP, Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨ha.1.2, ha.1.1⟩, ha.2.symm⟩
  have h1 : ∑ a ∈ P, η a.1 * (q a.1 * (u a.2 - u a.1)) = -∑ x ∈ T, f x * q x := by
    rw [hsum fun x y => q x * (u y - u x)]
    have e : ∀ x ∈ S, η x * ∑ y ∈ (componentGraph C).neighborFinset x, q x * (u y - u x)
        = -(f x * q x * η x) := by
      intro x _
      rw [← Finset.mul_sum]
      have h := hu x
      unfold componentLaplacian at h
      rw [← h]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
    congr 1
    have e2 : ∑ x ∈ S, f x * q x * η x = ∑ x ∈ S, f x * q x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : f x = 0
      · simp [h0]
      · rw [(hf x h0).2, mul_one]
    rw [e2]
    have e3 : ∀ A B : Finset C, (∀ x, f x ≠ 0 → x ∈ B) →
        ∑ x ∈ A, f x * q x = ∑ x ∈ A ∩ B, f x * q x := by
      intro A B hB
      refine (Finset.sum_subset Finset.inter_subset_left fun x hx hn => ?_).symm
      by_cases h0 : f x = 0
      · simp [h0]
      · exact absurd (Finset.mem_inter.mpr ⟨hx, hB x h0⟩) hn
    rw [e3 S T hfT, e3 T S fun x h => (hf x h).1, Finset.inter_comm]
  have h2 : ∑ a ∈ P, η a.1 * (u a.1 * (q a.2 - q a.1)) = 0 := by
    rw [hsum fun x y => u x * (q y - q x)]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h := hq x
    unfold componentLaplacian at h
    rw [← Finset.mul_sum, h, mul_zero, mul_zero]
  set F : C × C → ℝ := fun a => q a.1 * u a.2 - u a.1 * q a.2 with hF
  have h3 : ∑ a ∈ P, η a.1 * F a = -∑ x ∈ T, f x * q x := by
    have e : ∀ a ∈ P, η a.1 * F a
        = η a.1 * (q a.1 * (u a.2 - u a.1)) - η a.1 * (u a.1 * (q a.2 - q a.1)) := by
      intro a _
      simp only [hF]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have h4 : ∑ a ∈ P, η a.2 * F a = ∑ x ∈ T, f x * q x := by
    have h := hswap fun a => η a.1 * F a
    rw [h3] at h
    have e : ∀ a ∈ P, η a.swap.1 * F a.swap = -(η a.2 * F a) := by
      intro a _
      simp only [hF, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, neg_inj] at h
    exact h
  have e : ∀ a ∈ P, (η a.2 - η a.1) * (q a.1 * (u a.2 - u a.1) - u a.1 * (q a.2 - q a.1))
      = η a.2 * F a - η a.1 * F a := by
    intro a _
    simp only [hF]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h3, h4]
  ring

/-! ### The estimate at one scale -/

/-- Cauchy-Schwarz for a sum over the edges which leave the points of `A`. -/
theorem sum_edges_cs (C : OpenComponent ω) (A : Finset C) (F G : C → C → ℝ) :
    ∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x, |F x y| * |G x y|
      ≤ Real.sqrt (∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x, F x y ^ 2) *
        Real.sqrt (∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x, G x y ^ 2) := by
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have h := Real.sum_mul_le_sqrt_mul_sqrt
    (A.sigma fun x => (componentGraph C).neighborFinset x)
    (fun a => |F a.1 a.2|) (fun a => |G a.1 a.2|)
  simpa only [sq_abs] using h

theorem abs_pairing_le (C : OpenComponent ω) (f u q : C → ℝ)
    (hu : ∀ x, -componentLaplacian C u x = f x) (hq : ∀ x, componentLaplacian C q x = 0)
    (T : Finset C) (hfT : ∀ x, f x ≠ 0 → x ∈ T) (R a Q s : ℝ) (hR : 4 ≤ R)
    (hf : ∀ x, f x ≠ 0 → enorm' x < R / 4) (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hs : 0 ≤ s)
    (hua : ∀ x : C, R / 4 ≤ enorm' x → |u x| ≤ a)
    (hqQ : ∑ x ∈ componentEuclideanBall C 0 (5 * R), q x ^ 2 ≤ Q ^ 2)
    (hcard : ((componentEuclideanBall C 0 (5 * R)).card : ℝ) ≤ s ^ 2) :
    |∑ x ∈ T, f x * q x| ≤ 16 * Real.sqrt (2 * d) * Real.sqrt d * Q * s * a / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  set S := componentEuclideanBall C 0 (4 * R) with hS
  set S' := componentEuclideanBall C 0 (5 * R) with hS'
  set A := S.filter (fun x => 3 * R / 4 ≤ enorm' x ∧ enorm' x ≤ 11 * R / 4) with hA
  have hSS' : S ⊆ S' := by
    intro x hx
    rw [hS, mem_ball0] at hx
    rw [hS', mem_ball0]
    linarith
  have hAS' : A ⊆ S' := (Finset.filter_subset _ _).trans hSS'
  set η : C → ℝ := eta R with hη
  have hη0 : ∀ x : C, 2 * R ≤ enorm' x → η x = 0 := by
    intro x hx
    refine clamp_of_nonpos ?_
    have : 2 ≤ enorm' x / R := by
      rw [le_div_iff₀ hR0]
      exact hx
    linarith
  have hη1 : ∀ x : C, enorm' x ≤ R → η x = 1 := by
    intro x hx
    refine clamp_of_one_le ?_
    have : enorm' x / R ≤ 1 := (div_le_one hR0).mpr hx
    linarith
  have hid := pairing_eq C f u q η S hu hq
    (fun x hx => by
      have h : enorm' x < 2 * R := not_le.mp fun h => hx (hη0 x h)
      refine ⟨(mem_ball0 C _ x).mpr (by linarith), fun y hxy => (mem_ball0 C _ y).mpr ?_⟩
      have := (abs_le.mp (enorm_adj hxy)).2
      linarith)
    (fun x hx => by
      have h := hf x hx
      exact ⟨(mem_ball0 C _ x).mpr (by linarith), hη1 x (by linarith)⟩)
    T hfT
  -- only the edges which start in the annulus contribute
  set W : C → C → ℝ := fun x y =>
    (η y - η x) * (q x * (u y - u x) - u x * (q y - q x)) with hW
  have hbound : |∑ a ∈ (S ×ˢ S).filter (fun a => (componentGraph C).Adj a.1 a.2), W a.1 a.2|
      ≤ (1 / R) * ∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x,
          (|q x| * |u y - u x| + |u x| * |q y - q x|) := by
    set V : C → C → ℝ := fun x y => |q x| * |u y - u x| + |u x| * |q y - q x| with hV
    have hV0 : ∀ x y, 0 ≤ V x y := fun x y => by positivity
    have hpt : ∀ x y, (componentGraph C).Adj x y →
        |W x y| ≤ if x ∈ A then (1 / R) * V x y else 0 := by
      intro x y hxy
      have hxy' := abs_le.mp (enorm_adj hxy)
      by_cases heq : η y = η x
      · have : W x y = 0 := by simp [hW, heq]
        rw [this, abs_zero]
        split_ifs
        · exact mul_nonneg (by positivity) (hV0 x y)
        · exact le_rfl
      · have hxA : x ∈ A := by
          have h1 : R - 1 ≤ enorm' x := by
            by_contra hc
            have hc' := not_le.mp hc
            exact heq ((hη1 y (by linarith [hxy'.2])).trans (hη1 x (by linarith)).symm)
          have h2 : enorm' x ≤ 2 * R + 1 := by
            by_contra hc
            have hc' := not_le.mp hc
            exact heq ((hη0 y (by linarith [hxy'.1])).trans (hη0 x (by linarith)).symm)
          rw [hA, Finset.mem_filter, hS, mem_ball0]
          exact ⟨by linarith, by linarith, by linarith⟩
        rw [if_pos hxA]
        simp only [hW, abs_mul]
        refine mul_le_mul (eta_lip hR0 hxy) ?_ (abs_nonneg _) (by positivity)
        simp only [hV]
        rw [← abs_mul, ← abs_mul]
        exact abs_sub _ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b hb => hpt b.1 b.2 (Finset.mem_filter.mp hb).2).trans ?_
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    have hAS : A ⊆ S := Finset.filter_subset _ _
    rw [← Finset.sum_subset hAS fun x _ hx => Finset.sum_eq_zero fun y _ => by
      simp only [if_neg hx, ite_self]]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hsub : S.filter (fun y => (componentGraph C).Adj x y)
        ⊆ (componentGraph C).neighborFinset x := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hy).2
    refine le_trans (Finset.sum_le_sum fun y _ => (if_pos hx).le) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      mul_nonneg (by positivity) (hV0 x y)
  -- the four sums
  have hEu : ∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x) ^ 2
      ≤ 256 * d / R ^ 2 * (s * a) ^ 2 := by
    have h := energy_le C u (fun x => if R / 4 ≤ enorm' x then u x ^ 2 else 0) R hR
      (fun x hx _ => by
        have h0 : f x = 0 := by
          by_contra h0
          linarith [hf x h0]
        have := hu x
        linarith)
      (fun x => by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
      (fun x hx => by rw [if_pos hx])
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : ∀ x ∈ S', (if R / 4 ≤ enorm' x then u x ^ 2 else 0) ≤ a ^ 2 := by
      intro x _
      split_ifs with hx
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hua x hx) 2
      · exact sq_nonneg _
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hEq : ∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x, (q y - q x) ^ 2
      ≤ 256 * d / R ^ 2 * Q ^ 2 := by
    have h := energy_le C q (fun x => q x ^ 2) R hR (fun x _ _ => hq x)
      (fun x => sq_nonneg _) (fun x _ => le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_left hqQ (by positivity))
  have hSq : ∑ x ∈ A, ∑ _y ∈ (componentGraph C).neighborFinset x, q x ^ 2
      ≤ 2 * d * Q ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hAS' fun x _ _ => sq_nonneg (q x)).trans hqQ)
      (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_nbr C x) (sq_nonneg _)
  have hSu : ∑ x ∈ A, ∑ _y ∈ (componentGraph C).neighborFinset x, u x ^ 2
      ≤ 2 * d * (s * a) ^ 2 := by
    have h1 : ∀ x ∈ A, ∑ _y ∈ (componentGraph C).neighborFinset x, u x ^ 2
        ≤ 2 * d * a ^ 2 := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2.1
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul (card_nbr C x) ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hua x (by linarith)) 2
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, mul_pow]
    have h2 : (A.card : ℝ) ≤ s ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hAS')).trans hcard
    calc (A.card : ℝ) * (2 * d * a ^ 2) ≤ s ^ 2 * (2 * d * a ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * d * (s ^ 2 * a ^ 2) := by ring
  -- Cauchy-Schwarz
  have hroot : ∀ {X Y : ℝ}, 0 ≤ Y → X ≤ 2 * d * Y ^ 2 →
      Real.sqrt X ≤ Real.sqrt (2 * d) * Y := by
    intro X Y hY h
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hY]
  have hroot' : ∀ {X Y : ℝ}, 0 ≤ Y → X ≤ 256 * d / R ^ 2 * Y ^ 2 →
      Real.sqrt X ≤ 16 * Real.sqrt d * Y / R := by
    intro X Y hY h
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    have e : 256 * d / R ^ 2 * Y ^ 2 = (d : ℝ) * (16 * Y / R) ^ 2 := by ring
    rw [e, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    ring
  have hsa : 0 ≤ s * a := mul_nonneg hs ha
  have hT1 := (sum_edges_cs C A (fun x _ => q x) (fun x y => u y - u x)).trans
    (mul_le_mul (hroot hQ hSq) (hroot' hsa hEu) (Real.sqrt_nonneg _) (by positivity))
  have hT2 := (sum_edges_cs C A (fun x _ => u x) (fun x y => q y - q x)).trans
    (mul_le_mul (hroot hsa hSu) (hroot' hQ hEq) (Real.sqrt_nonneg _) (by positivity))
  have htot : ∑ x ∈ A, ∑ y ∈ (componentGraph C).neighborFinset x,
        (|q x| * |u y - u x| + |u x| * |q y - q x|)
      ≤ 32 * Real.sqrt (2 * d) * Real.sqrt d * Q * s * a / R := by
    simp only [Finset.sum_add_distrib]
    refine (add_le_add hT1 hT2).trans (le_of_eq ?_)
    ring
  rw [hid, abs_div, abs_two]
  refine (div_le_div_of_nonneg_right
    (hbound.trans (mul_le_mul_of_nonneg_left htot (by positivity))) (by norm_num)).trans
    (le_of_eq ?_)
  ring

/-- The sum of `q²` over the ball of radius `5R`, from the growth bound at integer radii. -/
theorem sq_ball_le (C : OpenComponent ω) (q : C → ℝ) (k : ℕ) (M : ℝ)
    (hM : ∀ n : ℕ, ∑ x ∈ componentEuclideanBall C 0 (n + 1), q x ^ 2 ≤
      M * ((n : ℝ) + 1) ^ (2 * k + d))
    (R : ℝ) (hR : 4 ≤ R) :
    ∑ x ∈ componentEuclideanBall C 0 (5 * R), q x ^ 2
      ≤ (Real.sqrt (max M 0 * 7 ^ (2 * k + d)) * R ^ k * Real.sqrt (R ^ d)) ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  have hm1 : 5 * R ≤ (⌈5 * R⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈5 * R⌉₊ : ℝ) < 5 * R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsub : componentEuclideanBall C 0 (5 * R)
      ⊆ componentEuclideanBall C 0 ((⌈5 * R⌉₊ : ℝ) + 1) := by
    intro x hx
    rw [mem_ball0] at hx ⊢
    linarith
  have h7 : (⌈5 * R⌉₊ : ℝ) + 1 ≤ 7 * R := by linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
  refine (hM _).trans ?_
  have e : (Real.sqrt (max M 0 * 7 ^ (2 * k + d)) * R ^ k * Real.sqrt (R ^ d)) ^ 2
      = max M 0 * (7 * R) ^ (2 * k + d) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hM0 (pow_nonneg (by norm_num) _)),
      Real.sq_sqrt (pow_nonneg hR0 _), mul_pow]
    ring
  rw [e]
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) h7 _)
    (by positivity) hM0

/-! ### The limit -/

theorem finsum_eq_zero_of_decay (hd : 3 ≤ d) (C : OpenComponent ω) (hreg : RegularAtOrigin C)
    (k : ℕ) (f u : C → ℝ) (hfin : (Function.support f).Finite) (hpot : IsPotential C f u)
    (hdec : Tendsto (fun x : C => enorm' x ^ (d - 2 + k) * u x) cofinite (𝓝 0))
    (q : C → ℝ) (hq : q ∈ harmonicGrowthSpace C k) : (∑ᶠ x, f x * q x) = 0 := by
  obtain ⟨X, δ, _, _, K, hX, hδ, -, -, hK, -, hall⟩ := hreg
  have hqh : ∀ x, componentLaplacian C q x = 0 := ((mem_harmonicGrowthSpace_iff C k q).mp hq).1
  obtain ⟨M, hM⟩ := GrowthSpaceBoundProof.sum_bound C k X δ (K k) hX hδ (hK k) (hall k) q hq
  obtain ⟨T, hT⟩ : ∃ T : Finset C, T = hfin.toFinset := ⟨_, rfl⟩
  have hfT : ∀ x, f x ≠ 0 → x ∈ T := fun x hx => by
    rw [hT]
    exact hfin.mem_toFinset.mpr hx
  have hfinsum : (∑ᶠ x, f x * q x) = ∑ x ∈ T, f x * q x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [hT, Set.Finite.coe_toFinset]
    exact left_ne_zero_of_mul hx
  rw [hfinsum]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = d - 2 + k := ⟨_, rfl⟩
  rw [← hn] at hdec
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = Real.sqrt (M' * 7 ^ (2 * k + d)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = Real.sqrt (25 ^ d) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 16 * Real.sqrt (2 * d) * Real.sqrt d * c₁ * c₂ * 4 ^ n :=
    ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := hc₁ ▸ Real.sqrt_nonneg _
  have hc₂0 : 0 ≤ c₂ := hc₂ ▸ Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have key : ∀ ε : ℝ, 0 < ε → |∑ x ∈ T, f x * q x| ≤ B * ε := by
    intro ε hε
    have hev : ∀ᶠ x : C in cofinite, |enorm' x ^ n * u x| < ε := by
      have := Metric.tendsto_nhds.mp hdec ε hε
      simpa only [Real.dist_eq, sub_zero] using this
    rw [eventually_cofinite] at hev
    have hnn : ∀ x : C, 0 ≤ enorm' x := fun x => norm_nonneg _
    obtain ⟨R₀, hR₀⟩ : ∃ r : ℝ, r = ∑ x ∈ hev.toFinset, enorm' x := ⟨_, rfl⟩
    obtain ⟨R₁, hR₁⟩ : ∃ r : ℝ, r = ∑ x ∈ T, enorm' x := ⟨_, rfl⟩
    have hR₀0 : 0 ≤ R₀ := hR₀ ▸ Finset.sum_nonneg fun x _ => hnn x
    have hR₁0 : 0 ≤ R₁ := hR₁ ▸ Finset.sum_nonneg fun x _ => hnn x
    obtain ⟨R, hRdef⟩ : ∃ r : ℝ, r = 4 * R₀ + 4 * R₁ + 8 := ⟨_, rfl⟩
    have hR : 4 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ε * 4 ^ n / R ^ n := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (R ^ d) := ⟨_, rfl⟩
    have ha : 0 ≤ a := by
      rw [hadef]
      positivity
    have hs : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
    have hs2 : s ^ 2 = R ^ d := by
      rw [hsdef]
      exact Real.sq_sqrt (pow_nonneg hR0.le _)
    have hfR : ∀ x, f x ≠ 0 → enorm' x < R / 4 := by
      intro x hx
      have h1 : enorm' x ≤ R₁ := hR₁ ▸
        Finset.single_le_sum (f := fun y : C => enorm' y) (fun y _ => hnn y) (hfT x hx)
      linarith
    have hua : ∀ x : C, R / 4 ≤ enorm' x → |u x| ≤ a := by
      intro x hx
      have hsmall : |enorm' x ^ n * u x| < ε := by
        by_contra hc
        have h1 : enorm' x ≤ R₀ := hR₀ ▸
          Finset.single_le_sum (f := fun y : C => enorm' y) (fun y _ => hnn y)
            (hev.mem_toFinset.mpr hc)
        linarith
      have h4 : (R / 4) ^ n ≤ enorm' x ^ n := pow_le_pow_left₀ (by positivity) hx n
      have h5 : (R / 4) ^ n * |u x| ≤ ε := by
        refine (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (hnn x) n)] at hsmall
        exact hsmall.le
      rw [hadef, le_div_iff₀ (pow_pos hR0 n)]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
      linarith
    have hqQ : ∑ x ∈ componentEuclideanBall C 0 (5 * R), q x ^ 2 ≤ (c₁ * R ^ k * s) ^ 2 := by
      rw [hc₁, hsdef, hM']
      exact sq_ball_le C q k M hM R hR
    have hcard : ((componentEuclideanBall C 0 (5 * R)).card : ℝ) ≤ (c₂ * s) ^ 2 := by
      refine (card_ball C (5 * R) (by linarith)).trans (le_of_eq ?_)
      rw [mul_pow c₂ s, hs2, hc₂, Real.sq_sqrt (by positivity), ← mul_pow (25 : ℝ)]
      congr 1
      ring
    have hmain := abs_pairing_le C f u q hpot.1 hqh T hfT R a (c₁ * R ^ k * s) (c₂ * s) hR
      hfR ha (by positivity) (by positivity) hua hqQ hcard
    refine hmain.trans (le_of_eq ?_)
    have hpow : R ^ k * s ^ 2 = R ^ 2 * R ^ n := by
      rw [hs2, ← pow_add, ← pow_add]
      congr 1
      omega
    have e : 16 * Real.sqrt (2 * d) * Real.sqrt d * (c₁ * R ^ k * s) * (c₂ * s) * a / R ^ 2
        = 16 * Real.sqrt (2 * d) * Real.sqrt d * c₁ * c₂ * (R ^ k * s ^ 2) * a / R ^ 2 := by
      ring
    rw [e, hpow, hadef, hB]
    have hRn : R ^ n ≠ 0 := (pow_pos hR0 n).ne'
    have hR2 : R ^ 2 ≠ 0 := (pow_pos hR0 2).ne'
    field_simp
  by_contra hne
  have hpos : 0 < |∑ x ∈ T, f x * q x| := abs_pos.mpr hne
  have h := key (|∑ x ∈ T, f x * q x| / (B + 1)) (div_pos hpos (by linarith))
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)] at h
  nlinarith

end OrthogonalOfSmallProof

/-! ### The piece -/

theorem orthogonalOfSmall_holds (d : ℕ) (hd : 3 ≤ d) : OrthogonalOfSmall d :=
  fun _ h hreg k f u hfin hpot hdec q hq =>
    OrthogonalOfSmallProof.finsum_eq_zero_of_decay hd (uniqueInfiniteComponent h) hreg k f u
      hfin hpot hdec q hq

end RigidityDecay

#print axioms RigidityDecay.orthogonalOfSmall_holds
