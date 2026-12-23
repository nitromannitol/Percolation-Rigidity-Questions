/- Small facts used by the estimates at one scale: lattice points of the annuli are finitely many,
`normK` over an annulus is a finite sum, and the radius is 1-Lipschitz. -/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Topology Classical

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} {K : OpenComponent ω}

/-! ## Finiteness -/

lemma abs_coord_le_norm (z : Rd d) (i : Fin d) : |z i| ≤ ‖z‖ := by
  have h := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at h

lemma finite_vertices_norm_le (B : ℝ) :
    {x : Vertex d | ‖latticeEuclideanEmbedding x‖ ≤ B}.Finite := by
  refine Set.Finite.subset
    (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈B⌉) ⌈B⌉) fun _ => Set.finite_Icc _ _) ?_
  intro x hx i _
  have h1 : |((x i : ℤ) : ℝ)| ≤ B := by
    have := (abs_coord_le_norm (latticeEuclideanEmbedding x) i).trans hx
    exact this
  have h2 : |x i| ≤ ⌈B⌉ := by
    have : ((|x i| : ℤ) : ℝ) ≤ (⌈B⌉ : ℝ) := by
      rw [Int.cast_abs]
      exact h1.trans (Int.le_ceil B)
    exact_mod_cast this
  exact abs_le.1 h2

lemma weightTools_norm_le_radius (L : ℕ) (x : Rd d) : ‖x‖ ≤ radius L x := by
  unfold radius
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma finite_annulus (K : OpenComponent ω) (L R j : ℕ) :
    {x : K | pos x ∈ annulus d L R j}.Finite := by
  have h := (finite_vertices_norm_le (d := d) (2 ^ (j + 1) * R)).preimage
    (f := fun x : K => x.val) Subtype.val_injective.injOn
  refine h.subset fun x hx => ?_
  exact (weightTools_norm_le_radius L (pos x)).trans hx.2

/-- The vertices of `K` in the annulus `A_j`. -/
def annulusSites (K : OpenComponent ω) (L R j : ℕ) : Finset K := (finite_annulus K L R j).toFinset

lemma mem_annulusSites {L R j : ℕ} {x : K} :
    x ∈ annulusSites K L R j ↔ pos x ∈ annulus d L R j := by
  simp [annulusSites]

/-! ## `normK` as a finite sum -/

lemma normK_annulus (L R j : ℕ) (f : K → ℝ) :
    normK (annulus d L R j) f = Real.sqrt (∑ x ∈ annulusSites K L R j, f x ^ 2) := by
  unfold normK
  congr 1
  rw [tsum_eq_sum (s := annulusSites K L R j)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    exact Set.indicator_of_mem (s := {x : K | pos x ∈ annulus d L R j})
      (mem_annulusSites.1 hx) _
  · intro x hx
    exact Set.indicator_of_notMem (s := {x : K | pos x ∈ annulus d L R j})
      (fun h => hx (mem_annulusSites.2 h)) _

lemma normK_nonneg (A : Set (Rd d)) (f : K → ℝ) : 0 ≤ normK A f := Real.sqrt_nonneg _

/-- The triangle inequality for a finite `ℓ²` sum. -/
lemma sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    Real.sqrt (∑ x ∈ s, (a x + b x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, a x ^ 2) + Real.sqrt (∑ x ∈ s, b x ^ 2) := by
  have key : ∀ f : α → ℝ, Real.sqrt (∑ x ∈ s, f x ^ 2) =
      ‖(WithLp.toLp 2 (fun x : s => f x) : EuclideanSpace ℝ s)‖ := by
    intro f
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_coe_sort s (fun x => f x ^ 2)]
    exact Finset.sum_congr rfl fun x _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [key, key, key]
  exact norm_add_le (WithLp.toLp 2 (fun x : s => a x)) (WithLp.toLp 2 (fun x : s => b x))

/-! ## The radius and neighbours -/

lemma abs_radius_sub_le (L : ℕ) (x y : Rd d) : |radius L x - radius L y| ≤ ‖x - y‖ := by
  unfold radius
  set l : ℝ := (L : ℝ) with hl
  set a := ‖x‖
  set b := ‖y‖
  have hab : |a - b| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  refine le_trans ?_ hab
  have hA : 0 ≤ l ^ 2 + a ^ 2 := by positivity
  have hB : 0 ≤ l ^ 2 + b ^ 2 := by positivity
  have hcs : l ^ 2 + a * b ≤ Real.sqrt (l ^ 2 + a ^ 2) * Real.sqrt (l ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg (a - b))]
  refine abs_le_abs_of_sq ?_
  rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, sub_sq]
  nlinarith
where
  abs_le_abs_of_sq {u v : ℝ} (h : u ^ 2 ≤ v ^ 2) : |u| ≤ |v| := sq_le_sq.1 h

lemma norm_pos_sub_le_of_adj {x y : K} (h : (componentGraph K).Adj x y) :
    ‖pos x - pos y‖ ≤ 1 := by
  have h' : (openGraph ω).Adj x.val y.val := (K.toSimpleGraph_adj x.property y.property).1 h
  obtain ⟨⟨i, hi⟩, -⟩ := h'
  have hunit : ∀ a b : Vertex d, b = a + unit i →
      latticeEuclideanEmbedding b - latticeEuclideanEmbedding a =
        EuclideanSpace.single i (1 : ℝ) := by
    intro a b hab
    ext j
    change ((b j : ℤ) : ℝ) - ((a j : ℤ) : ℝ) = (EuclideanSpace.single i (1 : ℝ) : Rd d) j
    rw [hab, PiLp.single_apply]
    simp only [unit, Pi.add_apply, Pi.single_apply, Int.cast_add]
    split_ifs <;> simp
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : Rd d)‖ ≤ 1 := by simp
  unfold pos
  rcases hi with hi | hi
  · rw [norm_sub_rev, hunit _ _ hi]
    exact hn
  · rw [hunit _ _ hi]
    exact hn

/-! ## The scales -/

lemma tau_pow_eight (R : ℕ) : tau R ^ 8 = R := by
  unfold tau
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma tau_nonneg (R : ℕ) : 0 ≤ tau R := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma le_tau {T : ℝ} (_hT : 0 ≤ T) {R : ℕ} (h : T ^ 8 ≤ (R : ℝ)) : T ≤ tau R := by
  rw [← tau_pow_eight R] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (tau_nonneg R) h

lemma scale_mul_tau {R : ℕ} (h : 0 < tau R) : scale R * tau R = R := by
  unfold scale
  exact div_mul_cancel₀ _ h.ne'

end RigidityAllD
