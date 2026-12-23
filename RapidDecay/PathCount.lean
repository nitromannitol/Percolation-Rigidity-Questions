/-
`PathCount`: a path of nonzero gradient which leaves the ball of radius `R` has at
least `R / (8T)` steep bonds inside that ball.
-/
import RapidDecay.CoverCount
import RapidDecay.PathInfinite

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- The scale is eventually large, and small against the radius. -/
theorem scaleT_large (A M : ℝ) (hA : 0 < A) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → M ≤ scaleT A R ∧ 8 * scaleT A R ≤ R := by
  have hL : Tendsto (fun R : ℝ => Real.log (2 + R)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
  have hT : ∀ᶠ R : ℝ in atTop, M ≤ scaleT A R :=
    ((tendsto_rpow_atTop hA).comp hL).eventually_ge_atTop M
  have hsmall : ∀ᶠ R : ℝ in atTop, 8 * scaleT A R ≤ R := by
    have h := (isLittleO_log_rpow_rpow_atTop A one_pos).bound (show (0 : ℝ) < 1 / 16 by norm_num)
    have h' := (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).eventually h
    filter_upwards [h', eventually_ge_atTop (2 : ℝ)] with R hR hR2
    simp only [id_eq, Real.rpow_one, Real.norm_eq_abs] at hR
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 + R by linarith)] at hR
    have := (le_abs_self _).trans hR
    unfold scaleT
    linarith
  exact eventually_atTop.mp (hT.and hsmall)

/-- The two ends of a bond of the component. -/
theorem vdist_step {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (x y : C)
    (h : (componentGraph C).Adj x y) :
    vdist x.val y.val = 1 ∧
      ∃ i : Fin d, y.val = x.val + Pi.single i 1 ∨ x.val = y.val + Pi.single i 1 := by
  have hopen : (openGraph ω).Adj x.val y.val := h
  have hl1 : latticeL1Dist x.val y.val = 1 :=
    lattice_adj_iff_l1Dist.mp (openGraph_le ω hopen)
  unfold latticeL1Dist at hl1
  obtain ⟨i, hi⟩ : ∃ i, x.val i - y.val i ≠ 0 := by
    by_contra! hcon
    simp [hcon] at hl1
  have hsplit := Finset.sum_erase_add Finset.univ (fun j => |x.val j - y.val j|)
    (Finset.mem_univ i)
  have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x.val j - y.val j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hipos : 0 < |x.val i - y.val i| := abs_pos.mpr hi
  have hi1 : |x.val i - y.val i| = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase i, |x.val j - y.val j| = 0 := by omega
  have hoff : ∀ j, j ≠ i → x.val j = y.val j := by
    intro j hj
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hrest j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  have hstep : y.val = x.val + Pi.single i 1 ∨ x.val = y.val + Pi.single i 1 := by
    rcases (abs_eq (zero_le_one' ℤ)).mp hi1 with h1 | h1
    · right
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hj, hoff j hj]
    · left
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hj, hoff j hj]
  refine ⟨?_, i, hstep⟩
  unfold vdist
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Finset.sum_eq_single i]
  · have h2 : ((x.val i : ℝ) - (y.val i : ℝ)) ^ 2 = 1 := by
      have : (x.val i - y.val i) ^ 2 = 1 := by rw [← sq_abs, hi1, one_pow]
      exact_mod_cast this
    simpa [latticeEuclideanEmbedding] using h2
  · intro j _ hj
    simp [latticeEuclideanEmbedding, hoff j hj]
  · simp

theorem vdist_comm' {d : ℕ} (x y : Vertex d) : vdist x y = vdist y x := dist_comm _ _

theorem vdist_triangle' {d : ℕ} (x y z : Vertex d) : vdist x z ≤ vdist x y + vdist y z :=
  dist_triangle _ _ _

/-- A simple path leaves every ball. -/
theorem exists_far {d : ℕ} (γ : ℕ → Vertex d) (hγ : Function.Injective γ) (z : Vertex d)
    (r : ℝ) (a : ℕ) : ∃ i, a < i ∧ r ≤ vdist (γ i) z := by
  by_contra! hcon
  have hfin : (γ '' Set.Ioi a).Finite := by
    refine (finite_latticeEuclideanBall z r).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hcon i hi
  exact Set.Ioi_infinite a (hfin.of_finite_image hγ.injOn)

/-- The path is cut at the successive exits from balls of radius `T`; at least `R / (8T)` of these
pieces are completed inside the ball of radius `R`. -/
theorem exists_pieces {d : ℕ} (γ : ℕ → Vertex d) (hγ : Function.Injective γ)
    (hstep : ∀ i, vdist (γ i) (γ (i + 1)) ≤ 1) (T R : ℝ) (hT : 1 ≤ T) (hR : 8 * T ≤ R)
    (h0 : vdist (γ 0) 0 < R / 2) :
    ∃ J : ℕ, R / (8 * T) ≤ J ∧ ∃ n : ℕ → ℕ, n 0 = 0 ∧ ∀ k < J,
      n k < n (k + 1) ∧ T ≤ vdist (γ (n k)) (γ (n (k + 1))) ∧
        ∀ i, n k ≤ i → i ≤ n (k + 1) →
          vdist (γ i) (γ (n k)) < T + 1 ∧ vdist (γ i) 0 < R := by
  -- the first exit from the ball of radius `R`
  have hexit : ∃ i, R ≤ vdist (γ i) 0 := by
    obtain ⟨i, _, hi⟩ := exists_far γ hγ 0 R 0
    exact ⟨i, hi⟩
  set N := Nat.find hexit with hN
  have hNfar : R ≤ vdist (γ N) 0 := Nat.find_spec hexit
  have hNin : ∀ i < N, vdist (γ i) 0 < R := fun i hi => not_le.mp (Nat.find_min hexit hi)
  -- the successive exit times
  have hfar : ∀ a, ∃ i, a < i ∧ T ≤ vdist (γ i) (γ a) := fun a => exists_far γ hγ (γ a) T a
  let next : ℕ → ℕ := fun a => Nat.find (hfar a)
  let n : ℕ → ℕ := fun k => next^[k] 0
  have hn0 : n 0 = 0 := rfl
  have hnsucc : ∀ k, n (k + 1) = next (n k) := fun k => Function.iterate_succ_apply' next k 0
  have hnext : ∀ a, a < next a ∧ T ≤ vdist (γ (next a)) (γ a) := fun a => Nat.find_spec (hfar a)
  have hmono : StrictMono n :=
    strictMono_nat_of_lt_succ fun k => by rw [hnsucc]; exact (hnext _).1
  have hpiece : ∀ a i, a ≤ i → i ≤ next a → vdist (γ i) (γ a) < T + 1 := by
    intro a i hai hin
    have hbefore : ∀ j, a ≤ j → j < next a → vdist (γ j) (γ a) < T := by
      intro j haj hj
      rcases haj.eq_or_lt with rfl | haj
      · rw [vdist_self']
        linarith
      · exact not_le.mp fun h => Nat.find_min (hfar a) hj ⟨haj, h⟩
    rcases hin.eq_or_lt with h | h
    · have h1 := (hnext a).1
      obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h2 := hbefore j (by omega) (by omega)
      have h3 := vdist_triangle' (γ (j + 1)) (γ j) (γ a)
      rw [vdist_comm' (γ (j + 1)) (γ j)] at h3
      rw [hj]
      linarith [hstep j]
    · linarith [hbefore i hai h]
  -- the number of completed pieces
  have hbig : ∃ k, N ≤ n k := ⟨N, hmono.id_le N⟩
  set M := Nat.find hbig with hM
  have hMspec : N ≤ n M := Nat.find_spec hbig
  have hNpos : 0 < N := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h] at hNfar
    linarith
  have hMpos : 0 < M := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, hn0] at hMspec
    omega
  obtain ⟨J, hJ⟩ : ∃ J, M = J + 1 := ⟨M - 1, by omega⟩
  have hnJ : n J < N := not_le.mp (Nat.find_min hbig (show J < M by omega))
  have hlast : vdist (γ N) (γ (n J)) < T + 1 := by
    refine hpiece (n J) N hnJ.le ?_
    rw [← hnsucc, ← hJ]
    exact hMspec
  have hsum : ∀ k, vdist (γ (n k)) (γ 0) ≤ k * (T + 1) := by
    intro k
    induction k with
    | zero => simp [hn0, vdist_self']
    | succ k ih =>
      have h1 : vdist (γ (n (k + 1))) (γ (n k)) < T + 1 := by
        refine hpiece (n k) _ (hmono.monotone (Nat.le_succ k)) ?_
        rw [hnsucc]
      have h2 := vdist_triangle' (γ (n (k + 1))) (γ (n k)) (γ 0)
      push_cast
      linarith
  have hcount : R / (8 * T) ≤ J := by
    have h1 := vdist_triangle' (γ N) (γ (n J)) (γ 0)
    have h2 := vdist_triangle' (γ N) (γ 0) 0
    have h3 := hsum J
    have h4 : R / 2 < ((J : ℝ) + 1) * (T + 1) := by linarith
    have h5 : R < 4 * T * ((J : ℝ) + 1) := by
      have : ((J : ℝ) + 1) * (T + 1) ≤ ((J : ℝ) + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hJpos : (1 : ℝ) ≤ J := by
      have : (1 : ℝ) < J := by
        by_contra! hcon
        have : 4 * T * ((J : ℝ) + 1) ≤ 4 * T * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      linarith
    rw [div_le_iff₀ (by linarith)]
    have : 4 * T * ((J : ℝ) + 1) ≤ 4 * T * (2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine ⟨J, hcount, n, hn0, fun k hk => ?_⟩
  have hlt : n k < n (k + 1) := hmono (Nat.lt_succ_self k)
  refine ⟨hlt, ?_, fun i hki hik => ⟨?_, ?_⟩⟩
  · rw [vdist_comm', hnsucc]
    exact (hnext _).2
  · exact hpiece (n k) i hki (by rw [← hnsucc]; exact hik)
  · refine hNin i (lt_of_le_of_lt (hik.trans ?_) hnJ)
    exact hmono.monotone (by omega)

/-- Each piece has a steep bond: the plane estimate at its first point, and at most `(6T)^d` bonds
in the piece. -/
theorem exists_steep_bond (d : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ),
      IsHarmonicCoordinates C Φ → ∀ (m : ℕ) (δ κ T : ℝ), T₀ ≤ T →
      ∀ γ : ℕ → C, Function.Injective γ → ∀ a b : ℕ, a ≤ b →
        EstimatesAt C m δ K κ (γ a).val T →
        (∀ i, a ≤ i → i ≤ b → vdist (γ i).val (γ a).val < T + 1) →
        T ≤ vdist (γ a).val (γ b).val →
        ∃ i, a ≤ i ∧ i < b ∧ Steep Φ (T ^ d)⁻¹ (γ i, γ (i + 1)) := by
  have h6 : (0 : ℝ) ≤ 2 * d * 6 ^ d := by positivity
  have h12 : (0 : ℝ) ≤ 12 * K ^ 2 * d ^ 2 := by positivity
  refine ⟨1 + 12 * K ^ 2 * d ^ 2 + 2 * d * 6 ^ d, by linarith, ?_⟩
  intro ω C Φ hΦ m δ κ T hT γ hγ a b hab hest hnear hfar
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h
    have : (γ b).val = (γ a).val := Subsingleton.elim _ _
    rw [this, vdist_self'] at hfar
    linarith
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- the coordinate with the largest step
  obtain ⟨i₀, _, hmax⟩ := Finset.univ.exists_max_image
    (fun i => |((γ b).val i : ℝ) - ((γ a).val i : ℝ)|) Finset.univ_nonempty
  set D := |((γ b).val i₀ : ℝ) - ((γ a).val i₀ : ℝ)| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hTD : T ≤ d * D := by
    refine hfar.trans ?_
    rw [vdist_comm']
    unfold vdist
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have hterm : ∀ i ∈ Finset.univ,
        ‖(latticeEuclideanEmbedding (γ b).val - latticeEuclideanEmbedding (γ a).val) i‖ ^ 2
          ≤ D ^ 2 := by
      intro i hi
      have h := hmax i hi
      have h' : ‖(latticeEuclideanEmbedding (γ b).val - latticeEuclideanEmbedding (γ a).val) i‖
          = |((γ b).val i : ℝ) - ((γ a).val i : ℝ)| := by
        simp [latticeEuclideanEmbedding]
      rw [h']
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  -- the plane estimate
  have hmem : ∀ i, a ≤ i → i ≤ b → γ i ∈ componentEuclideanBall C (γ a).val (T + 2) := by
    intro i hai hib
    rw [mem_componentEuclideanBall]
    have h := hnear i hai hib
    unfold vdist at h
    linarith
  have hplane := hest.plane (Pi.single i₀ 1) (Φ i₀) (hΦ i₀) (T + 2) (by linarith)
    (γ b) (hmem b hab le_rfl) (γ a) (hmem a le_rfl hab)
  have hq : ∑ i : Fin d, |(Pi.single i₀ 1 : Fin d → ℝ) i| = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hslope : ∀ x : C, componentSlope C (Pi.single i₀ 1) x = (x.val i₀ : ℝ) := by
    intro x
    unfold componentSlope
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hq, hslope, hslope, mul_one, ← Real.sqrt_eq_rpow] at hplane
  have herr : K * Real.sqrt (T + 2) ≤ T / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (K * Real.sqrt (T + 2) * (2 * d)) ^ 2 ≤ T ^ 2 := by
      have h2 : (K * Real.sqrt (T + 2) * (2 * d)) ^ 2 = 4 * K ^ 2 * d ^ 2 * (T + 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      have h3 : 4 * K ^ 2 * d ^ 2 * (T + 2) ≤ 4 * K ^ 2 * d ^ 2 * (3 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 12 * K ^ 2 * d ^ 2 ≤ T := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hT0.le
      rw [h2]
      nlinarith
    exact (sq_le_sq₀ (by positivity) hT0.le).mp h1
  have hbig : T / (2 * d) ≤ |Φ i₀ (γ b) - Φ i₀ (γ a)| := by
    have h1 : D ≤ |Φ i₀ (γ b) - Φ i₀ (γ a)| + K * Real.sqrt (T + 2) := by
      have h2 := abs_sub_abs_le_abs_sub (((γ b).val i₀ : ℝ) - ((γ a).val i₀ : ℝ))
        (Φ i₀ (γ b) - Φ i₀ (γ a))
      have h3 : |((γ b).val i₀ : ℝ) - ((γ a).val i₀ : ℝ) - (Φ i₀ (γ b) - Φ i₀ (γ a))|
          ≤ K * Real.sqrt (T + 2) := by
        rw [abs_sub_comm]
        refine le_of_eq_of_le (congrArg _ ?_) hplane
        ring
      linarith
    have h4 : T / d ≤ D := by
      rw [div_le_iff₀ hdR]
      linarith
    have h5 : T / d = T / (2 * d) + T / (2 * d) := by
      field_simp
      ring
    linarith
  -- at most `(6T)^d` bonds
  have hlen : ((b - a : ℕ) : ℝ) ≤ (6 * T) ^ d := by
    have hinj : Function.Injective fun i => (γ i).val := Subtype.val_injective.comp hγ
    have h := cardLeOfVdistLt d (γ a).val (T + 1) (by linarith)
      ((Finset.Ico a b).image fun i => (γ i).val) (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_Ico] at hi
        exact hnear i hi.1 hi.2.le)
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico] at h
    exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  by_contra! hcon
  have hflat : ∀ i ∈ Finset.Ico a b, |Φ i₀ (γ (i + 1)) - Φ i₀ (γ i)| ≤ (T ^ d)⁻¹ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h := hcon i hi.1 hi.2
    unfold Steep at h
    push Not at h
    have h' := h i₀
    rw [abs_sub_comm]
    exact h'.le
  have htel : |Φ i₀ (γ b) - Φ i₀ (γ a)| ≤ 6 ^ d := by
    rw [← Finset.sum_Ico_sub (fun i => Φ i₀ (γ i)) hab]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hflat).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right hlen (inv_nonneg.mpr (pow_nonneg hT0.le d))
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hT0.ne'), mul_one]
  have h1 : T / (2 * d) ≤ 6 ^ d := hbig.trans htel
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- Different steps of a simple path are different bonds. `Q` does not see the orientation. -/
theorem card_le_ncard_bondsWith {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (R : ℝ)
    (Q : C × C → Prop) (hQ : ∀ x y, Q (x, y) → Q (y, x)) (γ : ℕ → C) (hγ : Function.Injective γ)
    (hadj : ∀ n, (componentGraph C).Adj (γ n) (γ (n + 1))) (I : Finset ℕ)
    (hI : ∀ i ∈ I, Q (γ i, γ (i + 1)) ∧ vdist (γ i).val 0 < R ∧ vdist (γ (i + 1)).val 0 < R) :
    I.card ≤ (bondsWith C R Q).ncard := by
  have hfin : (bondsWith C R Q).Finite := by
    refine ((finite_latticeEuclideanBall (0 : Vertex d) R).prod
      (Set.finite_univ (α := Fin d))).subset fun a ha => ⟨?_, Set.mem_univ _⟩
    exact ha.1
  -- the bond of the `i`-th step
  have hbond : ∀ i : ℕ, ∃ a : Vertex d × Fin d,
      (a.1 = (γ i).val ∧ (γ (i + 1)).val = a.1 + Pi.single a.2 1) ∨
      (a.1 = (γ (i + 1)).val ∧ (γ i).val = a.1 + Pi.single a.2 1) := by
    intro i
    obtain ⟨_, j, h | h⟩ := vdist_step C _ _ (hadj i)
    · exact ⟨((γ i).val, j), Or.inl ⟨rfl, h⟩⟩
    · exact ⟨((γ (i + 1)).val, j), Or.inr ⟨rfl, h⟩⟩
  choose g hg using hbond
  have hmem : ∀ i ∈ I, g i ∈ bondsWith C R Q := by
    intro i hi
    obtain ⟨hq, h1, h2⟩ := hI i hi
    rcases hg i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by rwa [ha], (γ i, γ (i + 1)), ha.symm, hb, hq⟩
    · exact ⟨by rwa [ha], (γ (i + 1), γ i), ha.symm, hb, hQ _ _ hq⟩
  have hinj : Set.InjOn g I := by
    intro i _ j _ hij
    have hval : ∀ {k l : ℕ}, (γ k).val = (γ l).val → k = l :=
      fun h => hγ (Subtype.val_injective h)
    rcases hg i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hg j with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      rw [hij] at ha hb
    · exact hval (ha.symm.trans ha')
    · have h1 := hval (ha.symm.trans ha')
      have h2 := hval (hb.trans hb'.symm)
      omega
    · have h1 := hval (ha.symm.trans ha')
      have h2 := hval (hb.trans hb'.symm)
      omega
    · have := hval (ha.symm.trans ha')
      omega
  have h := Set.ncard_le_ncard_of_injOn g (s := (I : Set ℕ)) (fun i hi => hmem i hi) hinj hfin
  rwa [Set.ncard_coe_finset] at h

/-- `PathCount` from `PathInfinite`. The constant is `1/8`. -/
theorem pathCount_of_pathInfinite (d : ℕ) (hpath : PathInfinite d) : PathCount d := by
  intro m A δ K κ hA _ hK _
  refine ⟨1 / 8, by norm_num, fun D => ?_⟩
  obtain ⟨T₀, hT₀, hsteep⟩ := exists_steep_bond d K hK
  obtain ⟨R₁, hscale⟩ := scaleT_large A T₀ hA
  obtain ⟨M, hM⟩ := (D.image fun x => vdist x 0).bddAbove
  refine ⟨max R₁ (2 * M + 1), fun R hR ω C Φ hΦ hest f u hf hu hinf => ?_⟩
  obtain ⟨hTlow, h8T⟩ := hscale R ((le_max_left _ _).trans hR)
  set T := scaleT A R with hTdef
  have hT1 : 1 ≤ T := hT₀.trans hTlow
  have hfsupp : (Function.support f).Finite := by
    refine (D.finite_toSet.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact hf x hx
  obtain ⟨γ, hγ, hsource, hadj⟩ := hpath ω C f u hfsupp hu hinf
  have hvinj : Function.Injective fun i => (γ i).val := Subtype.val_injective.comp hγ
  have h0 : vdist (γ 0).val 0 < R / 2 := by
    have h1 : vdist (γ 0).val 0 ≤ M :=
      hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hf _ hsource)))
    have h2 := (le_max_right R₁ (2 * M + 1)).trans hR
    linarith
  obtain ⟨J, hJ, n, _, hpieces⟩ := exists_pieces (fun i => (γ i).val) hvinj
    (fun i => (vdist_step C _ _ (hadj i).1).1.le) T R hT1 h8T h0
  have hbond : ∀ k : Fin J, ∃ i, n k ≤ i ∧ i < n (k + 1) ∧
      Steep Φ (T ^ d)⁻¹ (γ i, γ (i + 1)) := by
    intro k
    obtain ⟨hlt, hfar, hin⟩ := hpieces k k.2
    have hz := (hin (n k) le_rfl hlt.le).2
    have hR0 : 0 ≤ R := by linarith
    exact hsteep ω C Φ hΦ m δ κ T hTlow γ hγ _ _ hlt.le
      (hest _ (by linarith)) (fun i h1 h2 => (hin i h1 h2).1) hfar
  choose g hg1 hg2 hg3 using hbond
  have hmono : ∀ k l : Fin J, k < l → g k < g l := by
    intro k l hkl
    have h1 : (k : ℕ) + 1 ≤ l := hkl
    have h2 : n (k + 1) ≤ n l := by
      have hstep : ∀ j, (k : ℕ) + 1 ≤ j → j ≤ l → n (k + 1) ≤ n j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j hj ih =>
          intro hjl
          have hjJ : j < J := lt_of_lt_of_le (Nat.lt_succ_self j) (hjl.trans l.2.le)
          exact (ih (by omega)).trans (hpieces j hjJ).1.le
      exact hstep l h1 le_rfl
    exact lt_of_lt_of_le (hg2 k) (h2.trans (hg1 l))
  have hginj : Function.Injective g := StrictMono.injective fun k l h => hmono k l h
  have hcard : (Finset.univ.image g).card = J := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hle := card_le_ncard_bondsWith C R
    (fun e => (componentGraph C).Adj e.1 e.2 ∧ u e.1 ≠ u e.2 ∧ Steep Φ (T ^ d)⁻¹ e)
    (by
      intro x y ⟨h1, h2, i, h3⟩
      exact ⟨h1.symm, h2.symm, i, by rwa [abs_sub_comm]⟩)
    γ hγ (fun k => (hadj k).1) (Finset.univ.image g) (by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, _, hin⟩ := hpieces k k.2
      exact ⟨⟨(hadj _).1, (hadj _).2, hg3 k⟩, (hin _ (hg1 k) (hg2 k).le).2,
        (hin _ (Nat.le_succ_of_le (hg1 k)) (hg2 k)).2⟩)
  rw [hcard] at hle
  calc 1 / 8 * R / T = R / (8 * T) := by ring
    _ ≤ (J : ℝ) := hJ
    _ ≤ _ := by exact_mod_cast hle

/-- `PathCount`. -/
theorem PathCount_holds (d : ℕ) (hd : 3 ≤ d) : PathCount d :=
  pathCount_of_pathInfinite d (PathInfinite_holds d hd)

end RigidityDecay

#print axioms RigidityDecay.pathCount_of_pathInfinite
#print axioms RigidityDecay.PathCount_holds
