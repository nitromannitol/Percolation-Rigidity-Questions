/-
The theorem follows from the pieces. This file is the assembly of Section 2: the choice
of the paths, Borel-Cantelli, the product of the primes, the gcd, and the two conclusions.
-/
import IntegerRigidity.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace IntegerRigidity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- The modulus beats the denominator of Cramer's rule, at every large scale (Section 2). -/
lemma modulus_beats_denominator (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      1 ≤ ⌊Real.exp (c * (K : ℝ) ^ d / (2 * d))⌋₊ ∧
      (N : ℝ) * (((2 * d + 1) ^ ((4 * ⌊Real.exp (c * (K : ℝ) ^ d / (2 * d))⌋₊ + 1) ^ d) : ℕ) : ℝ)
        ≤ Real.exp (Real.exp (c * (K : ℝ) ^ d)) := by
  have hd0 : d ≠ 0 := by omega
  have htend : Tendsto (fun K : ℕ => Real.exp (c * (K : ℝ) ^ d / 2)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (Tendsto.atTop_div_const two_pos ?_)
    exact Tendsto.const_mul_atTop hc
      ((tendsto_pow_atTop hd0).comp tendsto_natCast_atTop_atTop)
  set C₀ : ℝ := 5 ^ d * Real.log (2 * d + 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  filter_upwards [htend.eventually_ge_atTop (C₀ + N + 1)] with K hK
  set t : ℝ := Real.exp (c * (K : ℝ) ^ d / (2 * d)) with ht
  set y : ℝ := Real.exp (c * (K : ℝ) ^ d / 2) with hy
  have ht1 : 1 ≤ t := by
    refine Real.one_le_exp ?_
    positivity
  have hty : t ^ d = y := by
    rw [ht, hy, ← Real.exp_nat_mul]
    congr 1
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0
    field_simp
  have hyy : y * y = Real.exp (c * (K : ℝ) ^ d) := by
    rw [hy, ← Real.exp_add]
    congr 1
    ring
  have hL1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht1)
  refine ⟨hL1, ?_⟩
  have hLt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by positivity)
  have hpow : (((4 * ⌊t⌋₊ + 1) ^ d : ℕ) : ℝ) ≤ 5 ^ d * y := by
    rw [← hty, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hbase : (0 : ℝ) < 2 * d + 1 := by positivity
  have hD : (((2 * d + 1) ^ ((4 * ⌊t⌋₊ + 1) ^ d) : ℕ) : ℝ) ≤ Real.exp (C₀ * y) := by
    have h1 : (((2 * d + 1) ^ ((4 * ⌊t⌋₊ + 1) ^ d) : ℕ) : ℝ) =
        Real.exp ((((4 * ⌊t⌋₊ + 1) ^ d : ℕ) : ℝ) * Real.log (2 * d + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log hbase]
      push_cast
      ring
    rw [h1, Real.exp_le_exp, hC₀, mul_right_comm]
    refine mul_le_mul_of_nonneg_right hpow (Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hN : (N : ℝ) ≤ Real.exp N := by
    have := Real.add_one_le_exp (N : ℝ)
    linarith
  calc (N : ℝ) * _ ≤ Real.exp N * Real.exp (C₀ * y) :=
        mul_le_mul hN hD (by positivity) (by positivity)
    _ = Real.exp (N + C₀ * y) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.exp (c * (K : ℝ) ^ d)) := by
      rw [Real.exp_le_exp, ← hyy]
      have hy1 : 1 ≤ y := le_trans (by
        have : (0 : ℝ) ≤ N := by positivity
        linarith) hK
      have h2 : y * (C₀ + N + 1) ≤ y * y := mul_le_mul_of_nonneg_left hK (by linarith)
      have h3 : (N : ℝ) * 1 ≤ N * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
      nlinarith

/-- From `M ∣ D x` to `M / gcd(M, D) ∣ x`. -/
lemma div_gcd_dvd {M D : ℕ} (hD : 0 < D) {x : ℤ} (h : (M : ℤ) ∣ (D : ℤ) * x) :
    ((M / Nat.gcd M D : ℕ) : ℤ) ∣ x := by
  have h' : M ∣ D * x.natAbs := by
    have := Int.natAbs_dvd_natAbs.2 h
    simpa [Int.natAbs_mul] using this
  rw [Int.natCast_dvd]
  have hg : 0 < Nat.gcd M D := Nat.gcd_pos_of_pos_right M hD
  have hco := Nat.coprime_div_gcd_div_gcd hg
  refine hco.dvd_of_dvd_mul_left ?_
  have hM : Nat.gcd M D * (M / Nat.gcd M D) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M D)
  have hD' : Nat.gcd M D * (D / Nat.gcd M D) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right M D)
  refine Nat.dvd_of_mul_dvd_mul_left hg ?_
  rw [hM, ← mul_assoc, hD']
  exact h'

/-- An open edge of a component is `(s, s + e_j)` in one of its two orientations. -/
lemma orient {C : OpenComponent ω} {a b : C} (hab : (openGraph ω).Adj a.val b.val) :
    ∃ (s t : C) (j : Fin d), (openGraph ω).Adj s.val t.val ∧ t.val = s.val + Pi.single j 1 ∧
      ((s = a ∧ t = b) ∨ (s = b ∧ t = a)) := by
  obtain ⟨j, h | h⟩ := openGraph_le ω hab
  · exact ⟨a, b, j, hab, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨b, a, j, hab.symm, h, Or.inr ⟨rfl, rfl⟩⟩

/-- A function on a component that agrees across every open edge is constant. -/
lemma const_of_adj {C : OpenComponent ω} {α : Type*} (u : C → α)
    (h : ∀ a b : C, (openGraph ω).Adj a.val b.val → u a = u b) (x y : C) : u x = u y := by
  have hr : (componentGraph C).Reachable x y := C.connected_toSimpleGraph.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (h _ _ hstep)

lemma innerCube_subset_of_le {x : Vertex d} {R R' : ℕ} (h : supNorm x + R ≤ R') :
    innerCube x R ⊆ innerCube 0 R' := by
  intro y hy i
  have h1 : |x i| ≤ (supNorm x : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have h2 := hy i
  have h3 : |y i| ≤ |y i - x i| + |x i| := by
    simpa using abs_add_le (y i - x i) (x i)
  have h4 : (supNorm x : ℤ) + R ≤ R' := by exact_mod_cast h
  simp only [Pi.zero_apply, sub_zero]
  omega

lemma innerCube_finite (x : Vertex d) (R : ℕ) : (innerCube x R).Finite := by
  refine (Fintype.piFinset fun i => Finset.Icc (x i - R) (x i + R)).finite_toSet.subset ?_
  intro y hy
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h := abs_lt.1 (hy i)
  rw [Finset.mem_Icc]
  omega

lemma mem_cube_supNorm (x : Vertex d) {r : ℕ} (h : supNorm x ≤ r) : x ∈ cube 0 r := by
  intro i
  simp only [Pi.zero_apply, sub_zero]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le_trans (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)) h

/-- **The theorem follows from the pieces.** -/
theorem integerRigidity_of_pieces
    (hB : ∀ d : ℕ, 2 ≤ d → BridgePiece d)
    (hQ : ∀ d : ℕ, 2 ≤ d → PrimeProductPiece d)
    (hT : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → TransferPiece d p)
    (hD : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → DensityPiece d p)
    (hR : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → RadiusPiece d p)
    (hH : SpanPiece)
    (hP : SpanPiece → ∀ d : ℕ, 2 ≤ d → PairingPiece d)
    (hS : ∀ d : ℕ, 2 ≤ d → TorsionPiece d)
    (hL : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → PlanePiece d p) :
    IntegerRigidityTheorem := by
  classical
  intro d _ hd p hpc hp1
  obtain ⟨c₅, hc₅, K₀, hbr⟩ := hB d hd
  -- one path for every admissible pair of boundary vertices
  have hex : ∀ (K : ℕ) (A C : Vertex d), ∃ P : List (Vertex d),
      K₀ ≤ K → FaceVertex K A → MidVertex K C → A ≠ C → IsBridgePath K P A C ∧
        ∀ n ∈ boundedQuotientDenominators 5, 1000 ≤ n →
          (n : ℝ) ≤ Real.exp (c₅ * (K : ℝ) ^ d) →
          ∃ W : SimpleGraph (Vertex d), IsBridge K A C (P.length - 1) n W := by
    intro K A C
    by_cases h : K₀ ≤ K ∧ FaceVertex K A ∧ MidVertex K C ∧ A ≠ C
    · obtain ⟨P, hP⟩ := hbr K h.1 A C h.2.1 h.2.2.1 h.2.2.2
      exact ⟨P, fun _ _ _ _ => hP⟩
    · exact ⟨[], fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose Pof hPof using hex
  -- the pair of Proposition 4.1
  obtain ⟨A, C, hAC, hden⟩ := hD d hd p hpc hp1 K₀ Pof
    (fun K hK A C h1 h2 h3 => (hPof K A C hK h1 h2 h3).1)
  set P : ℕ → List (Vertex d) := fun K => Pof K (A K) (C K) with hPdef
  let c : ℝ := c₅ * Real.log 2 / (16 * Real.log 6)
  have hc : 0 < c := by
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    positivity
  -- the good scales
  let Spec : ℕ → Finset ℕ → Prop := fun K Q =>
    (∀ q ∈ Q, q.Prime ∧ 12 * d * K + 480 < q ∧ ∃ (n : ℕ) (W : SimpleGraph (Vertex d)),
      IsBridge K (A K) (C K) ((P K).length - 1) n W ∧ q ∣ n) ∧
    Real.exp (Real.exp (c * (K : ℝ) ^ d)) ≤ ((∏ q ∈ Q, q : ℕ) : ℝ)
  have hgood : ∀ᶠ K in atTop, IsBridgePath K (P K) (A K) (C K) ∧ ∃ Q, Spec K Q := by
    filter_upwards [hAC, hQ d hd c₅ hc₅, eventually_ge_atTop K₀] with K h1 h2 hK
    obtain ⟨Q, hQ1, hQ2⟩ := h2
    have h3 := hPof K (A K) (C K) hK h1.1 h1.2.1 h1.2.2
    refine ⟨h3.1, Q, fun q hq => ?_, hQ2⟩
    obtain ⟨hqp, hqR, n, hn, h1000, hnX, hqn⟩ := hQ1 q hq
    obtain ⟨W, hW⟩ := h3.2 n hn h1000 hnX
    exact ⟨hqp, hqR, n, W, hW, hqn⟩
  have hrad := hR d hd p hpc hp1 A C P (hgood.mono fun K h => h.1) hden c hc
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hgood
  have hQex : ∀ K : ℕ, ∃ Q : Finset ℕ, K₁ ≤ K → Spec K Q := by
    intro K
    by_cases h : K₁ ≤ K
    · obtain ⟨Q, hQ'⟩ := (hK₁ K h).2
      exact ⟨Q, fun _ => hQ'⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Q hQspec using hQex
  let L : ℕ → ℕ := fun K => ⌊Real.exp (c * (K : ℝ) ^ d / (2 * d))⌋₊
  -- a summable subsequence of scales for every edge
  have hseq : ∀ e : Vertex d × Fin d, ∃ K : ℕ → ℕ, ∀ m, K₁ ≤ K m ∧ m ≤ K m ∧
      latticeBondLaw d p (badEvent (K m) (P (K m)) e.1 e.2 (2 * L (K m))) ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
    intro e
    have h1 : ∀ m : ℕ, ∃ K : ℕ, K₁ ≤ K ∧ m ≤ K ∧
        latticeBondLaw d p (badEvent K (P K) e.1 e.2 (2 * L K)) ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
      intro m
      have h2 := (hrad e.1 e.2).eventually_lt_const
        (show (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ m from
          ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _)
      obtain ⟨K, hK⟩ := (h2.and (eventually_ge_atTop (max K₁ m))).exists
      exact ⟨K, le_trans (le_max_left _ _) hK.2, le_trans (le_max_right _ _) hK.2, hK.1.le⟩
    choose K hK using h1
    exact ⟨K, hK⟩
  choose Ks hKs using hseq
  -- Borel-Cantelli
  have hBC : ∀ᵐ ω ∂latticeBondLaw d p, ∀ e : Vertex d × Fin d, ∀ᶠ m in atTop,
      ω ∉ badEvent (Ks e m) (P (Ks e m)) e.1 e.2 (2 * L (Ks e m)) := by
    rw [ae_all_iff]
    intro e
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun m => (hKs e m).2.2))
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  -- Proposition 3.1 at every good scale and every prime
  have hTr : ∀ᵐ ω ∂latticeBondLaw d p, ∀ K : ℕ, K₁ ≤ K → ∀ q ∈ Q K,
      ∀ h : HasUniqueInfiniteOpenComponent ω,
      ∀ z ∈ goodSet (uniqueInfiniteComponent h) K (P K), ∃ R' : ℕ, ∀ R : ℕ, supNorm z + R' ≤ R →
        ∀ u : uniqueInfiniteComponent h → ℤ,
          HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 R) (fun y => (u y : ℝ)) →
          ∀ s t : uniqueInfiniteComponent h,
            s.val = z + (P K).getD 0 0 → t.val = z + (P K).getD 1 0 → (q : ℤ) ∣ u t - u s := by
    rw [ae_all_iff]
    intro K
    by_cases hK : K₁ ≤ K
    · have h1 : ∀ᵐ ω ∂latticeBondLaw d p, ∀ q ∈ Q K,
          ∀ h : HasUniqueInfiniteOpenComponent ω,
          ∀ z ∈ goodSet (uniqueInfiniteComponent h) K (P K), ∃ R' : ℕ, ∀ R : ℕ,
            supNorm z + R' ≤ R → ∀ u : uniqueInfiniteComponent h → ℤ,
              HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 R) (fun y => (u y : ℝ)) →
              ∀ s t : uniqueInfiniteComponent h,
                s.val = z + (P K).getD 0 0 → t.val = z + (P K).getD 1 0 →
                  (q : ℤ) ∣ u t - u s := by
        rw [eventually_all_finset]
        intro q hq
        obtain ⟨hqp, hqR, n, W, hW, hqn⟩ := (hQspec K hK).1 q hq
        exact hT d hd p hpc hp1 K (P K) (A K) (C K) (hK₁ K hK).1 n W hW q hqp hqn hqR
      filter_upwards [h1] with ω h _
      exact h
    · exact Filter.Eventually.of_forall fun ω h => absurd h hK
  filter_upwards [hBC, hTr, hL d hd p hpc hp1] with ω hbc htr hpl
  obtain ⟨h, hex, hne⟩ := hpl
  refine ⟨h, ?_⟩
  -- every open edge carries arbitrarily large divisors
  have key : ∀ (s t : uniqueInfiniteComponent h) (j : Fin d),
      (openGraph ω).Adj s.val t.val → t.val = s.val + Pi.single j 1 → ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧
        ∀ᶠ R : ℕ in atTop, ∀ u : uniqueInfiniteComponent h → ℤ,
          HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 R) (fun y => (u y : ℝ)) →
            (q : ℤ) ∣ u t - u s := by
    intro s t j hadj hst N
    have hKtend : Tendsto (Ks (s.val, j)) atTop atTop :=
      tendsto_atTop_mono (fun m => (hKs (s.val, j) m).2.1) tendsto_id
    obtain ⟨m, hnb, hgr⟩ := ((hbc (s.val, j)).and
      (hKtend.eventually (modulus_beats_denominator d hd c hc N))).exists
    obtain ⟨k, hk⟩ : ∃ k, k = Ks (s.val, j) m := ⟨_, rfl⟩
    rw [← hk] at hnb hgr
    have hk1 : K₁ ≤ k := hk ▸ (hKs (s.val, j) m).1
    have hpath := (hK₁ k hk1).1
    have hdet : Determines (uniqueInfiniteComponent h) k (P k) s.val (2 * L k) s t := by
      by_contra hcon
      exact hnb ⟨h, s, t, rfl, hst, hadj, hcon⟩
    obtain ⟨-, -, -, -, hPcube, -, hPlen, -⟩ := hpath
    obtain ⟨D, hD1, hDle, hpair⟩ := hP hH d hd ω (uniqueInfiniteComponent h) k (P k) s.val (L k)
      s t hgr.1 hPcube (by omega) rfl hadj hdet
    set M : ℕ := ∏ q ∈ Q k, q with hM
    refine ⟨M / Nat.gcd M D, ?_, ?_⟩
    · -- the quotient is large
      have h1 : N * D ≤ M := by
        have h2 : (N : ℝ) * (D : ℝ) ≤ (M : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hDle) (by positivity))
            (le_trans hgr.2 (hQspec k hk1).2)
        exact_mod_cast h2
      have hg : Nat.gcd M D ≤ D := Nat.gcd_le_right _ (by omega)
      have h3 : M / Nat.gcd M D * Nat.gcd M D = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < D by omega)
      calc N * D ≤ M := h1
        _ = M / Nat.gcd M D * Nat.gcd M D := h3.symm
        _ ≤ M / Nat.gcd M D * D := Nat.mul_le_mul_left _ hg
    · -- it divides the edge difference on every large cube
      have hZ : {z | z ∈ goodSet (uniqueInfiniteComponent h) k (P k) ∧
          cube z k ⊆ innerCube s.val (2 * L k)}.Finite := by
        refine (innerCube_finite s.val (2 * L k)).subset fun z hz => hz.2 fun i => ?_
        simp
      have hev : ∀ᶠ R : ℕ in atTop, ∀ z ∈ {z | z ∈ goodSet (uniqueInfiniteComponent h) k (P k) ∧
          cube z k ⊆ innerCube s.val (2 * L k)}, ∀ q ∈ Q k,
          ∀ u : uniqueInfiniteComponent h → ℤ,
            HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 R) (fun y => (u y : ℝ)) →
            ∀ a b : uniqueInfiniteComponent h,
              a.val = z + (P k).getD 0 0 → b.val = z + (P k).getD 1 0 → (q : ℤ) ∣ u b - u a := by
        rw [hZ.eventually_all]
        intro z hz
        rw [eventually_all_finset]
        intro q hq
        obtain ⟨R', hR'⟩ := htr k hk1 q hq h z hz.1
        exact eventually_atTop.2 ⟨supNorm z + R', hR'⟩
      filter_upwards [hev, eventually_ge_atTop (supNorm s.val + 2 * L k)] with R hR1 hR2 u hu
      refine div_gcd_dvd (by omega) (hpair (M : ℤ) u
        (fun y hy => hu y (innerCube_subset_of_le hR2 hy)) ?_)
      intro z hz hsub a b ha hb
      rw [Int.natCast_dvd]
      refine Finset.prod_primes_dvd _ (fun q hq => ((hQspec k hk1).1 q hq).1.prime) fun q hq => ?_
      exact Int.natCast_dvd.1 (hR1 z ⟨hz, hsub⟩ q hq u hu a b ha hb)
  refine ⟨?_, hex, fun Φ hΦ => ⟨?_, fun r _ hdrop => ?_⟩⟩
  · -- part 1
    intro u hu
    refine const_of_adj u fun a b hab => ?_
    obtain ⟨s, t, j, hadj, hst, hcase⟩ := orient hab
    have hzero : u t - u s = 0 := by
      obtain ⟨q, hq, hev⟩ := key s t j hadj hst ((u t - u s).natAbs + 1)
      obtain ⟨R, hR'⟩ := hev.exists
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hR' u fun y _ => hu y) ?_
      rw [Int.natAbs_natCast]
      omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · -- some cube onwards has an edge along which the plane is not constant
    obtain ⟨a, b, hab, hne'⟩ := hne Φ hΦ
    exact ⟨max (supNorm a.val) (supNorm b.val), fun r hr =>
      ⟨a, b, mem_cube_supNorm _ (le_trans (le_max_left _ _) hr),
        mem_cube_supNorm _ (le_trans (le_max_right _ _) hr), hab, 0, hne'⟩⟩
  · -- part 2
    obtain ⟨a, b, ha, hb, hab, i, hi⟩ := hdrop
    obtain ⟨s, t, j, hadj, hst, hcase⟩ := orient hab
    have hharm : ∀ x, componentLaplacian (uniqueInfiniteComponent h) (Φ i) x = 0 := (hΦ i).1.1
    have hmem : s.val ∈ cube (0 : Vertex d) r ∧ t.val ∈ cube (0 : Vertex d) r ∧ Φ i s ≠ Φ i t := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hi⟩
      · exact ⟨hb, ha, Ne.symm hi⟩
    exact hS d hd ω (uniqueInfiniteComponent h) r s t hmem.1 hmem.2.1 ⟨Φ i, hharm, hmem.2.2⟩
      (key s t j hadj hst)

end IntegerRigidity
