/-
The radius piece from its parts: the part `Assembly` is proved here from its four premises, which
are hypotheses here and are proved in other files. The second theorem only composes all parts. The
result is about Problem 1.4.

Route: move the bad event to the origin. Step 1 bounds it by a small term and the toggled events.
A toggled event lies in the union of its part with the dipole event, bounded by averaging, and its
part without, which is small by Lemma 5.3. The averaging bound is small because the radius is an
exponential of `K ^ d`, while `r` and `R` are exponentials of `K ^ (d - 1)`.
-/
import IntegerRigidity.CutR

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External

/-- The three inequalities between the scales, and the bound on the averaging term, for one `K`
beyond an explicit threshold. Here `x` stands for `K ^ (d - 1)`. -/
lemma scales (d N : ℕ) (B₁ B₂ C₀ c' K x : ℝ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hC₀ : 0 < C₀)
    (hK1 : 1 ≤ K) (hKx : K ≤ x) (hKB : 10 ≤ B₁ ^ 2 * K)
    (hKc : (d : ℝ) * B₁ + 2 * d + 3 * B₂ + B₁ + 10 * N + 30 ≤ c' * K) :
    2 * K + 3 ≤ Real.exp (B₁ * x) ∧
    10 * (N : ℝ) + 10 * Real.exp (B₁ * x) + 10 * K + 1 ≤ Real.exp (c' * (K * x)) ∧
    C₀ * Real.exp (B₁ * x) ^ d * ((2 * K + 1) ^ d + Real.exp (B₂ * x) ^ 3)
        / (Real.exp (c' * (K * x)) / 2) ≤ 4 * C₀ * Real.exp (-x) := by
  have hx1 : 1 ≤ x := hK1.trans hKx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdB : (0 : ℝ) ≤ d * B₁ := mul_nonneg hd hB₁.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.exp (B₁ * K) ≤ Real.exp (B₁ * x) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hKx hB₁.le)
    have h2 := Real.quadratic_le_exp_of_nonneg (x := B₁ * K) (by positivity)
    have h3 : 10 * K ≤ (B₁ * K) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hKB (zero_le_one.trans hK1)]
    nlinarith [mul_nonneg hB₁.le (zero_le_one.trans hK1)]
  · set E := Real.exp ((B₁ + 1) * x) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have h1 : Real.exp (B₁ * x) ≤ E := Real.exp_le_exp.2 (by nlinarith)
    have h2 : K ≤ E := by
      have : x ≤ (B₁ + 1) * x := by nlinarith
      linarith [Real.add_one_le_exp ((B₁ + 1) * x)]
    have h3 : 10 * (N : ℝ) + 21 ≤ Real.exp ((c' * K - (B₁ + 1)) * x) := by
      have h4 : 10 * (N : ℝ) + 21 ≤ c' * K - (B₁ + 1) := by linarith
      have h5 : c' * K - (B₁ + 1) ≤ (c' * K - (B₁ + 1)) * x :=
        le_mul_of_one_le_right (by linarith) hx1
      linarith [Real.add_one_le_exp ((c' * K - (B₁ + 1)) * x)]
    have h6 : Real.exp (c' * (K * x)) = Real.exp ((c' * K - (B₁ + 1)) * x) * E := by
      rw [hE, ← Real.exp_add]; ring_nf
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hE1)
    have h8 : (N : ℝ) ≤ N * E := le_mul_of_one_le_right hN hE1
    nlinarith
  · have h1 : (2 * K + 1) ^ d ≤ Real.exp ((2 * d + 3 * B₂) * x) := by
      have h2 : 2 * K + 1 ≤ Real.exp (2 * x) := by
        linarith [Real.add_one_le_exp (2 * x)]
      refine (pow_le_pow_left₀ (by linarith) h2 d).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hB₂.le hx0])
    have h3 : Real.exp (B₂ * x) ^ 3 ≤ Real.exp ((2 * d + 3 * B₂) * x) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_nonneg hd hx0]
    rw [div_le_iff₀ (by positivity)]
    calc C₀ * Real.exp (B₁ * x) ^ d * ((2 * K + 1) ^ d + Real.exp (B₂ * x) ^ 3)
        ≤ C₀ * Real.exp (B₁ * x) ^ d * (2 * Real.exp ((2 * d + 3 * B₂) * x)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C₀ * Real.exp ((d * B₁ + 2 * d + 3 * B₂) * x) := by
          rw [← Real.exp_nat_mul]
          have : Real.exp ((d * B₁ + 2 * d + 3 * B₂) * x)
              = Real.exp (d * (B₁ * x)) * Real.exp ((2 * d + 3 * B₂) * x) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
      _ ≤ 2 * C₀ * Real.exp (c' * (K * x) - x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h4 : (d : ℝ) * B₁ + 2 * d + 3 * B₂ ≤ c' * K - 1 := by linarith
          nlinarith [mul_le_mul_of_nonneg_right h4 hx0]
      _ = 4 * C₀ * Real.exp (-x) * (Real.exp (c' * (K * x)) / 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring

/-- Proposition 5.1 from Step 1, Lemma 5.3, the averaging bound and the translation. -/
theorem assembly_holds : Assembly := by
  intro h1 h53 hAv hT d _ p hp A C P hP hD c hc x₀ j
  obtain ⟨B₁, B₂, hB₁, hB₂, h53⟩ := h53 d p hp A C P hP hD
  obtain ⟨C₀, hC₀, hAv⟩ := hAv d p hp
  have hd2 : 2 ≤ d := hp.1
  set c' : ℝ := c / (2 * d) with hc'
  have hc'0 : 0 < c' := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hrad : ∀ K : ℕ, c * (K : ℝ) ^ d / (2 * d) = c' * ((K : ℝ) * (K : ℝ) ^ (d - 1)) := by
    intro K
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d), hc']; ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- a real number below `ε`
  set e : ℝ := (min ε 1).toReal with he
  have htop : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have he0 : 0 < e := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' htop
  obtain ⟨N, κ, C', hκ, hC', hstep⟩ := h1 d p hp P j e he0
  set L : ℕ → ℕ := fun K => ⌊Real.exp (c * (K : ℝ) ^ d / (2 * d))⌋₊ with hL
  set r : ℕ → ℕ := fun K => ⌊Real.exp (B₁ * (K : ℝ) ^ (d - 1))⌋₊ with hr
  set R : ℕ → ℝ := fun K => Real.exp (B₂ * (K : ℝ) ^ (d - 1)) with hR
  set μ := latticeBondLaw d p with hμ
  -- the toggled events vanish in the limit
  set S : Fin d → ℕ → Set (Configuration d) := fun j' K =>
    {ω | (∃ h : HasUniqueInfiniteOpenComponent ω,
          (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
          (Pi.single j' 1 : Vertex d) ∈ (uniqueInfiniteComponent h).supp) ∧
        κ ≤ norm2 (grad ω 0 (Pi.single j' 1)) ∧
        ¬ dipoleEvent ω K (P K) 0 j' (r K) (R K)} with hS
  set g : ℕ → ℝ≥0∞ := fun K => ENNReal.ofReal (4 * C₀ * Real.exp (-((K : ℝ) ^ (d - 1)))) with hg
  set T : ℕ → ℝ≥0∞ := fun K =>
    ∑ j' : Fin d, μ (toggledEvent K (P K) κ j' 0 (2 * L K - N)) with hTdef
  have hpow : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (K : ℝ) ^ (d - 1) := fun K hK =>
    le_self_pow₀ (by exact_mod_cast hK) (by omega)
  have hbig : ∀ M : ℝ, ∀ᶠ K : ℕ in atTop, M ≤ (K : ℝ) := fun M =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop M
  have hsc : ∀ᶠ K : ℕ in atTop, 2 * K + 2 < r K ∧ 10 * N + 10 * r K + 10 * K ≤ L K ∧
      ∀ j' : Fin d, μ (toggledEvent K (P K) κ j' 0 (2 * L K - N)) ≤ g K + μ (S j' K) := by
    filter_upwards [hP, hbig 1, hbig (10 / B₁ ^ 2),
      hbig (((d : ℝ) * B₁ + 2 * d + 3 * B₂ + B₁ + 10 * N + 30) / c')] with K hbr hK1 hKB hKc
    have hK1' : 1 ≤ K := by exact_mod_cast hK1
    obtain ⟨hs1, hs2, hs3⟩ := scales d N B₁ B₂ C₀ c' K ((K : ℝ) ^ (d - 1)) hB₁ hB₂ hC₀ hK1
      (hpow K hK1') (by rwa [div_le_iff₀' (by positivity)] at hKB)
      (by rwa [div_le_iff₀' hc'0] at hKc)
    have hrle : (r K : ℝ) ≤ Real.exp (B₁ * (K : ℝ) ^ (d - 1)) :=
      Nat.floor_le (Real.exp_pos _).le
    have hrlt : Real.exp (B₁ * (K : ℝ) ^ (d - 1)) < (r K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlt : Real.exp (c' * ((K : ℝ) * (K : ℝ) ^ (d - 1))) < (L K : ℝ) + 1 := by
      rw [← hrad]; exact Nat.lt_floor_add_one _
    have h2K : 2 * K + 2 < r K := by
      have : (2 * (K : ℝ) + 2) < (r K : ℝ) := by linarith
      exact_mod_cast this
    have h10 : 10 * N + 10 * r K + 10 * K ≤ L K := by
      have : 10 * (N : ℝ) + 10 * (r K : ℝ) + 10 * K ≤ (L K : ℝ) := by linarith
      exact_mod_cast this
    have hR1 : 1 ≤ R K := Real.one_le_exp (by positivity)
    refine ⟨h2K, h10, fun j' => ?_⟩
    have hsub : toggledEvent K (P K) κ j' 0 (2 * L K - N) ⊆
        (toggledEvent K (P K) κ j' 0 (2 * L K - N) ∩
          {ω | dipoleEvent ω K (P K) 0 j' (r K) (R K)}) ∪ S j' K := by
      intro ω hω
      by_cases hdip : dipoleEvent ω K (P K) 0 j' (r K) (R K)
      · exact Or.inl ⟨hω, hdip⟩
      · obtain ⟨-, -, -, hcl, hgr, -⟩ := hω
        rw [zero_add] at hcl hgr
        exact Or.inr ⟨hcl, hgr, hdip⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
    refine (hAv K (P K) (A K) (C K) hbr κ j' N (L K) (r K) (R K) h2K hR1 h10).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ hs3))
    have hLhalf : Real.exp (c' * ((K : ℝ) * (K : ℝ) ^ (d - 1))) / 2 ≤ (L K : ℝ) := by
      have hL1 : (1 : ℝ) ≤ L K := by
        have : 1 ≤ L K := by omega
        exact_mod_cast this
      linarith
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hrle d) hC₀.le)
        (by positivity))
      (by positivity) hLhalf
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hx : Tendsto (fun K : ℕ => (K : ℝ) ^ (d - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have := ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul (4 * C₀))
    simpa [hg, Function.comp_def] using this
  have hT0 : Tendsto T atTop (𝓝 0) := by
    have hsum : Tendsto (fun K => ∑ j' : Fin d, (g K + μ (S j' K))) atTop (𝓝 0) := by
      have h0 : ∀ j' : Fin d, Tendsto (fun K => g K + μ (S j' K)) atTop (𝓝 0) := fun j' => by
        have := hg0.add (h53 j' κ hκ)
        rw [add_zero] at this
        exact this
      have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun j' _ => h0 j')
      rw [Finset.sum_const_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hsc] with K hK
    exact Finset.sum_le_sum fun j' _ => hK.2.2 j'
  -- the end
  have hCT : Tendsto (fun K => ENNReal.ofReal C' * T K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hT0 (Or.inr (ENNReal.ofReal_ne_top (r := C')))
  have he2 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 2) := ENNReal.ofReal_pos.2 (half_pos he0)
  filter_upwards [hsc, hCT.eventually_lt_const he2] with K hK hlt
  rw [hT d p K (P K) x₀ j]
  refine (hstep K (L K) (by have := hK.2.1; omega)).trans ?_
  calc ENNReal.ofReal (e / 2) + ENNReal.ofReal C' * T K
      ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hlt.le
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add (half_pos he0).le (half_pos he0).le, add_halves]
    _ ≤ ε := by rw [he, ENNReal.ofReal_toReal htop]; exact min_le_left _ _

/-- The piece R from all parts of its cut. -/
theorem radiusPiece_of_parts
    (r0 : ChangedBond) (r1 : DipoleFacts) (rm : GradField) (r2 : ColumnSymmetry)
    (r3 : MinimalScaleTail) (r4 : ProfileCalculus) (r5a : DipoleColumns)
    (r5b : DipoleAsymptotics) (b1 : LocalCoordinates) (b2 : LocalApprox) (b3 : Lemma51)
    (c1 : TwoScale) (c2 : Lemma52) (c3 : Lemma52Measurable) (d1 : AngleCover)
    (d2 : SectorChoice) (d3 : LocalEvents) (d4 : IndependentCount) (d5 : Lemma53)
    (e1 : EdgeSelection) (e2 : ToggleEdge) (e3 : Step1) (f1 : DimensionBoundPiece)
    (f2 : TraceDimension) (f3 : CountBound) (f0 : EventsMeasurable) (f4 : AverageBound)
    (f5 : BadTranslation) (d : ℕ) [NeZero d] (p : unitInterval) (hp : Supercritical d p) :
    RadiusPiece d p := by
  have hcol := r5a r2 r0
  have h52 := c2 (r5b r3 r4 hcol r1 r0) (c1 r4)
  have hloc := d3 rm b1 (b3 rm b1 b2) (d2 rm)
  have h53 := d5 h52 (c3 r0 r1 rm) d1 hloc d4 r1 r0 rm
  have hstep := e3 r0 rm e1 (e2 r1)
  have hav := f4 (f0 r0 r1 rm) r0 rm (f3 f1 f2 r1)
  exact assembly_holds hstep h53 hav f5 d p hp

end IntegerRigidity.CutR
