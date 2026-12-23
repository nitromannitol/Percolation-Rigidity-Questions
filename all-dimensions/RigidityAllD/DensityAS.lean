import RigidityAllD.StatementsA

/-!
# The density bound holds almost surely

The concentration estimate of Dario and Gu and Markov's inequality show that a triadic cube of
side `3^m` has less than half of the expected number of cluster points with probability at most
`2 exp(-c 3^{d m s / 2})`. A union bound over the cubes meeting `B_{100R}`, followed by the
Borel-Cantelli lemma along `R = 2^j`, gives `DensityBound` at all large dyadic scales.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- A super-exponentially decaying factor beats a geometric one. -/
private lemma summable_geom_exp {B c q : ℝ} (hB : 1 < B) (hc : 0 < c) (hq : 1 < q) :
    Summable (fun k : ℕ => B ^ k * Real.exp (-c * q ^ k)) := by
  have hB0 : 0 < B := lt_trans one_pos hB
  have hq0 : 0 < q := lt_trans one_pos hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := Real.log (2 * B) / Real.log q with ha
  have hqa : q ^ a = 2 * B := by
    rw [Real.rpow_def_of_pos hq0, ha, mul_div_cancel₀ _ hlq.ne', Real.exp_log (by positivity)]
  have hpow : ∀ k : ℕ, (q ^ k) ^ a = (2 * B) ^ k := by
    intro k
    rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le, hqa,
      Real.rpow_natCast]
  have hlim : Tendsto (fun k : ℕ => (q ^ k) ^ a * Real.exp (-c * q ^ k)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c hc).comp
      (tendsto_pow_atTop_atTop_of_one_lt hq)
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => (1 / 2 : ℝ) ^ k)
    summable_geometric_two ?_
  filter_upwards [hlim.eventually_le_const zero_lt_one] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  rw [hpow k, mul_pow, mul_assoc] at hk
  rw [one_div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hk

/-- The triadic cube as a box of integers. -/
private lemma triadicCube_eq (d m : ℕ) (k : Vertex d) :
    triadicCube d m k = ↑(Fintype.piFinset (fun i : Fin d =>
      Finset.Icc ((3 : ℤ) ^ m * k i - ((3 : ℤ) ^ m / 2)) ((3 : ℤ) ^ m * k i + (3 : ℤ) ^ m / 2))) := by
  have hodd : (3 : ℤ) ^ m = 2 * ((3 : ℤ) ^ m / 2) + 1 := by
    have h : Odd ((3 : ℤ) ^ m) := (by decide : Odd (3 : ℤ)).pow
    obtain ⟨n, hn⟩ := h
    omega
  ext y
  simp only [triadicCube, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  set h : ℤ := (3 : ℤ) ^ m / 2 with hh
  have h3 : (3 : ℝ) ^ m = 2 * (h : ℝ) + 1 := by exact_mod_cast hodd
  have hcast : (y i : ℝ) - 3 ^ m * (k i : ℝ) = ((y i - 3 ^ m * k i : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -(3 : ℤ) ^ m < 2 * (y i - 3 ^ m * k i) := by
      have : -(3 : ℝ) ^ m < 2 * ((y i - 3 ^ m * k i : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have h2' : 2 * (y i - 3 ^ m * k i) < (3 : ℤ) ^ m := by
      have : 2 * ((y i - 3 ^ m * k i : ℤ) : ℝ) < (3 : ℝ) ^ m := by linarith
      exact_mod_cast this
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have h1' : -(h : ℝ) ≤ ((y i - 3 ^ m * k i : ℤ) : ℝ) := by
      have : -h ≤ y i - 3 ^ m * k i := by omega
      exact_mod_cast this
    have h2' : ((y i - 3 ^ m * k i : ℤ) : ℝ) ≤ (h : ℝ) := by
      have : y i - 3 ^ m * k i ≤ h := by omega
      exact_mod_cast this
    constructor <;> linarith

private lemma ncard_triadicCube (d m : ℕ) (k : Vertex d) :
    (triadicCube d m k).ncard = 3 ^ (d * m) := by
  have h1 : ∀ i : Fin d, (Finset.Icc ((3 : ℤ) ^ m * k i - ((3 : ℤ) ^ m / 2))
      ((3 : ℤ) ^ m * k i + (3 : ℤ) ^ m / 2)).card = 3 ^ m := by
    intro i
    have hodd : (3 : ℤ) ^ m = 2 * ((3 : ℤ) ^ m / 2) + 1 := by
      obtain ⟨n, hn⟩ : Odd ((3 : ℤ) ^ m) := (by decide : Odd (3 : ℤ)).pow
      omega
    have hc : (3 : ℤ) ^ m = ((3 ^ m : ℕ) : ℤ) := by norm_num
    rw [Int.card_Icc]
    generalize (3 : ℕ) ^ m = n at hc ⊢
    rw [hc] at hodd ⊢
    omega
  rw [triadicCube_eq, Set.ncard_coe_finset, Fintype.card_piFinset,
    Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm]

/-- Almost surely the density bound holds on the infinite cluster at all large dyadic scales. -/
theorem densityAS : DensityAS := by
  intro d _ hd hinput p hpc hp1 hθ
  obtain ⟨C, hC, h⟩ := hinput d hd p hpc hp1
  set θ : ℝ := theta d p with hθdef
  set s : ℝ := 2 * ((d : ℝ) - 1) / (3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) with hsdef
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by
    rw [hsdef]; apply div_pos <;> nlinarith
  set c : ℝ := (θ / (2 * C)) ^ s with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  set q : ℝ := (2 : ℝ) ^ ((d : ℝ) * s / 4) with hqdef
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by positivity)
  set X : ℕ → Vertex d → Configuration d → ℝ := fun m k ω =>
    |(infiniteClusterCount (triadicCube d m k) ω : ℝ) / ((triadicCube d m k).ncard : ℝ) - θ|
    with hXdef
  -- one cube
  have hcube : ∀ j m : ℕ, Real.sqrt ((2 ^ j : ℕ) : ℝ) ≤ (3 : ℝ) ^ m → ∀ k : Vertex d,
      latticeBondLaw d p {ω | θ / 2 ≤ X m k ω} ≤ ENNReal.ofReal (2 * Real.exp (-c * q ^ j)) := by
    intro j m hm k
    obtain ⟨hint, hle⟩ := h m k
    set T : ℝ := C * (3 : ℝ) ^ (-((d : ℝ) * (m : ℝ)) / 2) with hTdef
    have hT : 0 < T := by rw [hTdef]; exact mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
    set f : Configuration d → ℝ := fun ω => Real.exp (Real.rpow (max (X m k ω / T) 0) s) with hf
    set a : ℝ := θ / 2 / T with hadef
    have ha : 0 < a := by positivity
    have hsub : {ω | θ / 2 ≤ X m k ω} ⊆ {ω | Real.exp (a ^ s) ≤ f ω} := by
      intro ω hω
      refine Real.exp_le_exp.2 (Real.rpow_le_rpow ha.le ?_ hs.le)
      exact (div_le_div_of_nonneg_right hω hT.le).trans (le_max_left _ _)
    have hmarkov : Real.exp (a ^ s) * (latticeBondLaw d p).real {ω | Real.exp (a ^ s) ≤ f ω}
        ≤ 2 :=
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
        hint _).trans hle
    have haq : c * q ^ j ≤ a ^ s := by
      have h3 : (0 : ℝ) < 3 := by norm_num
      have haeq : a = (θ / (2 * C)) * (3 : ℝ) ^ ((d : ℝ) * (m : ℝ) / 2) := by
        rw [hadef, hTdef, neg_div, Real.rpow_neg h3.le]
        field_simp
      have hqle : q ^ j ≤ ((3 : ℝ) ^ ((d : ℝ) * (m : ℝ) / 2)) ^ s := by
        have h2m : (2 : ℝ) ^ ((j : ℝ) / 2) ≤ (3 : ℝ) ^ m := by
          refine le_trans (le_of_eq ?_) hm
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_mul zero_le_two]
          congr 1
          ring
        have h4 : q ^ j = ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ ((d : ℝ) * s / 2) := by
          rw [hqdef, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) * s / 4)) j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1
          ring
        have h5 : ((3 : ℝ) ^ ((d : ℝ) * (m : ℝ) / 2)) ^ s
            = ((3 : ℝ) ^ m) ^ ((d : ℝ) * s / 2) := by
          rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le]
          congr 1
          ring
        rw [h4, h5]
        exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2m (by positivity)
      rw [haeq, Real.mul_rpow (by positivity) (Real.rpow_nonneg h3.le _), ← hcdef]
      exact mul_le_mul_of_nonneg_left hqle hc.le
    have hreal : (latticeBondLaw d p).real {ω | θ / 2 ≤ X m k ω} ≤ 2 * Real.exp (-c * q ^ j) := by
      have : IsProbabilityMeasure (latticeBondLaw d p) := by
        unfold latticeBondLaw; infer_instance
      refine (measureReal_mono hsub).trans ?_
      have h1 : (latticeBondLaw d p).real {ω | Real.exp (a ^ s) ≤ f ω}
          ≤ 2 * Real.exp (-(a ^ s)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmarkov
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
      rw [neg_mul]
      exact neg_le_neg haq
    have : IsProbabilityMeasure (latticeBondLaw d p) := by
      unfold latticeBondLaw; infer_instance
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- the bad events
  set box : ℕ → Finset (Vertex d) := fun R =>
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(101 * R : ℤ)) (101 * R)) with hbox
  set ms : ℕ → Finset ℕ := fun R =>
    (Finset.range (3 * R)).filter (fun m => Real.sqrt (R : ℝ) ≤ (3 : ℝ) ^ m) with hms
  set bad : ℕ → Set (Configuration d) := fun j =>
    ⋃ x ∈ ms (2 ^ j) ×ˢ box (2 ^ j), {ω | θ / 2 ≤ X x.1 x.2 ω} with hbad
  set g : ℕ → ℝ := fun j => (6 * (203 : ℝ) ^ d) *
    (((2 : ℝ) ^ (d + 1)) ^ j * Real.exp (-c * q ^ j)) with hg
  have hgsum : Summable g :=
    (summable_geom_exp (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero d)) hc hq1).mul_left _
  have hmeas : ∀ j : ℕ, latticeBondLaw d p (bad j) ≤ ENNReal.ofReal (g j) := by
    intro j
    set R : ℕ := 2 ^ j with hRdef
    have hone : ∀ x ∈ ms R ×ˢ box R, latticeBondLaw d p {ω | θ / 2 ≤ X x.1 x.2 ω}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * q ^ j)) := by
      intro x hx
      exact hcube j x.1 (Finset.mem_filter.1 (Finset.mem_product.1 hx).1).2 x.2
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (box R).card = (202 * R + 1) ^ d := by
      have h2 : (Finset.Icc (-(101 * R : ℤ)) (101 * R)).card = 202 * R + 1 := by
        rw [Int.card_Icc]; omega
      simp only [hbox, Fintype.card_piFinset, h2, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : (ms R).card ≤ 3 * R := (Finset.card_filter_le _ _).trans (by simp)
    have h3 : (ms R ×ˢ box R).card ≤ 3 * R * (203 * R) ^ d := by
      rw [Finset.card_product, h1]
      refine Nat.mul_le_mul h2 (Nat.pow_le_pow_left ?_ d)
      have : 1 ≤ R := Nat.one_le_two_pow
      omega
    have h4 : (((ms R ×ˢ box R).card : ℕ) : ℝ) ≤ 3 * R * (203 * R) ^ d := by exact_mod_cast h3
    have h5 : g j = (3 * (R : ℝ) * (203 * R) ^ d) * (2 * Real.exp (-c * q ^ j)) := by
      have h6 : ((2 : ℝ) ^ (d + 1)) ^ j = (R : ℝ) ^ (d + 1) := by
        rw [hRdef, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm]
      simp only [hg, h6]
      rw [mul_pow, pow_succ]
      ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hfin : ∑' j, latticeBondLaw d p (bad j) ≠ ⊤ :=
    ne_top_of_le_ne_top hgsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmeas)
  filter_upwards [ae_eventually_notMem hfin] with ω hev hu
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  refine ⟨2 ^ j₀, fun R hdy hR m hm1 hm2 k hk => ?_⟩
  obtain ⟨j, rfl⟩ := hdy
  have hj : j₀ ≤ j := (Nat.pow_le_pow_iff_right one_lt_two).1 hR
  set R : ℕ := 2 ^ j with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hsqR : Real.sqrt R ≤ R := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    nlinarith
  have hmR : (3 : ℝ) ^ m < 3 * R := lt_of_lt_of_le hm2 (by linarith)
  have hmms : m ∈ ms R := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hm1⟩
    have h1 : 3 ^ m < 3 * R := by exact_mod_cast hmR
    exact lt_trans (Nat.lt_pow_self (by norm_num)) h1
  have hkbox : k ∈ box R := by
    obtain ⟨y, hy, hyn⟩ := hk
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h1 : |(y i : ℝ)| ≤ 100 * R := by
      have h2 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hyn
      rw [Real.norm_eq_abs] at h2
      exact h2
    have h2 : |(y i : ℝ) - 3 ^ m * (k i : ℝ)| < 3 ^ m / 2 := hy i
    have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h4 : |(k i : ℝ)| ≤ 101 * R := by
      have h5 : (3 : ℝ) ^ m * |(k i : ℝ)| ≤ 100 * R + 3 ^ m / 2 := by
        have h6 : |(3 : ℝ) ^ m * (k i : ℝ)| ≤ |(y i : ℝ)| + |(y i : ℝ) - 3 ^ m * (k i : ℝ)| := by
          have h7 := abs_sub (y i : ℝ) ((y i : ℝ) - 3 ^ m * (k i : ℝ))
          rwa [sub_sub_cancel] at h7
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ m)] at h6
        linarith
      have h8 : |(k i : ℝ)| ≤ 100 * R + 1 / 2 := by
        refine le_of_mul_le_mul_left (h5.trans ?_) (lt_of_lt_of_le one_pos h3)
        nlinarith
      linarith
    have h9 := abs_le.1 h4
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h9.1, by exact_mod_cast h9.2⟩
  have hX : X m k ω < θ / 2 := by
    refine not_le.1 fun hle => hj₀ j hj ?_
    exact Set.mem_biUnion (x := (m, k)) (Finset.mem_product.2 ⟨hmms, hkbox⟩) hle
  -- the vertices with an infinite component are those of the unique infinite cluster
  have hcount : infiniteClusterCount (triadicCube d m k) ω
      = ((uniqueInfiniteComponent hu).supp ∩ triadicCube d m k).ncard := by
    unfold infiniteClusterCount
    congr 1
    ext y
    have hK : (uniqueInfiniteComponent hu).supp.Infinite := hu.exists.choose_spec
    constructor
    · rintro ⟨hy, hinf⟩
      refine ⟨?_, hy⟩
      exact hu.unique hinf hK
    · rintro ⟨hyK, hy⟩
      refine ⟨hy, ?_⟩
      have h1 : (openGraph ω).connectedComponentMk y = uniqueInfiniteComponent hu := hyK
      change ((openGraph ω).connectedComponentMk y).supp.Infinite
      rw [h1]
      exact hK
  have hXeq : X m k ω = |(((uniqueInfiniteComponent hu).supp ∩ triadicCube d m k).ncard : ℝ)
      / (3 : ℝ) ^ (d * m) - θ| := by
    simp only [hXdef, hcount, ncard_triadicCube, Nat.cast_pow, Nat.cast_ofNat]
  rw [hXeq] at hX
  have h1 := (abs_lt.1 hX).1
  have h2 : θ / 2 < (((uniqueInfiniteComponent hu).supp ∩ triadicCube d m k).ncard : ℝ)
      / (3 : ℝ) ^ (d * m) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

end RigidityAllD

#print axioms RigidityAllD.densityAS
