/-
`CoverCount`: the number of points of a set which has few separated points at every
scale is at most a power of the logarithm. Nothing random occurs.
-/
import RapidDecay.CoverCountRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Classical

namespace RigidityDecay

open LatticeProb.Percolation

/-- A coordinate differs by at most the Euclidean distance. -/
theorem abs_coord_sub_le_vdist {d : ℕ} (x y : Vertex d) (i : Fin d) :
    |(x i : ℝ) - (y i : ℝ)| ≤ vdist x y := by
  unfold vdist
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (latticeEuclideanEmbedding x - latticeEuclideanEmbedding y) i

theorem vdist_self' {d : ℕ} (x : Vertex d) : vdist x x = 0 := dist_self _

/-- Lattice points in a ball. -/
theorem cardLeOfVdistLt (d : ℕ) : CardLeOfVdistLt d := by
  intro z r hr Y hY
  have hsub : Y ⊆ Fintype.piFinset fun i => Finset.Icc (z i - ⌊r⌋) (z i + ⌊r⌋) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_le.mp ((abs_coord_sub_le_vdist y z i).trans (hY y hy).le)
    have h1 : -⌊r⌋ ≤ y i - z i := by
      have : -(y i - z i) ≤ ⌊r⌋ := by
        rw [Int.le_floor]
        push_cast
        linarith [h.1]
      omega
    have h2 : y i - z i ≤ ⌊r⌋ := by
      rw [Int.le_floor]
      push_cast
      exact h.2
    rw [Finset.mem_Icc]
    omega
  have hfl : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by linarith)
  have hcard : (Fintype.piFinset fun i => Finset.Icc (z i - ⌊r⌋) (z i + ⌊r⌋)).card
      = (2 * ⌊r⌋ + 1).toNat ^ d := by
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin d, (Finset.Icc (z i - ⌊r⌋) (z i + ⌊r⌋)).card = (2 * ⌊r⌋ + 1).toNat := by
      intro i
      rw [Int.card_Icc]
      congr 1
      ring
    simp [this]
  have hn : (((2 * ⌊r⌋ + 1).toNat : ℕ) : ℝ) ≤ 3 * r := by
    have h0 : (((2 * ⌊r⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊r⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (((2 * ⌊r⌋ + 1).toNat : ℕ) : ℝ) = 2 * (⌊r⌋ : ℝ) + 1 := by exact_mod_cast h0
    rw [h1]
    linarith [Int.floor_le r]
  calc (Y.card : ℝ) ≤ (((2 * ⌊r⌋ + 1).toNat ^ d : ℕ) : ℝ) := by
        exact_mod_cast hcard ▸ Finset.card_le_card hsub
    _ = (((2 * ⌊r⌋ + 1).toNat : ℕ) : ℝ) ^ d := by push_cast; rfl
    _ ≤ (3 * r) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hn _

/-- One step of the covering. -/
theorem ballCountStep (d : ℕ) : BallCountStep d := by
  intro Z z₀ s t ht m K hsep hK
  set B := Z.filter fun y => vdist y z₀ < s with hB
  set S := B.powerset.filter fun Y => ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → t ≤ vdist y y' with hS
  have hSne : S.Nonempty := ⟨∅, by simp [hS]⟩
  obtain ⟨Y, hYS, hmax⟩ := S.exists_max_image Finset.card hSne
  rw [hS, Finset.mem_filter, Finset.mem_powerset] at hYS
  obtain ⟨hYB, hYsep⟩ := hYS
  have hYm : Y.card < m :=
    hsep Y (hYB.trans (Finset.filter_subset _ _))
      (fun y hy => (Finset.mem_filter.mp (hYB hy)).2) hYsep
  have hcover : B ⊆ Y.biUnion fun y' => Z.filter fun y => vdist y y' < t := by
    intro y hy
    rw [Finset.mem_biUnion]
    have hyZ : y ∈ Z := (Finset.mem_filter.mp hy).1
    by_contra hcon
    push Not at hcon
    have hfar : ∀ y' ∈ Y, t ≤ vdist y y' := by
      intro y' hy'
      by_contra h
      exact hcon y' hy' (Finset.mem_filter.mpr ⟨hyZ, not_le.mp h⟩)
    have hyY : y ∉ Y := by
      intro h
      have := hfar y h
      rw [vdist_self'] at this
      linarith
    have hins : insert y Y ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hy hYB, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha | ha <;>
        rcases Finset.mem_insert.mp hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha]; exact hfar b hb
      · rw [hb]
        have h := hfar a ha
        unfold vdist at h ⊢
        rwa [dist_comm]
      · exact hYsep a ha b hb hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hyY] at this
    omega
  calc ballCount Z z₀ s = B.card := rfl
    _ ≤ (Y.biUnion fun y' => Z.filter fun y => vdist y y' < t).card := Finset.card_le_card hcover
    _ ≤ Y.card * K :=
        Finset.card_biUnion_le_card_mul _ _ _ fun y' hy' =>
          hK y' (Finset.mem_filter.mp (hYB hy')).1
    _ ≤ m * K := Nat.mul_le_mul_right _ hYm.le

/-- The iteration of the covering step. -/
theorem ballCountIterate (d : ℕ) : BallCountIterate d := by
  intro Z m K hm ε T S hε hε1 hstep hbase n
  induction n with
  | zero =>
    intro s hs _ hn z hz
    rw [pow_zero, Real.rpow_one] at hn
    simpa using hbase z hz s hs hn
  | succ n ih =>
    intro s hs hsS hn z hz
    rcases le_or_gt s T with hsT | hsT
    · exact (hbase z hz s hs hsT).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hm))
    have hs0 : 0 ≤ s := by linarith
    set t := s ^ (1 - ε) with ht
    have ht1 : 1 ≤ t := Real.one_le_rpow hs (by linarith)
    have hts : t ≤ s := by
      have := Real.rpow_le_rpow_of_exponent_le hs (show 1 - ε ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have htn : t ^ ((1 - ε) ^ n) ≤ T := by
      rw [ht, ← Real.rpow_mul hs0, ← pow_succ']
      exact hn
    have h := ballCountStep d Z z s t (by linarith) m (m ^ n * K)
      (fun Y hY hball hsep => hstep z hz s hsT.le hsS Y hY hball hsep)
      (fun w hw => ih t ht1 (hts.trans hsS) htn w hw)
    rwa [← mul_assoc, ← pow_succ'] at h

private theorem tendsto_log_two_add :
    Tendsto (fun R : ℝ => Real.log (2 + R)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)

/-- The number of steps is of order `log log R`. -/
theorem existsSteps : ExistsSteps := by
  intro m ε A hm hε hε1 hA
  set c := -Real.log (1 - ε) with hc
  have hc0 : 0 < c := by
    have := Real.log_neg (show 0 < 1 - ε by linarith) (by linarith)
    linarith
  have hlogm : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hL := tendsto_log_two_add
  have hT : ∀ᶠ R : ℝ in atTop, 3 ≤ scaleT A R :=
    ((tendsto_rpow_atTop hA).comp hL).eventually_ge_atTop 3
  have hsmall : ∀ᶠ R : ℝ in atTop, scaleT A R ≤ 2 + R := by
    have h := (isLittleO_log_rpow_rpow_atTop A one_pos).bound one_pos
    have h' := (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).eventually h
    filter_upwards [h', eventually_ge_atTop (0 : ℝ)] with R hR hR0
    simp only [id_eq, Real.rpow_one, one_mul, Real.norm_eq_abs] at hR
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 + R by linarith)] at hR
    exact (le_abs_self _).trans hR
  have hev : ∀ᶠ R : ℝ in atTop, 1 ≤ scaleT A R ∧ scaleT A R ≤ 4 * R ∧
      ∃ n : ℕ, (4 * R) ^ ((1 - ε) ^ n) ≤ scaleT A R ∧
        (m : ℝ) ^ n ≤ Real.log (2 + R) ^ ((2 / c + 1) * Real.log m) := by
    filter_upwards [hT, hsmall, hL.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℝ)]
      with R h3 h2 hL3 hR1
    refine ⟨by linarith, by linarith, ⌈Real.log (Real.log (4 * R)) / c⌉₊, ?_⟩
    set L := Real.log (2 + R) with hLdef
    set n := ⌈Real.log (Real.log (4 * R)) / c⌉₊ with hndef
    have hexp : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have h4R : 1 < Real.log (4 * R) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have h4L : Real.log (4 * R) ≤ 2 * L := by
      have h : Real.log (4 * R) ≤ Real.log ((2 + R) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at h
      simpa using h
    have hll0 : 0 ≤ Real.log (Real.log (4 * R)) := Real.log_nonneg h4R.le
    have hlogL : 1 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hll : Real.log (Real.log (4 * R)) ≤ 2 * Real.log L := by
      have h1 : Real.log (Real.log (4 * R)) ≤ Real.log (2 * L) :=
        Real.log_le_log (by linarith) h4L
      have h2L : Real.log (2 * L) = Real.log 2 + Real.log L :=
        Real.log_mul (by norm_num) (by linarith)
      have h2' : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hnlow : Real.log (Real.log (4 * R)) ≤ n * c := by
      have := Nat.le_ceil (Real.log (Real.log (4 * R)) / c)
      rwa [div_le_iff₀ hc0] at this
    have hnup : (n : ℝ) ≤ (2 / c + 1) * Real.log L := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg hll0 hc0.le)
      have h2' : Real.log (Real.log (4 * R)) / c ≤ 2 * Real.log L / c :=
        div_le_div_of_nonneg_right hll hc0.le
      have h3' : 2 * Real.log L / c = 2 / c * Real.log L := by ring
      rw [← hndef] at h1
      nlinarith
    constructor
    · have hpow : (1 - ε) ^ n ≤ (Real.log (4 * R))⁻¹ := by
        have h1 : (1 - ε) ^ n = Real.exp (-(n * c)) := by
          rw [hc, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
        have h2' : (Real.log (4 * R))⁻¹ = Real.exp (-Real.log (Real.log (4 * R))) := by
          rw [Real.exp_neg, Real.exp_log (by linarith)]
        rw [h1, h2', Real.exp_le_exp]
        linarith
      have hmul : Real.log (4 * R) * (1 - ε) ^ n ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ Real.log (4 * R) by linarith)
        rwa [mul_inv_cancel₀ (by linarith : Real.log (4 * R) ≠ 0)] at h
      rw [Real.rpow_def_of_pos (by linarith)]
      exact (Real.exp_le_exp.mpr hmul).trans (by linarith)
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [Real.rpow_def_of_pos (by linarith : 0 < L)]
      have h1 : (m : ℝ) ^ n = Real.exp (n * Real.log m) := by
        rw [Real.exp_nat_mul, Real.exp_log hm0]
      rw [h1, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hnup hlogm
      linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  exact ⟨_, R₀, hR₀⟩

/-- The constant is absorbed. -/
theorem terminalLe : TerminalLe := by
  intro A B d _
  have hev : ∀ᶠ R : ℝ in atTop,
      Real.log (2 + R) ^ B * (3 * scaleT A R) ^ d ≤ Real.log (2 + R) ^ (B + A * d + 1) := by
    filter_upwards [tendsto_log_two_add.eventually_ge_atTop (max 1 ((3 : ℝ) ^ d))] with R hR
    set L := Real.log (2 + R) with hLdef
    have h1 : 1 ≤ L := (le_max_left _ _).trans hR
    have h3 : (3 : ℝ) ^ d ≤ L := (le_max_right _ _).trans hR
    have hL0 : 0 < L := by linarith
    have hpow : scaleT A R ^ d = L ^ (A * d) := by
      unfold scaleT
      rw [← hLdef, Real.rpow_mul_natCast hL0.le]
    rw [mul_pow, hpow, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have h0 : 0 ≤ L ^ B * L ^ (A * d) :=
      mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
    calc L ^ B * ((3 : ℝ) ^ d * L ^ (A * d)) = L ^ B * L ^ (A * d) * (3 : ℝ) ^ d := by ring
      _ ≤ L ^ B * L ^ (A * d) * L := mul_le_mul_of_nonneg_left h3 h0
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  exact ⟨R₀, hR₀⟩

/-- `CoverCount`. -/
theorem CoverCount_holds (d : ℕ) (_hd : 3 ≤ d) : CoverCount d :=
  coverCount_of d (cardLeOfVdistLt d) (ballCountStep d) (ballCountIterate d) existsSteps terminalLe

end RigidityDecay

#print axioms RigidityDecay.cardLeOfVdistLt
#print axioms RigidityDecay.ballCountStep
#print axioms RigidityDecay.ballCountIterate
#print axioms RigidityDecay.existsSteps
#print axioms RigidityDecay.terminalLe
#print axioms RigidityDecay.CoverCount_holds
