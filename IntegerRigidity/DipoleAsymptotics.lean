/-
R5b: a dipole potential, suitably normalised, is close to the continuum dipole far from the
origin.  The potential is a difference of two Green columns with poles at the evaluation point.
The difference is telescoped along an open path, the Green gradient homogenization is applied to
every edge of the path, and the constants which depend on the path are absorbed into the random
scale.
-/
import IntegerRigidity.CutR
import Rigidity.Proofs.Assembly.ProvedDensity
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderOneHolds
import Rigidity.Proofs.S2.ContinuumGreen

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

/-- The gradient of the continuum Green function, with a positive constant. -/
lemma greenBar_grad (hd : 2 ≤ d) (κ : {a : ℝ // 0 < a}) :
    ∃ β : ℝ, 0 < β ∧ ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∀ i : Fin d,
      fderiv ℝ (Rigidity.Section2.greenBar d hd κ) v (EuclideanSpace.single i 1)
        = -(2 * β) * v i / ‖v‖ ^ d := by
  obtain ⟨Φ, β, hF, hΦ⟩ := Rigidity.Proofs.S2.greenBar_eq_radial hd κ
  have hβ : 0 < β := by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1 with he
    have hen : ‖e‖ = 1 := by simp [he]
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hen
      exact zero_ne_one hen
    have he2n : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, hen]; norm_num
    have he2 : (2 : ℝ) • e ≠ 0 := smul_ne_zero two_ne_zero he0
    have h1 : Φ 1 = Rigidity.Section2.greenBar d hd κ e := by rw [hF e he0, hen, one_pow]
    have h4 : Φ 4 = Rigidity.Section2.greenBar d hd κ ((2 : ℝ) • e) := by
      rw [hF _ he2, he2n]
      norm_num
    have hlt : Φ 4 < Φ 1 := by
      rw [h1, h4]
      unfold Rigidity.Section2.greenBar continuumGreen
      rw [dif_pos he0, dif_pos he2]
      have hκ := κ.2
      by_cases h2 : d = 2
      · rw [if_pos h2, if_pos h2]
        dsimp only
        rw [hen, he2n, Real.log_one, neg_zero, zero_div]
        apply div_neg_of_neg_of_pos
        · exact neg_neg_of_pos (Real.log_pos one_lt_two)
        · positivity
      · rw [if_neg h2, if_neg h2]
        dsimp only
        rw [hen, he2n]
        have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        have hK : 0 < Real.Gamma ((d : ℝ) / 2 - 1) /
            (4 * Real.rpow Real.pi ((d : ℝ) / 2) * κ.val) := by
          apply div_pos (Real.Gamma_pos_of_pos (by linarith))
          have : 0 < Real.rpow Real.pi ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
          positivity
        apply mul_lt_mul_of_pos_left _ hK
        show (2 : ℝ) ^ (2 - (d : ℝ)) < (1 : ℝ) ^ (2 - (d : ℝ))
        rw [Real.one_rpow]
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ
      (fun t => -β * t ^ (-((d : ℝ) / 2))) (show (1 : ℝ) < 4 by norm_num)
      (fun t ht => (hΦ t (lt_of_lt_of_le one_pos ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hΦ t (lt_trans one_pos ht.1))
    have hcpos : 0 < c ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos (lt_trans one_pos hc.1) _
    have hneg : (Φ 4 - Φ 1) / (4 - 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by norm_num)
    rw [← hslope] at hneg
    by_contra hcon
    push Not at hcon
    exact absurd hneg (not_lt.mpr (mul_nonneg (by linarith) hcpos.le))
  refine ⟨β, hβ, fun v hv i => ?_⟩
  rw [(Rigidity.Proofs.S2.hasFDerivAt_of_radial hF hΦ hv).fderiv]
  have hsq : (‖v‖ ^ 2) ^ (-((d : ℝ) / 2)) = (‖v‖ ^ d)⁻¹ := by
    rw [Rigidity.Proofs.S2.sq_rpow_neg_half _ (norm_nonneg v), Real.rpow_neg (norm_nonneg v),
      Real.rpow_natCast]
  have hin : (innerSL ℝ v) (EuclideanSpace.single i 1) = v i := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  simp only [smul_apply, hin, hsq, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The Euclidean norm of the cut -/

lemma norm2_eq_norm (v : Fin d → ℝ) :
    norm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold norm2
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

lemma norm2_nonneg (v : Fin d → ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma abs_le_norm2 (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ norm2 v :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma norm2_le_sum (v : Fin d → ℝ) : norm2 v ≤ ∑ i, |v i| := by
  unfold norm2
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (sq_abs _).symm)) ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

lemma norm2_sub_ge (v w : Fin d → ℝ) : norm2 v - norm2 w ≤ norm2 (v - w) := by
  simp only [norm2_eq_norm, WithLp.toLp_sub]
  exact norm_sub_norm_le _ _

lemma norm2_neg (v : Fin d → ℝ) : norm2 (-v) = norm2 v := by
  unfold norm2
  simp

lemma norm2_single (i : Fin d) : norm2 (Pi.single i (1 : ℝ)) = 1 := by
  have h : ∑ k, (Pi.single i (1 : ℝ) : Fin d → ℝ) k ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  unfold norm2
  rw [h, Real.sqrt_one]

lemma tendsto_norm2 : Tendsto (fun x : Vertex d => norm2 (re x)) cofinite atTop := by
  rw [tendsto_atTop]
  intro R
  rw [eventually_cofinite]
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈R⌉) ⌈R⌉)
    fun _ => Set.finite_Icc _ _) ?_
  intro x hx i _
  have hx' : norm2 (re x) < R := not_le.mp hx
  have h : |(x i : ℝ)| ≤ R := (abs_le_norm2 (re x) i).trans hx'.le
  have h' : |(x i : ℝ)| ≤ (⌈R⌉ : ℝ) := h.trans (Int.le_ceil R)
  rw [abs_le] at h'
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

lemma profile_single (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    profile c (Pi.single i 1) x = c * x i / norm2 x ^ d := by
  unfold profile
  congr 2
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma sum_mul_profile_single (c : ℝ) (A x : Fin d → ℝ) :
    ∑ i, A i * profile c (Pi.single i 1) x = profile c A x := by
  simp only [profile_single]
  unfold profile
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Moving the base point of the profile by a fixed vector costs a factor `1/|x|`. -/
lemma profile_shift (hd : 2 ≤ d) (hPC : ProfileCalculus) (c : ℝ) (i : Fin d)
    (z : Fin d → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin d → ℝ, 1 ≤ norm2 x → 4 * norm2 z ≤ norm2 x →
      |profile c (Pi.single i 1) (x - z) - profile c (Pi.single i 1) x|
        ≤ K / norm2 x ^ d := by
  obtain ⟨C, hC, hP⟩ := hPC d hd c
  refine ⟨C * norm2 z ^ 2 + ∑ k, C * |z k|, add_nonneg (mul_nonneg hC (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg hC (abs_nonneg _)), fun x hx hz => ?_⟩
  have hxz : (x - z) - x = -z := by abel
  have h := hP (Pi.single i 1) x (x - z) hx (by rw [hxz, norm2_neg]; linarith)
  obtain ⟨h1, _, h3⟩ := h
  rw [hxz, norm2_neg, norm2_single, mul_one] at h1
  have hn : 0 < norm2 x := lt_of_lt_of_le one_pos hx
  have hnd : 0 < norm2 x ^ d := pow_pos hn _
  have hstep : C * norm2 z ^ 2 / norm2 x ^ (d + 1) ≤ C * norm2 z ^ 2 / norm2 x ^ d :=
    div_le_div_of_nonneg_left (mul_nonneg hC (sq_nonneg _)) hnd
      (pow_le_pow_right₀ hx (Nat.le_succ d))
  have hlin : |∑ k, profileGrad c (Pi.single i 1) x k * ((x - z) k - x k)|
      ≤ (∑ k, C * |z k|) / norm2 x ^ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3k := h3 k
    rw [norm2_single, mul_one] at h3k
    have hk : (x - z) k - x k = -z k := by simp
    rw [abs_mul, hk, abs_neg, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h3k (abs_nonneg _)
  rw [add_div]
  have := abs_add_le (profile c (Pi.single i 1) (x - z) - profile c (Pi.single i 1) x
    - ∑ k, profileGrad c (Pi.single i 1) x k * ((x - z) k - x k))
    (∑ k, profileGrad c (Pi.single i 1) x k * ((x - z) k - x k))
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add (h1.trans hstep) hlin)

/-! ### The part -/

theorem dipoleAsymptotics_holds : DipoleAsymptotics := by
  intro hMST hPC hDC hDF hCB d _ p hs
  have hd : 2 ≤ d := hs.1
  obtain ⟨κ, hhom⟩ := Rigidity.Assembly.WithProvedDensity.green_gradient_homogenization
    d hd p hs.2.1 hs.2.2
    Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
    Rigidity.Assembly.EveryDimension.correctorQuantitativeInput_holds
    Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_holds
    Rigidity.Assembly.EveryDimension.supercriticalBondGreenQuantitative_holds
  obtain ⟨s, C, hs0, hC0, hM⟩ := hhom (1 / 8) (by norm_num)
  choose M hMm hM0 hMos hMae using hM
  obtain ⟨β, hβ, hgrad⟩ := greenBar_grad hd κ
  refine ⟨2 * β, 1, by linarith, one_pos, ?_⟩
  have hsmall := hMST d p s C hs0 hC0 M (fun y => ⟨hMm y, hM0 y, hMos y⟩)
  have hall := ae_all_iff.mpr hMae
  filter_upwards [hDC d p hs, hCB d p hs, hsmall, hall] with ω hcol hch hsm hhm
  intro h j a b _ _ Φ hΦ
  have hsub : SublinearConst ω := by
    have hadj : (nearestNeighborGraph d).Adj 0 (LatticeProb.unit (0 : Fin d)) :=
      ⟨0, Or.inl (by simp)⟩
    have hself : setBond (bondOfAdjacent hadj) (ω (bondOfAdjacent hadj)) ω = ω := by
      funext b'
      simp [setBond]
    have := (hch (bondOfAdjacent hadj) (ω (bondOfAdjacent hadj))).2
    rwa [hself] at this
  obtain ⟨⟨g, hg⟩, hrep⟩ := hcol h
  obtain ⟨w, hw⟩ := (hDF d ω hsub h a b).1
  obtain ⟨c', hc'⟩ := hrep g hg a b w hw
  have hw' : IsDipole (uniqueInfiniteComponent h) a b (fun x => w x - c') := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [← hw.1 x]
      unfold componentLaplacian
      exact Finset.sum_congr rfl fun y _ => by ring
    · obtain ⟨B, hB⟩ := hw.2
      exact ⟨B + |c'|, fun x => (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩
  refine ⟨fun x => w x - c', hw', ?_⟩
  have hnorm : Tendsto (fun x : (uniqueInfiniteComponent h) => norm2 (re x.val)) cofinite atTop :=
    tendsto_norm2.comp Subtype.val_injective.tendsto_cofinite
  -- the estimate for the increment of the columns between two cluster points
  let P : (uniqueInfiniteComponent h) → (uniqueInfiniteComponent h) → Prop := fun u v => ∃ K : ℝ, ∀ᶠ x : (uniqueInfiniteComponent h) in cofinite,
    |(g x v - g x u) - ∑ i, (Φ i v - Φ i u) * profile (2 * β) (Pi.single i 1) (re x.val)|
      ≤ K * norm2 (re x.val) ^ (5 / 8 - (d : ℝ))
  have hrefl : ∀ u, P u u := by
    intro u
    refine ⟨0, Eventually.of_forall fun x => ?_⟩
    simp
  have hsymm : ∀ u v, P u v → P v u := by
    rintro u v ⟨K, hK⟩
    refine ⟨K, hK.mono fun x hx => ?_⟩
    refine le_of_eq_of_le ?_ hx
    rw [← abs_neg]
    congr 1
    have : ∑ i, (Φ i u - Φ i v) * profile (2 * β) (Pi.single i 1) (re x.val)
        = -∑ i, (Φ i v - Φ i u) * profile (2 * β) (Pi.single i 1) (re x.val) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have htrans : ∀ u v t, P u v → P v t → P u t := by
    rintro u v t ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    refine ⟨K₁ + K₂, (h₁.and h₂).mono fun x hx => ?_⟩
    have hsum : ∑ i, (Φ i t - Φ i u) * profile (2 * β) (Pi.single i 1) (re x.val)
        = ∑ i, (Φ i v - Φ i u) * profile (2 * β) (Pi.single i 1) (re x.val)
          + ∑ i, (Φ i t - Φ i v) * profile (2 * β) (Pi.single i 1) (re x.val) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [add_mul, hsum]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hx.1 hx.2))
    congr 1
    ring
  have hedge : ∀ (z z' : (uniqueInfiniteComponent h)) (k : Fin d), (openGraph ω).Adj z.val z'.val →
      z'.val = z.val + LatticeProb.unit k → P z z' := by
    intro z z' k hopen hz'
    set D : Fin d → ℝ := fun i => Φ i z' - Φ i z with hD
    choose Kz hKz0 hKz using fun i => profile_shift hd hPC (2 * β) i (re z.val)
    refine ⟨C / (2 : ℝ) ^ (5 / 8 - (d : ℝ)) + ∑ i, |D i| * Kz i, ?_⟩
    have hsum1 : ∀ᶠ x : (uniqueInfiniteComponent h) in cofinite,
        M x.val ω < (∑ i, |(x.val i : ℝ)|) / 2 :=
      Subtype.val_injective.tendsto_cofinite.eventually hsm
    filter_upwards [hsum1, hnorm.eventually_ge_atTop (1 : ℝ),
      hnorm.eventually_ge_atTop (4 * norm2 (re z.val)),
      hnorm.eventually_ge_atTop (2 * ∑ i, |(z.val i : ℝ)|)] with x hMx h1 h4 h2
    set n : ℝ := norm2 (re x.val) with hn
    have hn0 : 0 < n := lt_of_lt_of_le one_pos h1
    set L : ℝ := ∑ i, |((z.val i - x.val i : ℤ) : ℝ)| with hL
    have hML : M x.val ω ≤ L := by
      have hx1 : n ≤ ∑ i, |(x.val i : ℝ)| := norm2_le_sum (re x.val)
      have htri : (∑ i, |(x.val i : ℝ)|) - (∑ i, |(z.val i : ℝ)|) ≤ L := by
        rw [hL, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        push_cast
        rw [abs_sub_comm (z.val i : ℝ)]
        exact abs_sub_abs_le_abs_sub _ _
      linarith
    have hvL : norm2 (re x.val - re z.val) ≤ L := by
      refine (norm2_le_sum _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      simp only [Pi.sub_apply, re]
      push_cast
      exact abs_sub_comm _ _
    have hhalf : n / 2 ≤ norm2 (re x.val - re z.val) := by
      have := norm2_sub_ge (re x.val) (re z.val)
      have := norm2_nonneg (re z.val)
      linarith
    have hL0 : 0 < L := lt_of_lt_of_le (by linarith) (hhalf.trans hvL)
    have hmain := hhm x.val h x.2 (g x) (hg x) Φ hΦ z hML
    have hk := (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ k)).trans hmain
    -- the right hand side
    have hrhs : C * Real.rpow L (-1 / 2 + 1 / 8) * Real.rpow L (1 - (d : ℝ))
        ≤ C / (2 : ℝ) ^ (5 / 8 - (d : ℝ)) * n ^ (5 / 8 - (d : ℝ)) := by
      have hexp : 5 / 8 - (d : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hmul : Real.rpow L (-1 / 2 + 1 / 8) * Real.rpow L (1 - (d : ℝ))
          = L ^ (5 / 8 - (d : ℝ)) := by
        show L ^ (-1 / 2 + 1 / 8 : ℝ) * L ^ (1 - (d : ℝ)) = _
        rw [← Real.rpow_add hL0]
        congr 1
        ring
      have hle : L ^ (5 / 8 - (d : ℝ)) ≤ (n / 2) ^ (5 / 8 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (hhalf.trans hvL) hexp
      rw [mul_assoc, hmul]
      refine (mul_le_mul_of_nonneg_left hle hC0.le).trans (le_of_eq ?_)
      rw [Real.div_rpow hn0.le (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    -- the left hand side
    have hzk : (openGraph ω).Adj z.val (z.val + LatticeProb.unit k) := hz' ▸ hopen
    have hfd : ∀ u : (uniqueInfiniteComponent h) → ℝ, Rigidity.Section2.forwardDiff (uniqueInfiniteComponent h) u z k = u z' - u z := by
      intro u
      unfold Rigidity.Section2.forwardDiff
      rw [dif_pos hzk]
      congr 1
      exact congrArg u (Subtype.ext hz'.symm)
    have hne : Rigidity.Section2.toReal z.val - Rigidity.Section2.toReal x.val ≠
        (0 : EuclideanSpace ℝ (Fin d)) := by
      intro h0
      have hxz : z.val = x.val := by
        funext i
        have := congrArg (fun t : EuclideanSpace ℝ (Fin d) => t i) h0
        simp [Rigidity.Section2.toReal, sub_eq_zero] at this
        exact_mod_cast this
      have : L = 0 := by
        rw [hL, hxz]
        simp
      linarith
    have hnv : ‖Rigidity.Section2.toReal z.val - Rigidity.Section2.toReal x.val‖
        = norm2 (re x.val - re z.val) := by
      rw [← norm2_neg, norm2_eq_norm]
      congr 1
      ext i
      simp [Rigidity.Section2.toReal, re]
    have hder : ∀ i : Fin d,
        fderiv ℝ (Rigidity.Section2.greenBar d hd κ)
            (Rigidity.Section2.toReal z.val - Rigidity.Section2.toReal x.val)
            (EuclideanSpace.single i 1)
          = profile (2 * β) (Pi.single i 1) (re x.val - re z.val) := by
      intro i
      rw [hgrad _ hne i, hnv, profile_single]
      congr 1
      simp [Rigidity.Section2.toReal, re]
      ring
    have hlhs : Rigidity.Section2.forwardDiff (uniqueInfiniteComponent h) (g x) z k
          - fderiv ℝ (Rigidity.Section2.greenBar d hd κ)
              (Rigidity.Section2.toReal z.val - Rigidity.Section2.toReal x.val)
              (EuclideanSpace.single k 1)
          - ∑ i, (Rigidity.Section2.forwardDiff (uniqueInfiniteComponent h) (Φ i) z k - if i = k then 1 else 0)
              * fderiv ℝ (Rigidity.Section2.greenBar d hd κ)
                  (Rigidity.Section2.toReal z.val - Rigidity.Section2.toReal x.val)
                  (EuclideanSpace.single i 1)
        = (g x z' - g x z)
          - ∑ i, D i * profile (2 * β) (Pi.single i 1) (re x.val - re z.val) := by
      simp only [hfd, hder, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hD]
      ring
    have hfirst : |(g x z' - g x z)
          - ∑ i, D i * profile (2 * β) (Pi.single i 1) (re x.val - re z.val)|
        ≤ C / (2 : ℝ) ^ (5 / 8 - (d : ℝ)) * n ^ (5 / 8 - (d : ℝ)) := by
      rw [← hlhs]
      exact hk.trans hrhs
    -- moving the base point of the profile back to `x`
    have hpow : 1 / n ^ d ≤ n ^ (5 / 8 - (d : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hsecond : |∑ i, D i * profile (2 * β) (Pi.single i 1) (re x.val - re z.val)
          - ∑ i, D i * profile (2 * β) (Pi.single i 1) (re x.val)|
        ≤ (∑ i, |D i| * Kz i) * n ^ (5 / 8 - (d : ℝ)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (hKz i (re x.val) h1 h4).trans ?_
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hpow (hKz0 i)
    rw [add_mul]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hfirst hsecond))
    congr 1
    simp only [hD]
    ring
  have hadjP : ∀ u v : (uniqueInfiniteComponent h), (componentGraph (uniqueInfiniteComponent h)).Adj u v → P u v := by
    intro u v huv
    have hopen : (openGraph ω).Adj u.val v.val := huv
    obtain ⟨hnn, _⟩ := hopen
    obtain ⟨k, hk⟩ := hnn
    have hk' : v.val = u.val + LatticeProb.unit k ∨ u.val = v.val + LatticeProb.unit k := by
      rcases hk with e | e
      · exact Or.inl e
      · exact Or.inr e
    rcases hk' with e | e
    · exact hedge u v k huv e
    · exact hsymm _ _ (hedge v u k ((openGraph ω).symm.symm _ _ huv) e)
  have hab : P a b := by
    have hreach : (componentGraph (uniqueInfiniteComponent h)).Reachable a b :=
      (uniqueInfiniteComponent_connected h).preconnected a b
    have hchain : ∀ v, Relation.ReflTransGen
        (componentGraph (uniqueInfiniteComponent h)).Adj a v → P a v := by
      intro v hv
      induction hv with
      | refl => exact hrefl a
      | tail _ hstep ih => exact htrans _ _ _ ih (hadjP _ _ hstep)
    exact hchain b ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach)
  obtain ⟨K, hK⟩ := hab
  have hfinal : ∀ᶠ x : (uniqueInfiniteComponent h) in cofinite,
      |(w x - c') - profile (2 * β) (fun i => Φ i b - Φ i a) (re x.val)|
        ≤ 1 * norm2 (re x.val) ^ (-((d : ℝ) - 3 / 4)) := by
    have hbig : ∀ᶠ x : (uniqueInfiniteComponent h) in cofinite, K ≤ norm2 (re x.val) ^ (1 / 8 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnorm).eventually_ge_atTop K
    filter_upwards [hK, hbig, hnorm.eventually_ge_atTop (1 : ℝ)] with x hx hKx h1
    have hn0 : 0 < norm2 (re x.val) := lt_of_lt_of_le one_pos h1
    have hwx : w x - c' = g x b - g x a := by rw [hc' x]; ring
    rw [hwx, ← sum_mul_profile_single, one_mul]
    refine hx.trans ((mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg hn0.le _)).trans
      (le_of_eq ?_))
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  rw [eventually_cofinite] at hfinal
  refine ⟨(∑ x ∈ hfinal.toFinset, norm2 (re x.val)) + 1, fun x hx => ?_⟩
  by_contra hcon
  have hmem : x ∈ hfinal.toFinset := hfinal.mem_toFinset.mpr hcon
  have := Finset.single_le_sum (f := fun x : (uniqueInfiniteComponent h) => norm2 (re x.val))
    (fun _ _ => norm2_nonneg _) hmem
  linarith

end IntegerRigidity.CutR
