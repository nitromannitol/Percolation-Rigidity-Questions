/-
`EnergyLower`, a part of the density piece: the energy of a corrected plane of slope `e_1` in the
cube of radius `K - 1` grows at least like `K ^ d`. The result is about Problem 1.4.

Route: the Poincaré inequality on balls of the infinite cluster replaces the ergodic theorem. On
the ball of radius `R` the plane differs from the coordinate `x_1` by at most `ε R`, few lattice
points have `x_1` in a slab of width `4 ε R`, and the ball has at least `R ^ d / C` cluster points.
So the variance of the plane is of order `R ^ 2`, and the energy of order `R ^ d`.
-/
import IntegerRigidity.CutD
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import Rigidity.Proofs.WeakPoincare.VeryGood
import LatticeProb.Prob.Percolation.CorrectedPlaneAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.WeakPoincare

variable {d : ℕ} {ω : Configuration d}

/-- Few lattice points of the box of radius `R` have their coordinate `i₀` within `t` of `a`. -/
lemma card_slab_le [NeZero d] (i₀ : Fin d) (U : Finset (Vertex d)) (a t R : ℝ) (ht : 0 ≤ t)
    (hR : 0 ≤ R) (hbox : ∀ x ∈ U, ∀ i, |(x i : ℝ)| ≤ R)
    (hslab : ∀ x ∈ U, |(x i₀ : ℝ) - a| ≤ t) :
    (U.card : ℝ) ≤ (2 * t + 1) * (2 * R + 1) ^ (d - 1) := by
  classical
  set I : Finset ℤ := Finset.Icc ⌈a - t⌉ ⌊a + t⌋ with hI
  set J : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋ with hJ
  have hIcard : (I.card : ℝ) ≤ 2 * t + 1 := by
    rw [hI, Int.card_Icc]
    have h1 := Int.floor_le (a + t)
    have h2 := Int.le_ceil (a - t)
    rcases le_total 0 (⌊a + t⌋ + 1 - ⌈a - t⌉) with h | h
    · have h3 : (((⌊a + t⌋ + 1 - ⌈a - t⌉).toNat : ℕ) : ℝ)
          = ((⌊a + t⌋ + 1 - ⌈a - t⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [h3]; push_cast; linarith
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  have hJcard : (J.card : ℝ) ≤ 2 * R + 1 := by
    have h0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.2 hR
    have h1 := Int.floor_le R
    rw [hJ, Int.card_Icc]
    have h3 : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - -⌊R⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊R⌋ + 1 - -⌊R⌋)
    rw [h3]; push_cast; linarith
  have hsub : U ⊆ Fintype.piFinset (fun i => if i = i₀ then I else J) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · subst hi
      have h := abs_le.1 (hslab x hx)
      rw [hI, Finset.mem_Icc]
      exact ⟨Int.ceil_le.2 (by linarith [h.1]), Int.le_floor.2 (by linarith [h.2])⟩
    · have h := abs_le.1 (hbox x hx i)
      rw [hJ, Finset.mem_Icc]
      refine ⟨?_, Int.le_floor.2 h.2⟩
      have : -x i ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith [h.1])
      omega
  have hcard : (Fintype.piFinset (fun i => if i = i₀ then I else J)).card
      = I.card * J.card ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      if_pos rfl]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => J.card)
      (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  calc (U.card : ℝ) ≤ ((I.card * J.card ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard
    _ = (I.card : ℝ) * (J.card : ℝ) ^ (d - 1) := by push_cast; ring
    _ ≤ (2 * t + 1) * (2 * R + 1) ^ (d - 1) :=
        mul_le_mul hIcard (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard _) (by positivity)
          (by linarith)

/-- A function within `ε R` of a coordinate, on a set with many points, has a large variance. -/
lemma variance_lower [NeZero d] (i₀ : Fin d) (U : Finset (Vertex d)) (u : Vertex d → ℝ)
    (ε R V : ℝ) (hε : 0 < ε) (hR : 1 ≤ R) (hεR : 1 ≤ ε * R)
    (hsmall : 5 * 3 ^ (d - 1) * ε ≤ V / 2) (hvol : V * R ^ d ≤ U.card)
    (hbox : ∀ x ∈ U, ∀ i, |(x i : ℝ)| ≤ R)
    (hslope : ∀ x ∈ U, |u x - (x i₀ : ℝ)| ≤ ε * R) :
    ε ^ 2 * R ^ 2 / 2 * U.card ≤ ∑ x ∈ U, (u x - finAvg U u) ^ 2 := by
  classical
  set a := finAvg U u with ha
  have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  have hd : d - 1 + 1 = d := by have := NeZero.ne d; omega
  set S := U.filter (fun x => |(x i₀ : ℝ) - a| ≤ 2 * ε * R) with hS
  have hScard : (S.card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have h1 := card_slab_le i₀ S a (2 * ε * R) R (by positivity) hR0
      (fun x hx => hbox x (Finset.mem_of_mem_filter x hx))
      (fun x hx => (Finset.mem_filter.1 hx).2)
    have h2 : 2 * (2 * ε * R) + 1 ≤ 5 * ε * R := by nlinarith
    have h3 : (2 * R + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * R ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h4 : (2 * (2 * ε * R) + 1) * (2 * R + 1) ^ (d - 1)
        ≤ (5 * 3 ^ (d - 1) * ε) * R ^ d := by
      refine (mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq ?_
      conv_rhs => rw [← hd]
      rw [pow_succ, Nat.add_sub_cancel]; ring
    have h5 : (5 * 3 ^ (d - 1) * ε) * R ^ d ≤ V / 2 * R ^ d :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    linarith
  have hfar : ∀ x ∈ U \ S, ε ^ 2 * R ^ 2 ≤ (u x - a) ^ 2 := by
    intro x hx
    obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.1 hx
    have h1 : 2 * ε * R < |(x i₀ : ℝ) - a| := by
      by_contra h
      exact hxS (Finset.mem_filter.2 ⟨hxU, not_lt.1 h⟩)
    have h2 := hslope x hxU
    have h3 : ε * R ≤ |u x - a| := by
      have h4 := abs_sub_le (x i₀ : ℝ) (u x) a
      rw [abs_sub_comm (x i₀ : ℝ) (u x)] at h4
      linarith
    have h5 := pow_le_pow_left₀ (mul_nonneg hε.le hR0) h3 2
    rwa [mul_pow, sq_abs] at h5
  have hcount : (U.card : ℝ) / 2 ≤ ((U \ S).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun x => |(x i₀ : ℝ) - a| ≤ 2 * ε * R) U)
    have h' : ((U \ S).card : ℝ) + (S.card : ℝ) = (U.card : ℝ) := by exact_mod_cast h
    linarith
  calc ε ^ 2 * R ^ 2 / 2 * U.card = (U.card : ℝ) / 2 * (ε ^ 2 * R ^ 2) := by ring
    _ ≤ ((U \ S).card : ℝ) * (ε ^ 2 * R ^ 2) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ _x ∈ U \ S, ε ^ 2 * R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ U \ S, (u x - a) ^ 2 := Finset.sum_le_sum hfar
    _ ≤ ∑ x ∈ U, (u x - a) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _

/-- The energy of the ball `B`, for an extension of `u` off the cluster, is at most the energy in
a cube which contains `B`. -/
lemma nbrEnergy_le_cubeEnergy (C : OpenComponent ω) (B : Finset (Vertex d)) (R : ℕ)
    (u : C → ℝ) (v : Vertex d → ℝ) (hv : ∀ x : C, v x.val = u x) (hBC : ∀ x ∈ B, x ∈ C.supp)
    (hBQ : ∀ x ∈ B, x ∈ cube (0 : Vertex d) R) :
    nbrEnergy ω B v ≤ cubeEnergy C R u := by
  classical
  set T : Set (C × C) := {e | (openGraph ω).Adj e.1.val e.2.val ∧ e.1.val ∈ cube (0 : Vertex d) R ∧
    e.2.val ∈ cube (0 : Vertex d) R} with hT
  have hcube : (cube (0 : Vertex d) R).Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-(R : ℤ)) R)
      (fun _ => Set.finite_Icc _ _)) fun y hy i _ => ?_
    have h := hy i
    rw [Pi.zero_apply, sub_zero] at h
    exact abs_le.1 h
  have hTfin : T.Finite := by
    have h1 : {x : C | x.val ∈ cube (0 : Vertex d) R}.Finite :=
      hcube.preimage Subtype.val_injective.injOn
    exact (h1.prod h1).subset fun e he => ⟨he.2.1, he.2.2⟩
  have henergy : cubeEnergy C R u = ∑ e ∈ hTfin.toFinset, (u e.2 - u e.1) ^ 2 :=
    finsum_mem_eq_finite_toFinset_sum _ hTfin
  set P : Finset (Vertex d × Vertex d) :=
    (B ×ˢ B).filter (fun q => (openGraph ω).Adj q.1 q.2) with hP
  have hnbr : nbrEnergy ω B v = ∑ q ∈ P, (v q.2 - v q.1) ^ 2 := by
    unfold nbrEnergy
    rw [hP, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
  have himage : P ⊆ hTfin.toFinset.image (fun e => (e.1.val, e.2.val)) := by
    intro q hq
    rw [hP, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, hadj⟩ := hq
    refine Finset.mem_image.2 ⟨(⟨q.1, hBC _ h1⟩, ⟨q.2, hBC _ h2⟩), ?_, rfl⟩
    rw [hTfin.mem_toFinset]
    exact ⟨hadj, hBQ _ h1, hBQ _ h2⟩
  have hinj : Set.InjOn (fun e : C × C => (e.1.val, e.2.val)) hTfin.toFinset := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  rw [hnbr, henergy]
  refine (Finset.sum_le_sum_of_subset_of_nonneg himage fun _ _ _ => sq_nonneg _).trans_eq ?_
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun e _ => by rw [hv e.1, hv e.2]

/-- **D6.** The energy grows like the volume. -/
theorem energyLower_holds : EnergyLower := by
  intro d _ hd p hpc hp1
  obtain ⟨s₁, C₁, L₁, -, hC₁, hL₁, hpoin⟩ := clusterPoincare_holds hd p hpc hp1
  obtain ⟨s₂, C₂, L₂, -, hC₂, -, hgood⟩ := clusterGoodBalls_holds hd p hpc hp1
  obtain ⟨M₁, -, -, -, hM₁⟩ := hpoin 0
  obtain ⟨M₂, -, -, -, hM₂⟩ := hgood 0
  set ε : ℝ := C₂⁻¹ / (10 * 3 ^ (d - 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : 5 * 3 ^ (d - 1) * ε ≤ C₂⁻¹ / 2 := by
    rw [hε]
    refine le_of_eq ?_
    field_simp
    ring
  refine ⟨ε ^ 2 * C₂⁻¹ / (2 * C₁ ^ 2 * (2 * L₁) ^ d), by positivity, ?_⟩
  filter_upwards [hM₁, hM₂,
    Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
      d hd p hpc hp1] with ω h1 h2 hcorr
  by_cases h : HasUniqueInfiniteOpenComponent ω
  swap
  · exact Eventually.of_forall fun K h₀ => absurd h₀ h
  set C := uniqueInfiniteComponent h with hC
  obtain ⟨o₀, ho₀⟩ := C.nonempty_supp
  set o : C := ⟨o₀, ho₀⟩ with ho
  obtain ⟨Ψ, ⟨hΨ, -⟩, huniq⟩ := (hcorr h).1 (Pi.single 0 1) o
  obtain ⟨R₀, -, hslope⟩ := hΨ.2 ε hε0
  have hbig : ∀ M : ℝ, ∀ᶠ K : ℕ in atTop, M ≤ (K : ℝ) / (2 * L₁) := fun M => by
    have hL0 : (0 : ℝ) < 2 * L₁ := by linarith
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M * (2 * L₁))] with K hK
    rwa [le_div_iff₀ hL0]
  filter_upwards [hbig R₀, hbig (M₁ ω), hbig (M₂ ω), hbig 1, hbig (1 / ε),
    eventually_ge_atTop 2] with K hKR₀ hKM₁ hKM₂ hK1 hKε hK2
  intro h₀ Φ₀ hΦ₀
  change IsCorrectedPlane C (Pi.single 0 1) Φ₀ at hΦ₀
  change _ ≤ cubeEnergy C (K - 1) Φ₀
  set R : ℝ := (K : ℝ) / (2 * L₁) with hR
  have hR0 : 0 < R := zero_lt_one.trans_le hK1
  have hεR : 1 ≤ ε * R := by
    rw [div_le_iff₀' hε0] at hKε
    exact hKε
  have hLR : L₁ * R = (K : ℝ) / 2 := by
    rw [hR]; field_simp
  have hshift : ∀ x, Φ₀ x = Ψ x + Φ₀ o := by
    have h3 := isCorrectedPlane_sub C hΦ₀ (isCorrectedPlane_const C (Φ₀ o))
    rw [sub_zero] at h3
    have h4 := huniq (Φ₀ - fun _ => Φ₀ o) ⟨h3, by simp⟩
    intro x
    have h5 := congrFun h4 x
    simp only [Pi.sub_apply] at h5
    linarith
  classical
  set v : Vertex d → ℝ := fun x => if hx : x ∈ C.supp then Ψ ⟨x, hx⟩ else 0 with hvdef
  have hv : ∀ x : C, v x.val = Φ₀ x - Φ₀ o := by
    intro x
    have h6 : v x.val = Ψ x := dif_pos x.2
    rw [h6, hshift x]; ring
  set B := clusterBall C (0 : Vertex d) R with hB
  set BL := clusterBall C (0 : Vertex d) (L₁ * R) with hBL
  have hBsub : B ⊆ BL := clusterBall_mono (le_mul_of_one_le_left hR0.le hL₁)
  have hbox : ∀ x ∈ B, ∀ i, |(x i : ℝ)| ≤ R := by
    intro x hx i
    have h7 := abs_sub_le_latticeDist x 0 i
    have h8 := (mem_clusterBall.1 hx).2
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h7
    exact h7.trans h8.le
  have hslopeB : ∀ x ∈ B, |v x - (x 0 : ℝ)| ≤ ε * R := by
    intro x hx
    obtain ⟨hxC, hxR⟩ := mem_clusterBall.1 hx
    have h9 : (⟨x, hxC⟩ : C) ∈ componentEuclideanBall C 0 R := by
      rw [mem_componentEuclideanBall, dist_eq_norm]
      exact hxR
    have h10 := hslope R hKR₀ _ h9
    have h11 : componentSlope C (Pi.single 0 1) ⟨x, hxC⟩ = (x 0 : ℝ) := by
      unfold componentSlope
      rw [Finset.sum_eq_single (0 : Fin d)]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [h11] at h10
    have h12 : v x = Ψ ⟨x, hxC⟩ := dif_pos hxC
    rwa [h12]
  obtain ⟨hgoodball, -⟩ := h2 h R hKM₂
  have hvol : C₂⁻¹ * R ^ d ≤ (B.card : ℝ) := hgoodball.1
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hvol
  have hBLpos : (0 : ℝ) < BL.card :=
    hBpos.trans_le (by exact_mod_cast Finset.card_le_card hBsub)
  have hvar := variance_lower 0 B v ε R C₂⁻¹ hε0 hK1 hεR hsmall hvol hbox hslopeB
  have hP := h1 h R hKM₁ v
  change Real.sqrt ((∑ x ∈ B, (v x - finAvg B v) ^ 2) / B.card)
    ≤ C₁ * R * Real.sqrt (nbrEnergy ω BL v / BL.card) at hP
  set E := nbrEnergy ω BL v with hE
  have hE0 : 0 ≤ E := nbrEnergy_nonneg _ _ _
  -- square the Poincaré inequality
  have hsq : ε ^ 2 * R ^ 2 / 2 ≤ (C₁ * R) ^ 2 * (E / BL.card) := by
    have h13 : ε ^ 2 * R ^ 2 / 2 ≤ (∑ x ∈ B, (v x - finAvg B v) ^ 2) / B.card :=
      (le_div_iff₀ hBpos).2 hvar
    have h14 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)), Real.sq_sqrt (div_nonneg hE0 hBLpos.le)] at h14
    exact h13.trans h14
  have hElow : ε ^ 2 * BL.card ≤ 2 * C₁ ^ 2 * E := by
    have h15 : ε ^ 2 / 2 ≤ C₁ ^ 2 * (E / BL.card) := by
      have h16 : R ^ 2 * (ε ^ 2 / 2) ≤ R ^ 2 * (C₁ ^ 2 * (E / BL.card)) := by
        calc R ^ 2 * (ε ^ 2 / 2) = ε ^ 2 * R ^ 2 / 2 := by ring
          _ ≤ (C₁ * R) ^ 2 * (E / BL.card) := hsq
          _ = R ^ 2 * (C₁ ^ 2 * (E / BL.card)) := by ring
      exact le_of_mul_le_mul_left h16 (by positivity)
    rw [mul_div_assoc', le_div_iff₀ hBLpos] at h15
    linarith
  have hcube : E ≤ cubeEnergy C (K - 1) Φ₀ := by
    have h17 : cubeEnergy C (K - 1) Φ₀ = cubeEnergy C (K - 1) (fun x => Φ₀ x - Φ₀ o) := by
      unfold cubeEnergy
      exact finsum_mem_congr rfl fun e _ => by ring
    rw [h17]
    refine nbrEnergy_le_cubeEnergy C BL (K - 1) _ v hv
      (fun x hx => (mem_clusterBall.1 hx).1) (fun x hx i => ?_)
    have h18 := abs_sub_le_latticeDist x 0 i
    have h19 := (mem_clusterBall.1 hx).2
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h18
    have h20 : (|x i| : ℝ) < (K : ℝ) / 2 := by
      rw [← hLR]; exact_mod_cast h18.trans_lt h19
    have h21 : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have h22 : (|x i| : ℝ) < (K : ℝ) := by linarith
    have h23 : |x i| < (K : ℤ) := by exact_mod_cast h22
    rw [Pi.zero_apply, sub_zero]
    omega
  calc ε ^ 2 * C₂⁻¹ / (2 * C₁ ^ 2 * (2 * L₁) ^ d) * (K : ℝ) ^ d
      = ε ^ 2 * (C₂⁻¹ * R ^ d) / (2 * C₁ ^ 2) := by
        have h25 : (K : ℝ) ^ d = (2 * L₁) ^ d * R ^ d := by
          rw [← mul_pow, hR, mul_div_cancel₀ _ (by positivity : (2 * L₁ : ℝ) ≠ 0)]
        have h26 : (0 : ℝ) < (2 * L₁) ^ d := by positivity
        rw [h25]
        field_simp
    _ ≤ E := by
        rw [div_le_iff₀ (by positivity)]
        have h24 : C₂⁻¹ * R ^ d ≤ (BL.card : ℝ) :=
          hvol.trans (by exact_mod_cast Finset.card_le_card hBsub)
        calc ε ^ 2 * (C₂⁻¹ * R ^ d) ≤ ε ^ 2 * BL.card :=
              mul_le_mul_of_nonneg_left h24 (sq_nonneg _)
          _ ≤ E * (2 * C₁ ^ 2) := by linarith
    _ ≤ cubeEnergy C (K - 1) Φ₀ := hcube

end IntegerRigidity.CutD
