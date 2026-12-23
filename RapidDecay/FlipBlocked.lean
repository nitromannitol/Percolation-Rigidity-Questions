/-
Closing a steep bond keeps it steep and blocks it (piece M11, for the configuration with the bond
closed). The vertex set of the infinite
component does not change. The gradient of each harmonic coordinate at the bond is multiplied by
`1 + r` with `r ≥ 0`. A harmonic function of the new configuration that vanishes on the set of the
source differs from a harmonic function of the old one by a multiple of the dipole potential, and
the orthogonality of the source then forces it to have no increment along the bond.
-/
import RapidDecay.PiecesMoments
import RapidDecay.PlaneAfterFlip

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

namespace FlipBlockedProof

variable {d : ℕ} {ω : Configuration d} {i : Fin d}

/-- A constant is a corrected plane of slope zero. -/
theorem isCorrectedPlane_const (C : OpenComponent ω) (c : ℝ) :
    IsCorrectedPlane C 0 (fun _ => c) := by
  refine ⟨(mem_harmonicGrowthSpace_iff C 1 _).mpr ⟨fun x => ?_, ?_⟩, fun ε hε => ?_⟩
  · simp [componentLaplacian]
  · exact componentL2Subpolynomial_const C 1 c
  · refine ⟨|c| / ε + 1, add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hε.le) one_pos,
      fun R hR x _ => ?_⟩
    have h0 : componentSlope C (0 : Fin d → ℝ) x = 0 := by simp [componentSlope]
    rw [h0, sub_zero]
    have h1 : |c| / ε ≤ R := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith

/-- Two corrected planes of one slope differ by a constant. -/
theorem plane_unique (C : OpenComponent ω) (hC : PlanesAt C) (o : C) (q : Fin d → ℝ)
    (l₁ l₂ : C → ℝ) (h₁ : IsCorrectedPlane C q l₁) (h₂ : IsCorrectedPlane C q l₂) :
    ∃ c : ℝ, ∀ x, l₁ x = l₂ x + c := by
  have key : ∀ l : C → ℝ, IsCorrectedPlane C q l →
      IsCorrectedPlane C q (fun x => l x - l o) ∧ (fun x => l x - l o) o = 0 := by
    intro l hl
    have h := isCorrectedPlane_add C hl (isCorrectedPlane_const C (-l o))
    rw [add_zero] at h
    exact ⟨h, sub_self _⟩
  have h := (hC.1 q o).unique (key l₁ h₁) (key l₂ h₂)
  refine ⟨l₁ o - l₂ o, fun x => ?_⟩
  have := congrFun h x
  linarith

/-- A harmonic function of the new configuration, corrected by the multiple of the dipole
potential, belongs to the same growth space before the bond is closed. -/
theorem carried_back (C : OpenComponent ω) (a b : C)
    (C' : OpenComponent (flipBond ω (dirBond a.val i)))
    (σ : C ≃ C') (hσ : ∀ x, (σ x).val = x.val)
    (hadj : (openGraph ω).Adj a.val b.val) (he2 : b.val = a.val + Pi.single i 1)
    (ψ : C' → ℝ) (hψ : IsPotential C' (dipole C' (σ a, σ b)) ψ)
    (hr : 0 ≤ ψ (σ a) - ψ (σ b)) (k : ℕ) (w : C' → ℝ) (hw : w ∈ harmonicGrowthSpace C' k) :
    (fun x => w (σ x) - (w (σ a) - w (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) * ψ (σ x))
      ∈ harmonicGrowthSpace C k := by
  set c := (w (σ a) - w (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) with hc
  have hw' := (mem_harmonicGrowthSpace_iff C' k w).mp hw
  have hharm : ∀ x, componentLaplacian C (fun z => w (σ z) - c * ψ (σ z)) x = 0 := fun x =>
    harmonic_sub_rankOne C a b C' σ hσ hadj he2 ψ hψ hr w hw'.1 x
  have hψ0 : VanishesAtInfinity C' ψ := hψ.2
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C, |c * ψ (σ x)| ≤ B := by
    have hfin1 := finite_lt_abs hψ0 one_pos
    refine ⟨|c| * (1 + ∑ y ∈ hfin1.toFinset, |ψ y|), ?_, fun x => ?_⟩
    · exact mul_nonneg (abs_nonneg _)
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hx : 1 < |ψ (σ x)|
      · have := Finset.single_le_sum (f := fun y => |ψ y|) (fun _ _ => abs_nonneg _)
          ((Set.Finite.mem_toFinset hfin1).mpr hx)
        linarith
      · have : 0 ≤ ∑ y ∈ hfin1.toFinset, |ψ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [not_lt.mp hx]
  have hball : ∀ R : ℝ, componentEuclideanBall C' 0 R
      = (componentEuclideanBall C 0 R).map σ.toEmbedding := by
    intro R
    ext y
    rw [Finset.mem_map_equiv, mem_componentEuclideanBall, mem_componentEuclideanBall,
      ← hσ (σ.symm y), σ.apply_symm_apply]
  have hL2 : ∀ R : ℝ, componentBallL2 C 0 R (fun x => w (σ x)) = componentBallL2 C' 0 R w := by
    intro R
    unfold componentBallL2
    rw [hball, Finset.sum_map, Finset.card_map]
    rfl
  have hgrow1 : componentL2Subpolynomial C k (fun x => w (σ x)) := by
    have := hw'.2
    unfold componentL2Subpolynomial
    exact this.congr fun R => congrArg _ (hL2 R).symm
  have hgrow2 : componentL2Subpolynomial C k (fun x => -(c * ψ (σ x))) := by
    unfold componentL2Subpolynomial
    have hbound : ∀ R : ℝ, componentBallL2 C 0 R (fun x => -(c * ψ (σ x))) ≤ B := by
      intro R
      unfold componentBallL2
      rw [Real.sqrt_le_left hB0]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
      rw [mul_comm, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
      rw [neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    have hlim : Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹ * B) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (α := ℝ) (n := k + 1) (Nat.succ_ne_zero k)).inv_tendsto_atTop
      simpa using this.mul_const B
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 0] with R hR
      exact componentL2_scaled_nonneg C k _ hR
    · filter_upwards [eventually_ge_atTop 0] with R hR
      exact mul_le_mul_of_nonneg_left (hbound R) (inv_nonneg.mpr (pow_nonneg hR _))
  refine (mem_harmonicGrowthSpace_iff C k _).mpr ⟨hharm, ?_⟩
  have hsplit : (fun x => w (σ x) - c * ψ (σ x))
      = (fun x => w (σ x)) + fun x => -(c * ψ (σ x)) := by
    funext x
    simp only [Pi.add_apply, sub_eq_add_neg]
  have hsum := componentL2Subpolynomial_add C k hgrow1 hgrow2
  rw [← hsplit] at hsum
  exact hsum

/-- The carried back corrected plane is a corrected plane of the same slope. -/
theorem carried_back_plane (C : OpenComponent ω) (a b : C)
    (C' : OpenComponent (flipBond ω (dirBond a.val i)))
    (σ : C ≃ C') (hσ : ∀ x, (σ x).val = x.val)
    (hadj : (openGraph ω).Adj a.val b.val) (he2 : b.val = a.val + Pi.single i 1)
    (ψ : C' → ℝ) (hψ : IsPotential C' (dipole C' (σ a, σ b)) ψ)
    (hr : 0 ≤ ψ (σ a) - ψ (σ b)) (q : Fin d → ℝ) (l' : C' → ℝ)
    (hl' : IsCorrectedPlane C' q l') :
    IsCorrectedPlane C q
      (fun x => l' (σ x) - (l' (σ a) - l' (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) * ψ (σ x)) := by
  refine ⟨carried_back C a b C' σ hσ hadj he2 ψ hψ hr 1 l' hl'.1, fun ε hε => ?_⟩
  set c := (l' (σ a) - l' (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) with hc
  have hψ0 : VanishesAtInfinity C' ψ := hψ.2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : C, |c * ψ (σ x)| ≤ B := by
    have hfin1 := finite_lt_abs hψ0 one_pos
    refine ⟨|c| * (1 + ∑ y ∈ hfin1.toFinset, |ψ y|), fun x => ?_⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hx : 1 < |ψ (σ x)|
    · have := Finset.single_le_sum (f := fun y => |ψ y|) (fun _ _ => abs_nonneg _)
        ((Set.Finite.mem_toFinset hfin1).mpr hx)
      linarith
    · have : 0 ≤ ∑ y ∈ hfin1.toFinset, |ψ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [not_lt.mp hx]
  obtain ⟨R₀, hR₀, hs⟩ := hl'.2 (ε / 2) (half_pos hε)
  refine ⟨max R₀ (2 * B / ε), lt_of_lt_of_le hR₀ (le_max_left _ _), fun R hR x hx => ?_⟩
  have hx' : σ x ∈ componentEuclideanBall C' 0 R := by
    rw [mem_componentEuclideanBall, hσ]
    rwa [mem_componentEuclideanBall] at hx
  have h1 := hs R ((le_max_left _ _).trans hR) (σ x) hx'
  have h2 : componentSlope C' q (σ x) = componentSlope C q x := by
    unfold componentSlope
    rw [hσ]
  have h3 : B ≤ ε / 2 * R := by
    have h4 : 2 * B / ε ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hε] at h4
    linarith
  rw [h2] at h1
  have h5 := abs_sub (l' (σ x) - componentSlope C q x) (c * ψ (σ x))
  show |l' (σ x) - c * ψ (σ x) - componentSlope C q x| ≤ ε * R
  rw [show l' (σ x) - c * ψ (σ x) - componentSlope C q x
    = l' (σ x) - componentSlope C q x - c * ψ (σ x) by ring]
  linarith [hB x]

/-- The statement for two components with the same vertex set. -/
theorem flipBlocked_components (C : OpenComponent ω) (e : C × C)
    (C' : OpenComponent (flipBond ω (dirBond e.1.val i)))
    (hadj : (openGraph ω).Adj e.1.val e.2.val) (he2 : e.2.val = e.1.val + Pi.single i 1)
    (hsupp : C'.supp = C.supp) (hinf' : C'.supp.Infinite) (hpl : PlanesAt C)
    (hpot : ∀ g : C' → ℝ, (Function.support g).Finite → ∃ v, IsPotential C' g v)
    (huniq : ∀ (f u v : C → ℝ), IsPotential C f u → IsPotential C f v → u = v)
    (Φ : Fin d → C → ℝ) (hΦ : IsHarmonicCoordinates C Φ) (t : ℝ) (i₀ : Fin d)
    (hi₀ : t ≤ |Φ i₀ e.1 - Φ i₀ e.2|)
    (m : ℕ) (D : Finset (Vertex d)) (f : Vertex d → ℝ) (u : C → ℝ)
    (hfD : ∀ x, x ∉ D → f x = 0)
    (horth : ∀ q ∈ harmonicGrowthSpace C m, (∑ᶠ x : C, f x.val * q x) = 0)
    (hu : IsPotential C (fun x => f x.val) u) (hne : u e.1 ≠ u e.2) :
    ∃ e' : C' × C', e'.1.val = e.1.val ∧ e'.2.val = e.2.val ∧
      (∀ Φ', IsHarmonicCoordinates C' Φ' → Steep Φ' t e') ∧ Blocked C' m D e' := by
  let σ : C ≃ C' := Equiv.setCongr hsupp.symm
  have hσ : ∀ x, (σ x).val = x.val := fun _ => rfl
  have hab : e.1 ≠ e.2 := fun h0 => hadj.ne (congrArg Subtype.val h0)
  have hfin_dip : (Function.support (dipole C' (σ e.1, σ e.2))).Finite := by
    refine (Set.toFinite {σ e.1, σ e.2}).subset fun x hx => ?_
    by_contra hx'
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx'
    exact hx (by
      unfold dipole
      dsimp only
      rw [if_neg hx'.1, if_neg hx'.2, sub_zero])
  obtain ⟨ψ, hψ⟩ := hpot (dipole C' (σ e.1, σ e.2)) hfin_dip
  have hr : 0 ≤ ψ (σ e.1) - ψ (σ e.2) :=
    dipolePotential_nonneg C' hinf' (σ e.1) (σ e.2) (σ.injective.ne hab) ψ hψ
  have h1r : (0 : ℝ) < 1 + (ψ (σ e.1) - ψ (σ e.2)) := by linarith
  refine ⟨(σ e.1, σ e.2), rfl, rfl, ?_, ?_⟩
  · -- the gradient of each coordinate is multiplied by `1 + r`
    intro Φ' hΦ'
    refine ⟨i₀, hi₀.trans ?_⟩
    have hm := carried_back_plane C e.1 e.2 C' σ hσ hadj he2 ψ hψ hr _ (Φ' i₀) (hΦ' i₀)
    obtain ⟨k, hk⟩ := plane_unique C hpl e.1 _ (Φ i₀) _ (hΦ i₀) hm
    have hgrad : Φ i₀ e.1 - Φ i₀ e.2
        = (Φ' i₀ (σ e.1) - Φ' i₀ (σ e.2)) / (1 + (ψ (σ e.1) - ψ (σ e.2))) := by
      rw [hk e.1, hk e.2]
      field_simp
      ring
    show |Φ i₀ e.1 - Φ i₀ e.2| ≤ |Φ' i₀ (σ e.1) - Φ' i₀ (σ e.2)|
    rw [hgrad, abs_div, abs_of_pos h1r]
    exact div_le_self (abs_nonneg _) (by linarith)
  · intro q hq hqD
    show q (σ e.1) = q (σ e.2)
    set g : C' → ℝ := fun x => f x.val with hg
    have hgfin : (Function.support g).Finite := by
      refine (D.finite_toSet.preimage Subtype.val_injective.injOn).subset fun x hx => ?_
      by_contra h0
      exact hx (hfD x.val h0)
    obtain ⟨u', hu'⟩ := hpot g hgfin
    have hu'' : IsPotential C' (fun x => (fun z : C => f z.val) (σ.symm x)) u' := by
      have : (fun x : C' => f (σ.symm x).val) = g := by
        funext x
        show f (σ.symm x).val = f x.val
        rw [← hσ (σ.symm x), σ.apply_symm_apply]
      rw [this]
      exact hu'
    obtain ⟨_, hgrad⟩ := potential_rankOne C e.1 e.2 C' σ hσ hadj he2 ψ hψ hr
      huniq
      (fun z => f z.val) u u' hu hu''
    have hinc : u' (σ e.1) - u' (σ e.2) ≠ 0 := by
      rw [hgrad]
      exact mul_ne_zero h1r.ne' (sub_ne_zero.mpr hne)
    have hsym : (∑ᶠ x : C', g x * ψ x) = u' (σ e.1) - u' (σ e.2) := by
      rw [potential_symm C' hinf' g (dipole C' (σ e.1, σ e.2)) u' ψ hgfin hfin_dip hu' hψ]
      have hs : (Function.support fun x => dipole C' (σ e.1, σ e.2) x * u' x)
          ⊆ (({σ e.1, σ e.2} : Finset C') : Set C') := by
        intro x hx
        by_contra hx'
        rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hx'
        refine hx ?_
        show dipole C' (σ e.1, σ e.2) x * u' x = 0
        unfold dipole
        dsimp only
        rw [if_neg hx'.1, if_neg hx'.2, sub_zero, zero_mul]
      have hne' : σ e.1 ≠ σ e.2 := σ.injective.ne hab
      rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_pair hne']
      unfold dipole
      dsimp only
      rw [if_pos rfl, if_neg hne', if_neg hne'.symm, if_pos rfl]
      ring
    set c := (q (σ e.1) - q (σ e.2)) / (1 + (ψ (σ e.1) - ψ (σ e.2))) with hc
    have h0 := horth _ (carried_back C e.1 e.2 C' σ hσ hadj he2 ψ hψ hr m q hq)
    rw [← hc] at h0
    have hzero : ∀ x : C, f x.val * q (σ x) = 0 := by
      intro x
      by_cases hx : x.val ∈ D
      · rw [hqD (σ x) hx, mul_zero]
      · rw [hfD _ hx, zero_mul]
    have htr : (∑ᶠ x : C', g x * ψ x) = ∑ᶠ x : C, f x.val * ψ (σ x) :=
      (finsum_comp_equiv σ (f := fun x : C' => g x * ψ x)).symm
    have hval : (∑ᶠ x : C, f x.val * (q (σ x) - c * ψ (σ x)))
        = -c * (u' (σ e.1) - u' (σ e.2)) := by
      have hfun : (fun x : C => f x.val * (q (σ x) - c * ψ (σ x)))
          = fun x => -c * (f x.val * ψ (σ x)) := by
        funext x
        linear_combination hzero x
      rw [← hsym, htr, hfun, mul_finsum]
    rw [hval] at h0
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact neg_eq_zero.mp h1
      · exact absurd h1 hinc
    rw [hc, div_eq_zero_iff] at hc0
    rcases hc0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 h1r.ne'

end FlipBlockedProof

open FlipBlockedProof

/-- M11: closing a steep bond with a nonzero increment of the potential leaves it steep and makes
it blocked. -/
theorem FlipBlocked_holds (d : ℕ) (_ : 3 ≤ d) : FlipBlocked d := by
  intro ω h e i hadj he2 h' hpl _ hpot Φ hΦ t ht hsteep m D f u _ hfD horth hu hne
  obtain ⟨i₀, hi₀⟩ := hsteep
  have hΦne : Φ i₀ e.1 ≠ Φ i₀ e.2 := by
    intro h0
    rw [h0, sub_self, abs_zero] at hi₀
    linarith
  have hsupp : (uniqueInfiniteComponent h').supp = (uniqueInfiniteComponent h).supp :=
    supp_flipBond_eq _ (uniqueInfiniteComponent_infinite h) (Φ i₀)
      (fun x => harmonic_of_plane_aux (hΦ i₀) x) e.1 e.2 i hadj he2 hΦne h'
  exact flipBlocked_components _ e _ hadj he2 hsupp (uniqueInfiniteComponent_infinite h') hpl
    hpot (fun f u v hu hv => potentialUnique_holds d ω h f u v hu hv) Φ hΦ t i₀ hi₀ m D f u
    hfD horth hu hne

end RigidityDecay

#print axioms RigidityDecay.FlipBlocked_holds
