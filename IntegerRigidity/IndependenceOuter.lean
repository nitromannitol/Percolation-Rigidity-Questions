import IntegerRigidity.CutD

/-!
An event which does not see the interior bonds is independent of the values of finitely many of
them, also if the event is not measurable. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IntegerRigidity.CutD

open LatticeProb.Percolation

variable {d : ℕ}

/-- One bond takes a prescribed value with probability at least `min p (1 - p)`. -/
private lemma min_le_law_eval (p : unitInterval) (b : Bond d) (s : Bool) :
    ENNReal.ofReal (min (p : ℝ) (1 - (p : ℝ)))
      ≤ latticeBondLaw d p ((fun ω : Configuration d => ω b) ⁻¹' {s}) := by
  have hopen : latticeBondLaw d p ((fun ω : Configuration d => ω b) ⁻¹' {true})
      = ENNReal.ofReal (p : ℝ) := latticeBondLaw_open p b
  cases s with
  | true =>
    rw [hopen]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  | false =>
    have h : (fun ω : Configuration d => ω b) ⁻¹' {false}
        = ((fun ω : Configuration d => ω b) ⁻¹' {true})ᶜ := by
      ext ω
      simp
    rw [h, prob_compl_eq_one_sub (measurable_pi_apply b (measurableSet_singleton true)), hopen,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p.2.1]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem independenceOuter_holds : IndependenceOuter := by
  intro d p K O hO F hF σ
  classical
  set μ := latticeBondLaw d p with hμ
  set E : Set (Configuration d) := {ω | ∀ b ∈ F, ω b = σ b} with hE
  set fix : Configuration d → Configuration d := fun ω b => if b ∈ F then σ b else ω b with hfix
  set H : Set (Configuration d) := toMeasurable μ (O ∩ E) with hH
  set m : Bond d → MeasurableSpace (Configuration d) :=
    fun b => MeasurableSpace.comap (fun ω => ω b) inferInstance with hm
  have hle : ∀ b, m b ≤ (inferInstance : MeasurableSpace (Configuration d)) :=
    fun b => (measurable_pi_apply b).comap_le
  have hind : iIndep m μ := (latticeBondLaw_iIndepFun p).iIndep
  have hST : Disjoint ((↑F : Set (Bond d))ᶜ) (↑F : Set (Bond d)) := disjoint_compl_left
  have hI := indep_iSup_of_disjoint hle hind hST
  -- the hull, with the bonds of `F` set, does not see `F`
  have hfixm : @Measurable (Configuration d) (Configuration d)
      (⨆ b ∈ ((↑F : Set (Bond d))ᶜ), m b) inferInstance fix := by
    refine @measurable_pi_lambda (Configuration d) (Bond d) (fun _ => Bool)
      (⨆ b ∈ ((↑F : Set (Bond d))ᶜ), m b) _ fix fun b => ?_
    by_cases hb : b ∈ F
    · simp only [hfix, if_pos hb]
      exact measurable_const
    · simp only [hfix, if_neg hb]
      refine Measurable.of_comap_le ?_
      exact le_iSup₂ (f := fun b (_ : b ∈ ((↑F : Set (Bond d))ᶜ)) => m b) b hb
  have hH' : MeasurableSet[⨆ b ∈ ((↑F : Set (Bond d))ᶜ), m b] (fix ⁻¹' H) :=
    hfixm (measurableSet_toMeasurable _ _)
  have hEeq : E = ⋂ b ∈ F, (fun ω : Configuration d => ω b) ⁻¹' {σ b} := by
    ext ω
    simp [hE]
  have hE' : MeasurableSet[⨆ b ∈ (↑F : Set (Bond d)), m b] E := by
    rw [hEeq]
    refine Finset.measurableSet_biInter (m := ⨆ b ∈ (↑F : Set (Bond d)), m b) F fun b hb => ?_
    refine le_iSup₂ (f := fun b (_ : b ∈ (↑F : Set (Bond d))) => m b) b hb _ ?_
    exact ⟨{σ b}, measurableSet_singleton _, rfl⟩
  have hprod : μ (fix ⁻¹' H ∩ E) = μ (fix ⁻¹' H) * μ E := (Indep_iff _ _ μ).1 hI _ _ hH' hE'
  -- the event lies in the pulled back hull
  have hsub : O ⊆ fix ⁻¹' H := by
    intro ω hω
    have h1 : fix ω ∈ O := by
      refine (hO ω (fix ω) fun b hb => ?_).1 hω
      have hbF : b ∉ F := fun h => hb (hF b h)
      simp only [hfix, if_neg hbF]
    have h2 : fix ω ∈ E := fun b hb => by simp only [hfix, if_pos hb]
    exact subset_toMeasurable _ _ ⟨h1, h2⟩
  have hback : fix ⁻¹' H ∩ E ⊆ H := by
    rintro ω ⟨h1, h2⟩
    have h3 : fix ω = ω := by
      funext b
      by_cases hb : b ∈ F
      · simp only [hfix, if_pos hb]
        exact (h2 b hb).symm
      · simp only [hfix, if_neg hb]
    rw [Set.mem_preimage, h3] at h1
    exact h1
  have hlow : ENNReal.ofReal (min (p : ℝ) (1 - (p : ℝ)) ^ F.card) ≤ μ E := by
    have h1 : μ E = ∏ b ∈ F, μ ((fun ω : Configuration d => ω b) ⁻¹' {σ b}) := by
      rw [hEeq]
      exact (latticeBondLaw_iIndepFun p).measure_inter_preimage_eq_mul F
        (sets := fun b => {σ b}) fun _ _ => measurableSet_singleton _
    rw [h1, ENNReal.ofReal_pow (le_min p.2.1 (sub_nonneg.2 p.2.2)), ← Finset.prod_const]
    exact Finset.prod_le_prod' fun b _ => min_le_law_eval p b (σ b)
  calc μ O * ENNReal.ofReal (min (p : ℝ) (1 - (p : ℝ)) ^ F.card)
      ≤ μ (fix ⁻¹' H) * μ E := mul_le_mul' (measure_mono hsub) hlow
    _ = μ (fix ⁻¹' H ∩ E) := hprod.symm
    _ ≤ μ H := measure_mono hback
    _ = μ (O ∩ E) := measure_toMeasurable _

end IntegerRigidity.CutD
