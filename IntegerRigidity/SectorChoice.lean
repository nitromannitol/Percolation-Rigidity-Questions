/-
Rd2: one sector of directions of the gradient keeps a fixed fraction of the probability of the
density bound.
-/
import IntegerRigidity.GradField

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- On the good set of a bridge path the first edge is an open edge of the component. -/
lemma sc_first_edge {K : ℕ} {P : List (Vertex d)} {A B : Vertex d} (hP : IsBridgePath K P A B)
    (C : OpenComponent ω) (h0 : (0 : Vertex d) ∈ goodSet C K P) :
    P.getD 0 0 ∈ C.supp ∧ P.getD 1 0 ∈ C.supp := by
  obtain ⟨-, -, -, hchain, hcube, hinner, hlen, -⟩ := hP
  obtain ⟨hin, hmem⟩ := h0
  rw [zero_add] at hmem
  match P, hchain, hcube, hinner, hlen, hin, hmem with
  | p0 :: p1 :: p2 :: l, hchain, hcube, hinner, _, hin, hmem =>
    have hadj : (nearestNeighborGraph d).Adj p0 p1 := (List.isChain_cons_cons.mp hchain).1
    have h1 : p1 ∈ innerCube (0 : Vertex d) K := hinner p1 (by simp)
    have h := hin p0 p1 hadj (hcube p0 (by simp)) (hcube p1 (by simp)) (Or.inr h1)
    have hopen : (openGraph ω).Adj p0 p1 := by
      refine h.1 ?_
      rw [sub_zero, sub_zero]
      exact Or.inl (by simp)
    exact ⟨hmem, C.mem_supp_of_adj_mem_supp hmem hopen⟩

theorem sectorChoice_holds : SectorChoice := by
  classical
  intro hGF d _ p hs A B P hP hD V η hVne hVnet
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  obtain ⟨-, -, hgeq⟩ := hGF d p hs
  set μ := latticeBondLaw d p with hμ
  have hcor := Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
    d hd p hpc hp1
  obtain ⟨c₀, hc₀, C₂, hlow⟩ := hD
  have hVc : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  refine ⟨c₀, max C₂ 1, hc₀, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hlow, hP, eventually_gt_atTop 0] with K hK hPK hK0
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  set F : (Fin d → ℝ) → Set (Configuration d) := fun v0 =>
    {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
      (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
      c₀ / (K : ℝ) ^ d ≤ norm2 (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) ∧
      HasDirection (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) v0 η} with hF
  set E : Set (Configuration d) := {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
    ∀ Φ : uniqueInfiniteComponent h → ℝ,
      IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single 0 1) Φ →
      ∀ s t : uniqueInfiniteComponent h, s.val = (P K).getD 0 0 → t.val = (P K).getD 1 0 →
        c₀ / (K : ℝ) ^ d ≤ |Φ t - Φ s|} with hE
  have hsub : E ≤ᵐ[μ] (⋃ v0 ∈ V, F v0 : Set (Configuration d)) := by
    filter_upwards [hcor, hgeq] with ω hc hge hω
    obtain ⟨h, h0, hbig⟩ : ω ∈ E := hω
    set C := uniqueInfiniteComponent h with hC
    obtain ⟨hs0, hs1⟩ := sc_first_edge hPK C h0
    have hcp : rmPlanes ω := fun h' => (hc h').1
    obtain ⟨Φ, hΦ⟩ := rm_coords hcp h ⟨_, hs0⟩
    have hg : grad ω ((P K).getD 0 0) ((P K).getD 1 0)
        = fun i => Φ i ⟨_, hs1⟩ - Φ i ⟨_, hs0⟩ :=
      hge h Φ hΦ ⟨_, hs0⟩ ⟨_, hs1⟩
    set v := grad ω ((P K).getD 0 0) ((P K).getD 1 0) with hv
    have h0pos : (0 : Fin d) = (⟨0, by omega⟩ : Fin d) := rfl
    have h1 : c₀ / (K : ℝ) ^ d ≤ |v 0| := by
      rw [hg]
      exact hbig (Φ 0) (hΦ 0) ⟨_, hs0⟩ ⟨_, hs1⟩ rfl rfl
    have h2 : |v 0| ≤ norm2 v := by
      unfold norm2
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
    have h3 : 0 < norm2 v := lt_of_lt_of_le (div_pos hc₀ (pow_pos hKr d)) (h1.trans h2)
    have h4 : v ≠ 0 := by
      intro h5
      rw [h5] at h3
      simp [norm2] at h3
    have h6 : norm2 ((norm2 v)⁻¹ • v) = 1 := by
      have h7 : ∀ (t : ℝ), 0 ≤ t → ∀ x : Fin d → ℝ, norm2 (t • x) = t * norm2 x := by
        intro t ht x
        unfold norm2
        rw [show ∑ i, (t • x) i ^ 2 = t ^ 2 * ∑ i, x i ^ 2 by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow],
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
      rw [h7 _ (inv_nonneg.mpr h3.le), inv_mul_cancel₀ h3.ne']
    obtain ⟨v0, hv0, hclose⟩ := hVnet _ h6
    exact Set.mem_iUnion₂.mpr ⟨v0, hv0, h, h0, h1.trans h2, h4, hclose⟩
  obtain ⟨v0, hv0, hmax⟩ := V.exists_max_image (fun v0 => μ (F v0)) hVne
  refine ⟨v0, hv0, ?_⟩
  have h1 : μ E ≤ V.card * μ (F v0) := by
    refine (measure_mono_ae hsub).trans ((measure_biUnion_finset_le V F).trans ?_)
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hmax
  have h2 : ENNReal.ofReal (Real.exp (-(max C₂ 1 * (K : ℝ) ^ (d - 1)))) ≤ μ E := by
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hK
    exact neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hKr.le _))
  change _ ≤ μ (F v0)
  rw [ENNReal.ofReal_div_of_pos hVc, ENNReal.ofReal_natCast]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm (μ (F v0))]
  exact h2.trans h1

end IntegerRigidity.CutR
