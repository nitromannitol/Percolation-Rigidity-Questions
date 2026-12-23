/-
The first identity of the Carleman computation, integrated: the divergence of a compactly supported
field integrates to zero. The pointwise identity holds on `U`, and every term vanishes off the
support of `g`.
-/
import RigidityAllD.PIdentity1

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ} {U : Set (Rd d)} {f g ψ : Rd d → ℝ}

theorem contDiffOn_laplacian (hU : IsOpen U) (hf : ContDiffOn ℝ 4 f U) :
    ContDiffOn ℝ 2 (Δ f) U :=
  (ContDiffOn.sum fun j _ => contDiffOn_pd hU j
    (contDiffOn_pd (m := 3) hU j hf (by norm_num)) (by norm_num)).congr fun _ hy =>
      laplacian_eq_sum_pd hU hy (hf.of_le (by norm_num))

/-- A function which is smooth on `U` and vanishes near every point off a set `K ⊆ U` is smooth
everywhere. -/
theorem contDiff_of_contDiffOn_of_eventuallyEq_zero {n : ℕ∞ω} {F : Rd d → ℝ} {K : Set (Rd d)}
    (hU : IsOpen U) (hK : K ⊆ U) (h : ContDiffOn ℝ n F U)
    (h0 : ∀ x ∉ K, F =ᶠ[𝓝 x] fun _ => 0) : ContDiff ℝ n F := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact h.contDiffAt (hU.mem_nhds hx)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h0 x fun hk => hx (hK hk))

theorem integral_pd_eq_zero (i : Fin d) {F : Rd d → ℝ} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : ∫ x, pd i F x = 0 := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have h1 : Integrable (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : Rd d => (1 : ℝ)) (g := F) (v := EuclideanSpace.single i 1)
    (by simp) (by simpa using h1)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [pd] using h

theorem eventuallyEq_pd_zero (i : Fin d) {F : Rd d → ℝ} {x : Rd d}
    (h : F =ᶠ[𝓝 x] fun _ => 0) : pd i F =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp [pd, hy]

theorem integrated_of : PIdentity1 → PIntegrated := by
  intro hI d U ψ g τ hU hψ hg hgc hsupp
  have hg0 : ∀ x ∉ tsupport g, g =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 hx
  have ha0 : ∀ x ∉ tsupport g, ∀ i, pd i g =ᶠ[𝓝 x] fun _ => 0 := fun x hx i =>
    eventuallyEq_pd_zero i (hg0 x hx)
  have hΔg : ∀ x, Δ g x = ∑ i, pd i (pd i g) x := fun x =>
    laplacian_eq_sum_pd isOpen_univ (Set.mem_univ x) hg.contDiffOn
  have hp : ∀ i, ContDiffOn ℝ 3 (pd i ψ) U := fun i => contDiffOn_pd hU i hψ (by norm_num)
  have hgU : ContDiffOn ℝ 2 g U := hg.contDiffOn
  have ha : ∀ i, ContDiffOn ℝ 1 (pd i g) U := fun i => contDiffOn_pd hU i hgU (by norm_num)
  have hL : ContDiffOn ℝ 2 (Δ ψ) U := contDiffOn_laplacian hU hψ
  have hq : ∀ i, ContDiffOn ℝ 1 (pd i (Δ ψ)) U := fun i => contDiffOn_pd hU i hL (by norm_num)
  have hzero : ∀ x ∉ tsupport g,
      g x = 0 ∧ (∀ i, pd i g x = 0) ∧ Δ g x = 0 := by
    intro x hx
    refine ⟨(hg0 x hx).eq_of_nhds, fun i => (ha0 x hx i).eq_of_nhds, ?_⟩
    rw [hΔg]
    exact Finset.sum_eq_zero fun i _ => (eventuallyEq_pd_zero i (ha0 x hx i)).eq_of_nhds
  have hS0 : ∀ x ∉ tsupport g, opS τ ψ g x = 0 := fun x hx => by
    obtain ⟨h1, -, h3⟩ := hzero x hx
    simp [opS, h1, h3]
  have hA0 : ∀ x ∉ tsupport g, opA τ ψ g x = 0 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hzero x hx
    simp [opA, h1, h2]
  have hM0 : ∀ x ∉ tsupport g, mainTerm τ ψ g x = 0 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hzero x hx
    simp [mainTerm, h1, h2]
  have hF0 : ∀ i, ∀ x ∉ tsupport g, flux1 τ ψ g i =ᶠ[𝓝 x] fun _ => 0 := by
    intro i x hx
    filter_upwards [hg0 x hx, eventually_all.2 (ha0 x hx)] with y h1 h2
    simp [flux1, h1, h2]
  -- continuity of the three terms
  have glue : ∀ F : Rd d → ℝ, ContDiffOn ℝ 0 F U → (∀ x ∉ tsupport g, F x = 0) →
      Continuous F := by
    intro F hF h0
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hF.continuousOn.continuousAt (hU.mem_nhds hx)
    · have : F =ᶠ[𝓝 x] fun _ => 0 := by
        have hx' : x ∉ tsupport g := fun h => hx (hsupp h)
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx'] with y hy
        exact h0 y hy
      exact continuousAt_const.congr this.symm
  have c0 : ∀ {F : Rd d → ℝ} {n : ℕ∞ω}, ContDiffOn ℝ n F U → ContDiffOn ℝ 0 F U :=
    fun h => h.of_le zero_le
  have cg := c0 hgU
  have cp : ∀ i, ContDiffOn ℝ 0 (pd i ψ) U := fun i => c0 (hp i)
  have ca : ∀ i, ContDiffOn ℝ 0 (pd i g) U := fun i => c0 (ha i)
  have caa : ∀ i j, ContDiffOn ℝ 0 (pd i (pd j g)) U := fun i j =>
    contDiffOn_pd hU i (ha j) (by norm_num)
  have cP : ∀ i j, ContDiffOn ℝ 0 (pd i (pd j ψ)) U := fun i j =>
    contDiffOn_pd hU i (hp j) (by norm_num)
  have cL := c0 hL
  have cΔg : ContDiffOn ℝ 0 (Δ g) U :=
    (ContDiffOn.sum fun i _ => caa i i).congr fun y _ => hΔg y
  have cΔL : ContDiffOn ℝ 0 (Δ (Δ ψ)) U :=
    (ContDiffOn.sum fun i _ => contDiffOn_pd (m := 0) hU i (hq i) (by norm_num)).congr
      fun y hy => laplacian_eq_sum_pd hU hy hL
  have cS : Continuous (opS τ ψ g) := by
    refine glue _ ?_ hS0
    unfold opS
    exact cΔg.add ((contDiffOn_const.mul (ContDiffOn.sum fun i _ => (cp i).pow 2)).mul cg)
  have cA : Continuous (opA τ ψ g) := by
    refine glue _ ?_ hA0
    unfold opA
    exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ => (cp i).mul (ca i))).sub
      ((contDiffOn_const.mul cL).mul cg)
  have cM : Continuous (mainTerm τ ψ g) := by
    refine glue _ ?_ hM0
    unfold mainTerm
    refine ContDiffOn.sub (ContDiffOn.add ?_ ?_) ((contDiffOn_const.mul cΔL).mul (cg.pow 2))
    · exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((cP i j).mul (ca i)).mul (ca j))
    · exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((cP i j).mul (cp i)).mul (cp j))).mul (cg.pow 2)
  have cF : ∀ i, ContDiff ℝ 1 (flux1 τ ψ g i) := by
    intro i
    refine contDiff_of_contDiffOn_of_eventuallyEq_zero hU hsupp ?_ (hF0 i)
    have g1 : ContDiffOn ℝ 1 g U := hgU.of_le (by norm_num)
    have p1 : ∀ j, ContDiffOn ℝ 1 (pd j ψ) U := fun j => (hp j).of_le (by norm_num)
    have L1 : ContDiffOn ℝ 1 (Δ ψ) U := hL.of_le (by norm_num)
    unfold flux1
    refine ContDiffOn.sub (ContDiffOn.add (ContDiffOn.sub (ContDiffOn.add ?_ ?_) ?_) ?_) ?_
    · exact (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (p1 j).mul (ha j))).mul (ha i)
    · exact (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (ha j).pow 2)).mul (p1 i)
    · exact ((contDiffOn_const.mul g1).mul L1).mul (ha i)
    · exact (contDiffOn_const.mul (g1.pow 2)).mul (hq i)
    · exact ((contDiffOn_const.mul (ContDiffOn.sum fun j _ => (p1 j).pow 2)).mul
        (g1.pow 2)).mul (p1 i)
  have cdF : ∀ i, Continuous (pd i (flux1 τ ψ g i)) := fun i =>
    ((cF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sF : ∀ i, HasCompactSupport (flux1 τ ψ g i) := fun i =>
    HasCompactSupport.intro hgc fun x hx => (hF0 i x hx).eq_of_nhds
  -- integrability
  have iS : Integrable (fun x => opS τ ψ g x ^ 2) :=
    (cS.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun x hx => by simp [hS0 x hx])
  have iA : Integrable (fun x => opA τ ψ g x ^ 2) :=
    (cA.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun x hx => by simp [hA0 x hx])
  have iM : Integrable (mainTerm τ ψ g) :=
    cM.integrable_of_hasCompactSupport (HasCompactSupport.intro hgc hM0)
  have idF : ∀ i, Integrable (pd i (flux1 τ ψ g i)) := fun i =>
    (cdF i).integrable_of_hasCompactSupport ((sF i).fderiv_apply ℝ _)
  have iD : Integrable (fun x => ∑ i, pd i (flux1 τ ψ g i) x) :=
    integrable_finsetSum _ fun i _ => idF i
  have hD : ∫ x, ∑ i, pd i (flux1 τ ψ g i) x = 0 := by
    rw [integral_finsetSum _ fun i _ => idF i]
    exact Finset.sum_eq_zero fun i _ => integral_pd_eq_zero i (cF i) (sF i)
  have hpt : ∀ x, (opS τ ψ g x + opA τ ψ g x) ^ 2 =
      opS τ ψ g x ^ 2 + opA τ ψ g x ^ 2
        + (mainTerm τ ψ g x + ∑ i, pd i (flux1 τ ψ g i) x) := by
    intro x
    have h2 : 2 * opS τ ψ g x * opA τ ψ g x =
        mainTerm τ ψ g x + ∑ i, pd i (flux1 τ ψ g i) x := by
      by_cases hx : x ∈ U
      · exact hI d U ψ g τ hU hψ hgU x hx
      · have hx' : x ∉ tsupport g := fun h => hx (hsupp h)
        have : ∑ i, pd i (flux1 τ ψ g i) x = 0 :=
          Finset.sum_eq_zero fun i _ => (eventuallyEq_pd_zero i (hF0 i x hx')).eq_of_nhds
        rw [hS0 x hx', hM0 x hx', this]
        ring
    rw [← h2]
    ring
  have iSA : Integrable (fun x => opS τ ψ g x ^ 2 + opA τ ψ g x ^ 2) := iS.add iA
  have iMD : Integrable (fun x => mainTerm τ ψ g x + ∑ i, pd i (flux1 τ ψ g i) x) := iM.add iD
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add iSA iMD, integral_add iS iA,
    integral_add iM iD, hD, add_zero]

end RigidityAllD

#print axioms RigidityAllD.integrated_of
