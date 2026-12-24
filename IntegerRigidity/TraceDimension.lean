import IntegerRigidity.CutR

/-!
The gradients, on the edges of a cube, of the functions harmonic inside it lie in a space whose
dimension is at most the number of boundary points. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

private lemma step_le_one {a b : Vertex d} (h : (nearestNeighborGraph d).Adj a b) (k : Fin d) :
    |b k - a k| ≤ 1 := by
  obtain ⟨i, h | h⟩ := h
  · rw [h]
    by_cases hk : k = i
    · subst hk
      simp [LatticeProb.unit]
    · simp [LatticeProb.unit, hk]
  · rw [h]
    by_cases hk : k = i
    · subst hk
      simp [LatticeProb.unit]
    · simp [LatticeProb.unit, hk]

/-- The boundary of the cube of radius `L` about the origin. -/
private noncomputable def bd (d L : ℕ) : Finset (Vertex d) :=
  (Finset.univ : Finset (Fin d)).biUnion fun i =>
    ({-(L : ℤ), (L : ℤ)} : Finset ℤ).biUnion fun σ =>
      Fintype.piFinset (Function.update (fun _ : Fin d => Finset.Icc (-(L : ℤ)) L) i {σ})

private lemma card_bd (L : ℕ) : (bd d L).card ≤ 2 * d * (2 * L + 1) ^ (d - 1) := by
  have hface : ∀ (i : Fin d) (σ : ℤ),
      (Fintype.piFinset (Function.update (fun _ : Fin d => Finset.Icc (-(L : ℤ)) L) i {σ})).card
        = (2 * L + 1) ^ (d - 1) := by
    intro i σ
    rw [Fintype.card_piFinset, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      Function.update_self, Finset.card_singleton, mul_one,
      Finset.prod_congr rfl (g := fun _ => 2 * L + 1) (fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Int.card_Icc]
        omega),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  unfold bd
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2 * (2 * L + 1) ^ (d - 1)) fun i _ => ?_).trans
    (le_of_eq ?_)
  · refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (g := fun _ => (2 * L + 1) ^ (d - 1)) (fun σ _ => hface i σ),
      Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

private lemma mem_bd {L : ℕ} {v : Vertex d} (hv : v ∈ cube (0 : Vertex d) L)
    (hni : v ∉ innerCube (0 : Vertex d) L) : v ∈ bd d L := by
  have hc : ∀ k, |v k| ≤ (L : ℤ) := fun k => by
    have h := hv k
    simpa using h
  obtain ⟨i, hi⟩ : ∃ i, ¬ |v i - (0 : Vertex d) i| < (L : ℤ) := not_forall.1 hni
  rw [Pi.zero_apply, sub_zero, not_lt] at hi
  have hi' : |v i| = (L : ℤ) := le_antisymm (hc i) hi
  unfold bd
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v i, ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (abs_eq (by positivity)).1 hi' with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [Fintype.mem_piFinset]
    intro k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Finset.mem_singleton]
    · rw [Function.update_of_ne hk, Finset.mem_Icc]
      exact abs_le.1 (hc k)

/-- The maximum principle on the part of an infinite cluster inside the cube. -/
private lemma nonpos_of_harmonic {ω : Configuration d} (C : OpenComponent ω)
    (hinf : C.supp.Infinite) (L : ℕ) (u : C → ℝ)
    (hu : HarmonicOnSet C (innerCube 0 L) u)
    (h0 : ∀ y : C, y.val ∈ cube (0 : Vertex d) L → y.val ∉ innerCube (0 : Vertex d) L → u y = 0)
    (y : C) (hy : y.val ∈ cube (0 : Vertex d) L) : u y ≤ 0 := by
  classical
  set Q : Finset (Vertex d) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(L : ℤ)) L with hQ
  have hQmem : ∀ v : Vertex d, v ∈ Q ↔ v ∈ cube (0 : Vertex d) L := by
    intro v
    rw [hQ, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    rw [Finset.mem_Icc, Pi.zero_apply, sub_zero, abs_le]
  set U : Vertex d → ℝ := fun v => if hv : v ∈ C.supp then u ⟨v, hv⟩ else 0 with hU
  have hUu : ∀ q : C, U q.val = u q := fun q => by
    rw [hU]
    exact dif_pos q.2
  set S : Finset (Vertex d) := Q.filter fun v => v ∈ C.supp with hS
  have hyS : y.val ∈ S := by
    rw [hS, Finset.mem_filter, hQmem]
    exact ⟨hy, y.2⟩
  obtain ⟨m, hmS, hmax⟩ := S.exists_max_image U ⟨_, hyS⟩
  refine (hUu y).symm.trans_le ((hmax _ hyS).trans (not_lt.1 fun hpos => ?_))
  rw [hS, Finset.mem_filter, hQmem] at hmS
  -- the maximum spreads along open paths as long as they stay strictly inside
  have hspread : ∀ (v w : Vertex d) (p : (openGraph ω).Walk v w), v ∈ C.supp →
      v ∈ innerCube (0 : Vertex d) L → U v = U m → w ∉ cube (0 : Vertex d) L → False := by
    intro v w p
    induction p with
    | nil => exact fun _ hin _ hout => hout fun k => (hin k).le
    | @cons v a w hva p ih =>
      intro hvC hin hval hout
      have haC : a ∈ C.supp := (C.mem_supp_congr_adj hva).1 hvC
      have hcube : ∀ b : Vertex d, (openGraph ω).Adj v b → b ∈ cube (0 : Vertex d) L := by
        intro b hb k
        have h1 := step_le_one (openGraph_le ω hb) k
        have h2 := hin k
        rw [Pi.zero_apply, sub_zero] at h2 ⊢
        have h3 := abs_add_le (b k - v k) (v k)
        rw [sub_add_cancel] at h3
        omega
      have haval : U a = U m := by
        have hlap := hu ⟨v, hvC⟩ hin
        unfold componentLaplacian at hlap
        have hle : ∀ z ∈ (componentGraph C).neighborFinset ⟨v, hvC⟩,
            u z - u ⟨v, hvC⟩ ≤ 0 := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          have hzS : z.val ∈ S := by
            rw [hS, Finset.mem_filter, hQmem]
            exact ⟨hcube _ hz, z.2⟩
          have h1 := hmax _ hzS
          rw [← hval, hUu] at h1
          have h2 : U v = u ⟨v, hvC⟩ := hUu ⟨v, hvC⟩
          rw [h2] at h1
          linarith
        have hzero : u ⟨a, haC⟩ - u ⟨v, hvC⟩ = 0 := by
          have hz : (⟨a, haC⟩ : C) ∈ (componentGraph C).neighborFinset ⟨v, hvC⟩ :=
            (SimpleGraph.mem_neighborFinset _ _ _).2 hva
          refine (Finset.sum_eq_zero_iff_of_nonpos hle).1 ?_ _ hz
          exact hlap
        have h1 : U a = u ⟨a, haC⟩ := hUu ⟨a, haC⟩
        have h2 : U v = u ⟨v, hvC⟩ := hUu ⟨v, hvC⟩
        rw [h1, ← hval, h2]
        linarith
      by_cases hain : a ∈ innerCube (0 : Vertex d) L
      · exact ih haC hain haval hout
      · have h1 : U a = 0 := by
          have h2 : U a = u ⟨a, haC⟩ := hUu ⟨a, haC⟩
          rw [h2]
          exact h0 ⟨a, haC⟩ (hcube a hva) hain
        linarith
  have hmin : m ∈ innerCube (0 : Vertex d) L := by
    by_contra hc
    have h1 : U m = u ⟨m, hmS.2⟩ := hUu ⟨m, hmS.2⟩
    rw [h1, h0 ⟨m, hmS.2⟩ hmS.1 hc] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨w, hwC, hwQ⟩ := hinf.exists_notMem_finset Q
  have hreach : (openGraph ω).Reachable m w := C.reachable_of_mem_supp hmS.2 hwC
  obtain ⟨p⟩ := hreach
  exact hspread m w p hmS.2 hmin rfl fun hc => hwQ ((hQmem w).2 hc)

theorem traceDimension_holds : TraceDimension := by
  intro d _ ω C hinf L _ I hI
  classical
  set H : Submodule ℝ (C → ℝ) :=
    { carrier := {u | HarmonicOnSet C (innerCube 0 L) u}
      zero_mem' := fun y _ => by simp [componentLaplacian]
      add_mem' := fun {u v} hu hv y hy => by
        have h : componentLaplacian C (u + v) y
            = componentLaplacian C u y + componentLaplacian C v y := by
          unfold componentLaplacian
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by simp only [Pi.add_apply]; ring
        rw [h, hu y hy, hv y hy, add_zero]
      smul_mem' := fun c u hu y hy => by
        have h : componentLaplacian C (c • u) y = c * componentLaplacian C u y := by
          unfold componentLaplacian
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h, hu y hy, mul_zero] } with hH
  set g : H →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun u e => u.1 e.1.2 - u.1 e.1.1
      map_add' := fun u v => by
        funext e
        simp only [Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c u => by
        funext e
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } with hg
  set ρ : H →ₗ[ℝ] (bd d L → ℝ) :=
    { toFun := fun u b => if h : b.1 ∈ C.supp then u.1 ⟨b.1, h⟩ else 0
      map_add' := fun u v => by
        funext b
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u => by
        funext b
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp } with hρ
  have hker : LinearMap.ker ρ ≤ LinearMap.ker g := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have h0 : ∀ y : C, y.val ∈ cube (0 : Vertex d) L → y.val ∉ innerCube (0 : Vertex d) L →
        u.1 y = 0 := by
      intro y hy hni
      have h1 := congrFun hu ⟨y.val, mem_bd hy hni⟩
      change (if h : y.val ∈ C.supp then u.1 ⟨y.val, h⟩ else 0) = 0 at h1
      rwa [dif_pos (show y.val ∈ C.supp from y.2)] at h1
    have hzero : ∀ y : C, y.val ∈ cube (0 : Vertex d) L → u.1 y = 0 := by
      intro y hy
      refine le_antisymm (nonpos_of_harmonic C hinf L u.1 u.2 h0 y hy) ?_
      have h1 := nonpos_of_harmonic C hinf L (-u).1 (-u).2
        (fun z hz hni => by
          change -(u.1 z) = 0
          rw [h0 z hz hni, neg_zero]) y hy
      change -(u.1 y) ≤ 0 at h1
      linarith
    funext e
    change u.1 e.1.2 - u.1 e.1.1 = 0
    obtain ⟨h1, h2, -⟩ := hI e.1 e.2
    rw [hzero _ h1, hzero _ h2, sub_zero]
  set φ : LinearMap.range ρ →ₗ[ℝ] (I → ℝ) :=
    ((LinearMap.ker ρ).liftQ g hker).comp ρ.quotKerEquivRange.symm.toLinearMap with hφ
  refine ⟨LinearMap.range φ, ?_, fun u hu => ?_⟩
  · refine (LinearMap.finrank_range_le φ).trans ((Submodule.finrank_le _).trans ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact card_bd L
  · refine ⟨⟨ρ ⟨u, hu⟩, LinearMap.mem_range_self ρ _⟩, ?_⟩
    rw [hφ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h : ρ.quotKerEquivRange.symm ⟨ρ ⟨u, hu⟩, LinearMap.mem_range_self ρ _⟩
        = Submodule.Quotient.mk ⟨u, hu⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk ρ ⟨u, hu⟩).symm
    rw [h]
    rfl

end IntegerRigidity.CutR
