import IntegerRigidity.Pieces
/-
Integer-valued harmonic functions on the percolation cluster.

Here: the order of the torsion group of restrictions tends to infinity. A real harmonic function
separating two vertices yields, through a rational linear functional and clearing denominators,
integer functions harmonic on every large box which separate them. The rational spans of the
restriction lattices decrease, hence are eventually constant, so one integer vector which
separates the two vertices has a nonzero multiple in every restriction lattice. Its first few
multiples then give distinct torsion classes, because divisibility of the differences at large
scales keeps them apart.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity

open LatticeProb.Percolation

private lemma finite_box {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (R : ℕ) :
    {y : C | y.val ∈ cube (0 : Vertex d) R}.Finite := by
  have h : (cube (0 : Vertex d) R).Finite := by
    refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-(R : ℤ)) R).subset fun y hy i _ => ?_
    have := hy i
    rw [Pi.zero_apply, sub_zero] at this
    exact Set.mem_Icc.mpr (abs_le.mp this)
  exact h.preimage Subtype.val_injective.injOn

private lemma neighbor_mem_cube {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) {R : ℕ}
    {x y : C} (hx : x.val ∈ innerCube (0 : Vertex d) R)
    (hy : y ∈ (componentGraph C).neighborFinset x) : y.val ∈ cube (0 : Vertex d) R := by
  rw [SimpleGraph.mem_neighborFinset] at hy
  have hadj : (openGraph ω).Adj x.val y.val := hy
  obtain ⟨h, -⟩ := hadj
  have h1 : latticeL1Dist x.val y.val = 1 := lattice_adj_iff_l1Dist.mp h
  intro i
  have h2 : |x.val i - y.val i| ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => |x.val j - y.val j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 := hx i
  rw [Pi.zero_apply, sub_zero] at h3 ⊢
  have h4 := abs_le.mp h2
  have h5 := abs_lt.mp h3
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- A real harmonic function separating two vertices gives integer ones on every large box. -/
private lemma exists_integer_harmonic {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    {a b : C} {Φ : C → ℝ} (hΦ : ∀ x, componentLaplacian C Φ x = 0) (hab : Φ a ≠ Φ b)
    {R : ℕ} (ha : a.val ∈ cube (0 : Vertex d) R) (hb : b.val ∈ cube (0 : Vertex d) R) :
    ∃ u : C → ℤ, HarmonicOnSet C (innerCube 0 R) (fun y => (u y : ℝ)) ∧ u b - u a ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (V := ℝ)
    (x := Φ b - Φ a) (sub_ne_zero.mpr hab.symm)
  set ψ : C → ℚ := fun y => φ (Φ y) with hψ
  set T : Finset C := (finite_box C R).toFinset with hT
  have hmemT : ∀ y : C, y ∈ T ↔ y.val ∈ cube (0 : Vertex d) R := fun y => by
    rw [hT, Set.Finite.mem_toFinset]
    rfl
  set D : ℕ := ∏ y ∈ T, (ψ y).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun y _ => (ψ y).den_ne_zero
  have hint : ∀ y : C, ∃ k : ℤ, y.val ∈ cube (0 : Vertex d) R → (k : ℚ) = D * ψ y := by
    intro y
    by_cases hy : y.val ∈ cube (0 : Vertex d) R
    · obtain ⟨c, hc⟩ : (ψ y).den ∣ D := Finset.dvd_prod_of_mem (fun z => (ψ z).den)
        ((hmemT y).mpr hy)
      refine ⟨c * (ψ y).num, fun _ => ?_⟩
      have h := Rat.den_mul_eq_num (ψ y)
      rw [hc]
      push_cast
      rw [← h]
      ring
    · exact ⟨0, fun h => absurd h hy⟩
  choose u hu using hint
  refine ⟨u, fun x hx => ?_, fun h => ?_⟩
  · have hxc : x.val ∈ cube (0 : Vertex d) R := fun i => (hx i).le
    have hψΔ : ∑ y ∈ (componentGraph C).neighborFinset x, (ψ y - ψ x) = 0 := by
      have h := congrArg φ (hΦ x)
      unfold componentLaplacian at h
      rw [map_sum, map_zero] at h
      simpa only [map_sub] using h
    have hsum : ∑ y ∈ (componentGraph C).neighborFinset x, ((u y : ℚ) - u x) = 0 := by
      rw [Finset.sum_congr rfl fun y hy => show (u y : ℚ) - u x = D * (ψ y - ψ x) by
        rw [hu y (neighbor_mem_cube C hx hy), hu x hxc]
        ring, ← Finset.mul_sum, hψΔ, mul_zero]
    change ∑ y ∈ (componentGraph C).neighborFinset x, ((u y : ℝ) - (u x : ℝ)) = 0
    exact_mod_cast hsum
  · have h1 : (u b : ℚ) - u a = D * (ψ b - ψ a) := by
      rw [hu b hb, hu a ha]
      ring
    have h2 : (u b : ℚ) - u a = 0 := by exact_mod_cast h
    rw [h2] at h1
    refine mul_ne_zero hD0 ?_ h1.symm
    simpa only [hψ, map_sub] using hφ

private def castVec (ι : Type*) : (ι → ℤ) →+ (ι → ℚ) where
  toFun v i := (v i : ℚ)
  map_zero' := by
    funext i
    simp
  map_add' v w := by
    funext i
    simp

private lemma castVec_injective (ι : Type*) : Function.Injective (castVec ι) := fun v w h => by
  funext i
  exact Int.cast_injective (congrFun h i : ((v i : ℚ)) = (w i : ℚ))

/-- A vector in the rational span of a lattice has a nonzero multiple in the lattice. -/
private lemma exists_smul_mem_of_mem_span {ι : Type*} (V : AddSubgroup (ι → ℤ)) (x : ι → ℚ)
    (hx : x ∈ Submodule.span ℚ (castVec ι '' (V : Set (ι → ℤ)))) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ v ∈ V, (m : ℚ) • x = castVec ι v := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨1, one_ne_zero, v, hv, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, V.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, v, hv, e⟩ := hx
    obtain ⟨n, hn, w, hw, f⟩ := hy
    refine ⟨m * n, mul_ne_zero hm hn, n • v + m • w,
      V.add_mem (V.zsmul_mem hv n) (V.zsmul_mem hw m), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ← e, ← f, ← Int.cast_smul_eq_zsmul ℚ n,
      ← Int.cast_smul_eq_zsmul ℚ m, smul_smul, smul_smul, smul_add, Int.cast_mul,
      mul_comm (n : ℚ)]
  | smul c x _ hx =>
    obtain ⟨m, hm, v, hv, e⟩ := hx
    refine ⟨m * c.den, mul_ne_zero hm (by exact_mod_cast c.den_ne_zero), c.num • v,
      V.zsmul_mem hv _, ?_⟩
    rw [map_zsmul, ← e, ← Int.cast_smul_eq_zsmul ℚ c.num, smul_smul, smul_smul, Int.cast_mul,
      Int.cast_natCast]
    congr 1
    rw [← Rat.mul_den_eq_num c]
    ring

/-- The order of the torsion group of restrictions tends to infinity. -/
theorem torsionPiece_holds (d : ℕ) : TorsionPiece d := by
  classical
  intro ω C r a b ha hb ⟨Φ, hΦ, hab⟩ hN
  set ι := {y : C // y.val ∈ cube (0 : Vertex d) r} with hι
  haveI : Finite ι := (finite_box C r).to_subtype
  set a' : ι := ⟨a, ha⟩ with ha'
  set b' : ι := ⟨b, hb⟩ with hb'
  set V : ℕ → AddSubgroup (ι → ℤ) := fun R => restrictionLattice C r R with hV
  have hVanti : ∀ R R' : ℕ, R ≤ R' → V R' ≤ V R := by
    intro R R' h
    refine AddSubgroup.closure_mono ?_
    rintro v ⟨u, hu, huv⟩
    refine ⟨u, fun y hy => hu y fun i => lt_of_lt_of_le (hy i) ?_, huv⟩
    exact_mod_cast h
  set W : ℕ → Submodule ℚ (ι → ℚ) := fun R =>
    Submodule.span ℚ (castVec ι '' (V R : Set (ι → ℤ))) with hW
  have hWanti : ∀ R R' : ℕ, R ≤ R' → W R' ≤ W R := fun R R' h =>
    Submodule.span_mono (Set.image_mono (hVanti R R' h))
  -- the rational spans are eventually constant
  have hstab : ∃ R₁, r ≤ R₁ ∧ ∀ R, R₁ ≤ R → W R₁ ≤ W R := by
    have hne : {m : ℕ | ∃ R, r ≤ R ∧ Module.finrank ℚ (W R) = m}.Nonempty :=
      ⟨_, r, le_rfl, rfl⟩
    obtain ⟨R₁, hR₁, hmin⟩ := Nat.sInf_mem hne
    refine ⟨R₁, hR₁, fun R hR => ?_⟩
    have h1 : Module.finrank ℚ (W R₁) ≤ Module.finrank ℚ (W R) := by
      rw [hmin]
      exact Nat.sInf_le ⟨R, hR₁.trans hR, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le (hWanti R₁ R hR) h1).ge
  obtain ⟨R₁, hR₁, hstab⟩ := hstab
  have hmono : ∀ {R : ℕ}, r ≤ R → ∀ y : C, y.val ∈ cube (0 : Vertex d) r →
      y.val ∈ cube (0 : Vertex d) R := by
    intro R h y hy i
    exact (hy i).trans (by exact_mod_cast h)
  -- an integer vector separating the two vertices
  obtain ⟨u, hu, huab⟩ := exists_integer_harmonic C hΦ hab (hmono hR₁ a ha) (hmono hR₁ b hb)
  set w : ι → ℤ := fun y => u y.val with hw
  have hwV : w ∈ V R₁ := AddSubgroup.subset_closure ⟨u, hu, fun _ => rfl⟩
  set δ : ℤ := w b' - w a' with hδ
  have hδ0 : δ ≠ 0 := huab
  have hmult : ∀ R, R₁ ≤ R → ∃ m : ℤ, m ≠ 0 ∧ m • w ∈ V R := by
    intro R hR
    have h1 : castVec ι w ∈ W R :=
      hstab R hR (Submodule.subset_span (Set.mem_image_of_mem _ hwV))
    obtain ⟨m, hm, v, hv, e⟩ := exists_smul_mem_of_mem_span (V R) _ h1
    have h2 : m • w = v := by
      apply castVec_injective ι
      rw [map_zsmul, ← e, Int.cast_smul_eq_zsmul]
    exact ⟨m, hm, h2 ▸ hv⟩
  rw [tendsto_atTop]
  intro M
  obtain ⟨q, hq, hqdvd⟩ := hN (M * δ.natAbs + 1)
  filter_upwards [hqdvd, eventually_ge_atTop R₁] with R hR hRR
  have hdvd : ∀ v ∈ V R, (q : ℤ) ∣ v b' - v a' := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v h =>
      obtain ⟨u, hu, huv⟩ := h
      rw [huv b', huv a']
      exact hR u hu
    | zero => simp
    | add x y _ _ hx hy =>
      have e : (x + y) b' - (x + y) a' = (x b' - x a') + (y b' - y a') := by
        simp only [Pi.add_apply]
        ring
      rw [e]
      exact dvd_add hx hy
    | neg x _ hx =>
      have e : (-x) b' - (-x) a' = -(x b' - x a') := by
        simp only [Pi.neg_apply]
        ring
      rw [e]
      exact (dvd_neg).mpr hx
  change M ≤ Nat.card (AddCommGroup.torsion ((ι → ℤ) ⧸ V R))
  set Qt := (ι → ℤ) ⧸ V R with hQt
  haveI : Module.Finite ℤ Qt := Module.Finite.iff_addGroup_fg.mpr inferInstance
  haveI : IsNoetherian ℤ Qt := isNoetherian_of_isNoetherianRing_of_finite ℤ Qt
  haveI : AddGroup.FG (AddCommGroup.torsion Qt) :=
    Module.Finite.iff_addGroup_fg.mp
      (inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule (AddCommGroup.torsion Qt))))
  haveI : Finite (AddCommGroup.torsion Qt) :=
    AddCommGroup.finite_of_fg_torsion _ fun x =>
      AddSubmonoid.isOfFinAddOrder_coe.mp x.2
  set π : (ι → ℤ) →+ Qt := QuotientAddGroup.mk' (V R) with hπ
  have hπ0 : ∀ v, π v = 0 ↔ v ∈ V R := fun v => QuotientAddGroup.eq_zero_iff v
  have htors : π w ∈ AddCommGroup.torsion Qt := by
    obtain ⟨m, hm, hmw⟩ := hmult R hRR
    change IsOfFinAddOrder (π w)
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    exact ⟨m, hm, by rw [← map_zsmul, hπ0]; exact hmw⟩
  let f : Fin M → AddCommGroup.torsion Qt := fun j =>
    ⟨((j : ℕ) : ℤ) • π w, AddSubgroup.zsmul_mem _ htors _⟩
  have hf : Function.Injective f := by
    intro j j' h
    have h1 : ((j : ℕ) : ℤ) • π w = ((j' : ℕ) : ℤ) • π w := congrArg Subtype.val h
    have h2 : (((j : ℕ) : ℤ) - (j' : ℕ)) • w ∈ V R := by
      rw [← hπ0, map_zsmul, sub_smul, h1, sub_self]
    have h3 := hdvd _ h2
    have e : ((((j : ℕ) : ℤ) - (j' : ℕ)) • w) b' - ((((j : ℕ) : ℤ) - (j' : ℕ)) • w) a'
        = (((j : ℕ) : ℤ) - (j' : ℕ)) * δ := by
      simp only [Pi.smul_apply, smul_eq_mul, hδ]
      ring
    rw [e] at h3
    have h4 : |(((j : ℕ) : ℤ) - (j' : ℕ)) * δ| < q := by
      have h5 : |((j : ℕ) : ℤ) - (j' : ℕ)| ≤ (M : ℤ) := by
        have := j.isLt
        have := j'.isLt
        exact abs_le.mpr ⟨by omega, by omega⟩
      have h6 : ((M * δ.natAbs + 1 : ℕ) : ℤ) ≤ q := by exact_mod_cast hq
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.natCast_natAbs] at h6
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right h5 (abs_nonneg δ)
      omega
    have h7 := Int.eq_zero_of_abs_lt_dvd h3 h4
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact Fin.ext (by omega)
    · exact absurd h8 hδ0
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_fin] at this

end IntegerRigidity
