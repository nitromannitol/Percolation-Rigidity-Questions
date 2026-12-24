/-
The density piece from its parts: the last part, `Assembly`, is proved here, so `DensityPiece`
follows from the ten other parts, which are hypotheses here and are proved in other files. The
result is about Problem 1.4.
-/
import IntegerRigidity.CutD
import Rigidity.Proofs.Percolation.WellConnected
import LatticeProb.Prob.Percolation.CorrectedPlaneAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-! ## Cubes and boundary vertices -/

/-- The lattice points of `Q_K`. -/
noncomputable def cubeFinset (d K : ℕ) : Finset (Vertex d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K

lemma mem_cubeFinset {K : ℕ} {x : Vertex d} : x ∈ cubeFinset d K ↔ ∀ i, |x i| ≤ (K : ℤ) := by
  simp [cubeFinset, abs_le]

lemma card_cubeFinset (d K : ℕ) : (cubeFinset d K).card = (2 * K + 1) ^ d := by
  have h : ((K : ℤ) + 1 + (K : ℤ)).toNat = 2 * K + 1 := by omega
  simp [cubeFinset, Fintype.card_piFinset, h]

lemma face_mem_cubeFinset {K : ℕ} {x : Vertex d} (h : FaceVertex K x) : x ∈ cubeFinset d K := by
  obtain ⟨i, hi, h'⟩ := h
  refine mem_cubeFinset.2 fun j => ?_
  by_cases hj : j = i
  · rw [hj, hi]
  · exact (h' j hj).le

lemma mid_mem_cubeFinset {K : ℕ} {x : Vertex d} (h : MidVertex K x) : x ∈ cubeFinset d K := by
  obtain ⟨_, i, hi, h'⟩ := h
  refine mem_cubeFinset.2 fun j => ?_
  by_cases hj : j = i
  · rw [hj, hi]
  · have := h' j hj
    omega

/-! ## The bonds which `InE1` fixes -/

/-- The unit step in direction `q`. -/
def stepVec (q : Fin d × Bool) : Vertex d :=
  if q.2 then Pi.single q.1 1 else -Pi.single q.1 1

lemma exists_stepVec {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y) :
    ∃ q : Fin d × Bool, y = x + stepVec q := by
  obtain ⟨j, hj | hj⟩ := h
  · have h1 : y = x + Pi.single j 1 := hj
    exact ⟨(j, true), by simpa [stepVec] using h1⟩
  · have h1 : x = y + Pi.single j 1 := hj
    refine ⟨(j, false), ?_⟩
    simp [stepVec, h1]

/-- The interior points of `Q_K` next to the boundary (and some more). -/
noncomputable def shellFinset (d K : ℕ) : Finset (Vertex d) :=
  (Finset.univ : Finset (Fin d × Bool)).biUnion fun q =>
    Fintype.piFinset (Function.update (fun _ => Finset.Ioo (-(K : ℤ)) K) q.1
      {if q.2 then (K : ℤ) - 1 else 1 - (K : ℤ)})

lemma card_shellFinset_le (d K : ℕ) : (shellFinset d K).card ≤ 2 * d * (2 * K) ^ (d - 1) := by
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ q ∈ (Finset.univ : Finset (Fin d × Bool)),
      (Fintype.piFinset (Function.update (fun _ => Finset.Ioo (-(K : ℤ)) K) q.1
        {if q.2 then (K : ℤ) - 1 else 1 - (K : ℤ)})).card ≤ (2 * K) ^ (d - 1) := by
    intro q _
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q.1),
      Function.update_self, Finset.card_singleton, one_mul]
    refine (Finset.prod_le_pow_card _ _ (2 * K) fun j hj => ?_).trans_eq ?_
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Int.card_Ioo]
      omega
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  simp [mul_comm 2 d]

/-- A neighbour in the interior of a boundary point of `Q_K` lies in the shell. -/
lemma mem_shellFinset {K : ℕ} {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y)
    (hx : x ∈ cube (0 : Vertex d) K) (hxi : x ∉ innerCube (0 : Vertex d) K)
    (hyi : y ∈ innerCube (0 : Vertex d) K) : y ∈ shellFinset d K := by
  simp only [innerCube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, not_forall, not_lt] at hxi hyi
  obtain ⟨i, hi⟩ := hxi
  have hiK : |x i| ≤ (K : ℤ) := by simpa using hx i
  have hclose : |x i - y i| ≤ 1 := by
    obtain ⟨j, hj | hj⟩ := h
    · have : y i = x i + (Pi.single j 1 : Vertex d) i := by rw [hj]; rfl
      rw [this, Pi.single_apply]
      split_ifs <;> simp
    · have : x i = y i + (Pi.single j 1 : Vertex d) i := by rw [hj]; rfl
      rw [this, Pi.single_apply]
      split_ifs <;> simp
  have hy := abs_lt.1 (hyi i)
  have hx' := abs_le.1 hiK
  have hc := abs_le.1 hclose
  have hcases : x i = (K : ℤ) ∨ x i = -(K : ℤ) := by
    rcases le_abs.1 hi with h1 | h1
    · left; omega
    · right; omega
  refine Finset.mem_biUnion.2 ⟨(i, decide (x i = (K : ℤ))), Finset.mem_univ _,
    Fintype.mem_piFinset.2 fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Finset.mem_singleton]
    by_cases hxK : x j = (K : ℤ)
    · simp only [hxK, decide_true, if_true]
      omega
    · simp only [hxK, decide_false, Bool.false_eq_true, if_false]
      omega
  · rw [Function.update_of_ne hj, Finset.mem_Ioo]
    exact abs_lt.1 (hyi j)

/-- `InE1` is implied by the values of at most `O(K^(d-1))` interior bonds. -/
lemma exists_fixed_bonds (hd : 2 ≤ d) {K : ℕ} (hK : 1 ≤ K) (P : List (Vertex d))
    (hlen : P.length ≤ 12 * d * K + 481) :
    ∃ (F : Finset (Bond d)) (σ : Bond d → Bool), (∀ b ∈ F, IsInteriorBond K b) ∧
      F.card ≤ 2 * d * (12 * d + 481 + 2 * d * 2 ^ (d - 1)) * K ^ (d - 1) ∧
      ∀ ω : Configuration d, (∀ b ∈ F, ω b = σ b) → InE1 K P ω 0 := by
  classical
  set V : Finset (Vertex d) := P.toFinset ∪ shellFinset d K with hV
  set T : Finset (Sym2 (Vertex d)) :=
    (V ×ˢ (Finset.univ : Finset (Fin d × Bool))).image
      (fun q => s(q.1, q.1 + stepVec q.2)) with hT
  set F : Finset (Bond d) :=
    (T.preimage Subtype.val Subtype.val_injective.injOn).filter (IsInteriorBond K) with hF
  refine ⟨F, fun b => decide (∃ x y, PathEdge P x y ∧ b.val = s(x, y)),
    fun b hb => (Finset.mem_filter.1 hb).2, ?_, ?_⟩
  · have h1 : F.card ≤ T.card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun b hb => Finset.mem_preimage.1 (Finset.mem_filter.1 hb).1)
        Subtype.val_injective.injOn
    have h2 : T.card ≤ V.card * (d * 2) := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
    have h3 : V.card ≤ (12 * d + 481 + 2 * d * 2 ^ (d - 1)) * K ^ (d - 1) := by
      have hKpow : K ≤ K ^ (d - 1) := Nat.le_self_pow (by omega) K
      have hPc : P.toFinset.card ≤ (12 * d + 481) * K ^ (d - 1) := by
        refine (List.toFinset_card_le P).trans (hlen.trans ?_)
        calc 12 * d * K + 481 ≤ (12 * d + 481) * K := by nlinarith
          _ ≤ (12 * d + 481) * K ^ (d - 1) := Nat.mul_le_mul_left _ hKpow
      have hSc : (shellFinset d K).card ≤ 2 * d * 2 ^ (d - 1) * K ^ (d - 1) := by
        refine (card_shellFinset_le d K).trans_eq ?_
        rw [mul_pow]
        ring
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add hPc hSc).trans_eq ?_)
      ring
    refine h1.trans (h2.trans ((Nat.mul_le_mul_right _ h3).trans_eq ?_))
    ring
  · intro ω hω x y hxy hx hy hin
    simp only [sub_zero]
    have hmem : x ∈ V ∨ y ∈ V → bondOfAdjacent hxy ∈ F := by
      intro h
      refine Finset.mem_filter.2 ⟨Finset.mem_preimage.2 (Finset.mem_image.2 ?_),
        x, y, hxy, rfl, hx, hy, hin⟩
      rcases h with h | h
      · obtain ⟨q, hq⟩ := exists_stepVec hxy
        refine ⟨(x, q), Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, ?_⟩
        show s(x, x + stepVec q) = s(x, y)
        rw [← hq]
      · obtain ⟨q, hq⟩ := exists_stepVec hxy.symm
        refine ⟨(y, q), Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, ?_⟩
        show s(y, y + stepVec q) = s(x, y)
        rw [← hq]
        exact Sym2.eq_swap
    have hpathV : ∀ v ∈ P, v ∈ V := fun v hv =>
      Finset.mem_union_left _ (List.mem_toFinset.2 hv)
    constructor
    · intro hpe
      have hxP : x ∈ P := by
        rcases hpe with h | h
        · exact (List.of_mem_zip h).1
        · exact List.mem_of_mem_tail (List.of_mem_zip h).2
      have hopen := hω _ (hmem (Or.inl (hpathV x hxP)))
      refine ⟨hxy, ?_⟩
      rw [hopen]
      exact decide_eq_true ⟨x, y, hpe, rfl⟩
    · intro hpe hor hadj
      have hV' : x ∈ V ∨ y ∈ V := by
        have hint : ∀ v ∈ P.tail.dropLast, v ∈ V := fun v hv =>
          hpathV v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
        rcases hor with h | h | h | h
        · exact Or.inr (Finset.mem_union_right _
            (mem_shellFinset hxy hx h (hin.resolve_left h)))
        · exact Or.inl (Finset.mem_union_right _
            (mem_shellFinset hxy.symm hy h (hin.resolve_right h)))
        · exact Or.inl (hint x h)
        · exact Or.inr (hint y h)
      have hval := hω _ (hmem hV')
      obtain ⟨h', ho⟩ := hadj
      have htrue : ω (bondOfAdjacent hxy) = true := ho
      rw [hval] at htrue
      obtain ⟨x', y', hpe', he⟩ := of_decide_eq_true htrue
      have he' : s(x, y) = s(x', y') := he
      rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpe hpe'
      · exact hpe (Or.symm hpe')

/-! ## The event of a pair -/

/-- The event of the pair `(x, c)`, as a property of the outer configuration. -/
def PairEvent [NeZero d] (K : ℕ) (x c : Vertex d) (η : Configuration d) : Prop :=
  GoodSample η ∧ ∃ h : HasUniqueInfiniteOpenComponent η,
    ∃ a b : uniqueInfiniteComponent h, a.val = x ∧ b.val = c ∧
      (∃ w : (openGraph η).Walk x c, w.length ≤ (8 * K + 1) ^ d) ∧
      ∀ Φ : uniqueInfiniteComponent h → ℝ,
        IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single 0 1) Φ → 1 ≤ |Φ b - Φ a|

/-- On a good sample with the energy bound and a path to the middle face, some pair occurs. -/
lemma exists_pairEvent [NeZero d] (h3 : ClusterCompare) (h4 : Potential) (h5 : Lemma41)
    (hd : 2 ≤ d) {K : ℕ} (hK : 1 ≤ K) {c6 : ℝ} (hc6 : 0 < c6)
    (hbig : 16 * (d : ℝ) * 2 ^ (d - 1) < c6 * K) {ω : Configuration d}
    (hg0 : GoodSample ω) (hg1 : GoodSample (outer K ω))
    (hen : ∀ (h₀ : HasUniqueInfiniteOpenComponent ω) (Φ₀ : uniqueInfiniteComponent h₀ → ℝ),
      IsCorrectedPlane (uniqueInfiniteComponent h₀) (Pi.single 0 1) Φ₀ →
      c6 * (K : ℝ) ^ d ≤ cubeEnergy (uniqueInfiniteComponent h₀) (K - 1) Φ₀)
    (hmid : ∃ c : Vertex d, MidVertex K c ∧ ∀ x : Vertex d, FaceVertex K x →
      ((openGraph (outer K ω)).connectedComponentMk x).supp.Infinite →
      ∃ w : (openGraph (outer K ω)).Walk x c, w.length ≤ (8 * K + 1) ^ d) :
    ∃ x c : Vertex d, FaceVertex K x ∧ MidVertex K c ∧ x ≠ c ∧
      PairEvent K x c (outer K ω) := by
  classical
  obtain ⟨h₀, hu₀, -⟩ := id hg0
  obtain ⟨h₁, hu₁, -⟩ := id hg1
  obtain ⟨z₀, hz₀⟩ := (uniqueInfiniteComponent_infinite h₀).nonempty
  obtain ⟨z₁, hz₁⟩ := (uniqueInfiniteComponent_infinite h₁).nonempty
  set o₁ : uniqueInfiniteComponent h₁ := ⟨z₁, hz₁⟩ with ho₁
  obtain ⟨Φ₀, ⟨hΦ₀, -⟩, -⟩ := hu₀ (Pi.single 0 1) ⟨z₀, hz₀⟩
  obtain ⟨Φ₁, ⟨hΦ₁, -⟩, -⟩ := hu₁ (Pi.single 0 1) o₁
  have hE := hen h₀ Φ₀ hΦ₀
  have hfin : {x : uniqueInfiniteComponent h₁ | FaceVertex K x.val}.Finite := by
    refine Set.Finite.subset
      (Set.Finite.preimage (f := fun x : uniqueInfiniteComponent h₁ => x.val)
        Subtype.val_injective.injOn (cubeFinset d K).finite_toSet)
      fun x hx => face_mem_cubeFinset hx
  have hbound := h5 h3 h4 d hd ω K hK hg0 hg1 h₀ h₁ Φ₀ Φ₁ hΦ₀ hΦ₁
  have hpos : 0 < c6 * (K : ℝ) ^ d := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  have hne : hfin.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h := hbound 0 0 fun x hx => by
      have : x ∈ hfin.toFinset := hfin.mem_toFinset.2 hx
      rw [hempty] at this
      simp at this
    simp at h
    linarith
  obtain ⟨xmin, hxmin, hmin⟩ := Finset.exists_min_image hfin.toFinset Φ₁ hne
  obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image hfin.toFinset Φ₁ hne
  have hosc : 2 ≤ Φ₁ xmax - Φ₁ xmin := by
    by_contra hcon
    rw [not_le] at hcon
    have h0 : 0 ≤ Φ₁ xmax - Φ₁ xmin := sub_nonneg.2 (hmin xmax hxmax)
    have h := hbound (Φ₁ xmin) (Φ₁ xmax) fun x hx =>
      ⟨hmin x (hfin.mem_toFinset.2 hx), hmax x (hfin.mem_toFinset.2 hx)⟩
    have hsq : (Φ₁ xmax - Φ₁ xmin) ^ 2 ≤ 4 := by nlinarith
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hbase : (0 : ℝ) ≤ 2 * (K : ℝ) - 1 := by linarith
    have hpow : (2 * (K : ℝ) - 1) ^ (d - 1) ≤ 2 ^ (d - 1) * (K : ℝ) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hbase (by linarith) _
    have hKd : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * K := by
      rw [← pow_succ]
      congr 1
      omega
    have hKpos : (0 : ℝ) < (K : ℝ) ^ (d - 1) := by positivity
    have h' : c6 * (K : ℝ) ^ d ≤
        4 * (d : ℝ) * (2 ^ (d - 1) * (K : ℝ) ^ (d - 1)) * 4 := by
      refine hE.trans (h.trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hsq (sq_nonneg _)
        (by positivity)
    have h'' : (c6 * K) * (K : ℝ) ^ (d - 1)
        ≤ (16 * (d : ℝ) * 2 ^ (d - 1)) * (K : ℝ) ^ (d - 1) := by
      rw [hKd] at h'
      nlinarith [h']
    exact absurd (le_of_mul_le_mul_right h'' hKpos) (not_le.2 hbig)
  obtain ⟨c, hcmid, hwalk⟩ := hmid
  have hreach : ∀ x : uniqueInfiniteComponent h₁, FaceVertex K x.val →
      c ∈ (uniqueInfiniteComponent h₁).supp ∧
      ∃ w : (openGraph (outer K ω)).Walk x.val c, w.length ≤ (8 * K + 1) ^ d := by
    intro x hx
    have hxC : (openGraph (outer K ω)).connectedComponentMk x.val
        = uniqueInfiniteComponent h₁ := x.property
    obtain ⟨w, hw⟩ := hwalk x.val hx (by rw [hxC]; exact uniqueInfiniteComponent_infinite h₁)
    exact ⟨(SimpleGraph.ConnectedComponent.sound w.reachable.symm).trans hxC, w, hw⟩
  have hfaceMin : FaceVertex K xmin.val := hfin.mem_toFinset.1 hxmin
  have hfaceMax : FaceVertex K xmax.val := hfin.mem_toFinset.1 hxmax
  set c' : uniqueInfiniteComponent h₁ := ⟨c, (hreach xmin hfaceMin).1⟩ with hc'
  obtain ⟨x, hface, hx⟩ : ∃ x : uniqueInfiniteComponent h₁, FaceVertex K x.val ∧
      1 ≤ |Φ₁ c' - Φ₁ x| := by
    by_cases h : 1 ≤ Φ₁ c' - Φ₁ xmin
    · exact ⟨xmin, hfaceMin, h.trans (le_abs_self _)⟩
    · refine ⟨xmax, hfaceMax, le_abs.2 (Or.inr ?_)⟩
      rw [not_le] at h
      linarith
  have hxc : x.val ≠ c := by
    intro h
    have : x = c' := Subtype.ext h
    rw [this, sub_self, abs_zero] at hx
    linarith
  refine ⟨x.val, c, hface, hcmid, hxc, hg1, h₁, x, c', rfl, rfl, (hreach x hface).2, ?_⟩
  intro Φ hΦ
  have hnorm : ∀ Ψ : uniqueInfiniteComponent h₁ → ℝ,
      IsCorrectedPlane (uniqueInfiniteComponent h₁) (Pi.single 0 1) Ψ →
      IsCorrectedPlane (uniqueInfiniteComponent h₁) (Pi.single 0 1) (Ψ - fun _ => Ψ o₁) := by
    intro Ψ hΨ
    simpa using isCorrectedPlane_sub _ hΨ (isCorrectedPlane_const _ (Ψ o₁))
  have heq : (Φ - fun _ => Φ o₁) = (Φ₁ - fun _ => Φ₁ o₁) :=
    (hu₁ (Pi.single 0 1) o₁).unique ⟨hnorm Φ hΦ, by simp⟩ ⟨hnorm Φ₁ hΦ₁, by simp⟩
  have h1 := congrFun heq c'
  have h2 := congrFun heq x
  simp only [Pi.sub_apply] at h1 h2
  have h3' : Φ c' - Φ x = Φ₁ c' - Φ₁ x := by linarith
  rw [h3']
  exact hx

/-! ## The assembly -/

/-- **D11.** -/
theorem assembly_holds : Assembly := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 d _ hd p hpc hp1 K₀ Pof hPof
  classical
  have hp0 : 0 < (p : ℝ) := (criticalProbability_nonneg d).trans_lt hpc
  set μ := latticeBondLaw d p with hμ
  have hgood : ∀ᵐ ω ∂μ, ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω) :=
    h2 h1 d hd p hpc hp1
  obtain ⟨c6, hc6, hen⟩ := h6 d hd p hpc hp1
  obtain ⟨cw, Cw, sw, hcw, hCw, hsw, hWC⟩ :=
    Rigidity.Percolation.wellConnected_input d hd p hpc hp1
  -- the energy bound from the scale `K` on
  set E : ℕ → Set (Configuration d) := fun K =>
    {ω | ∀ K' : ℕ, K ≤ K' → ∀ (h₀ : HasUniqueInfiniteOpenComponent ω)
      (Φ₀ : uniqueInfiniteComponent h₀ → ℝ),
      IsCorrectedPlane (uniqueInfiniteComponent h₀) (Pi.single 0 1) Φ₀ →
      c6 * (K' : ℝ) ^ d ≤ cubeEnergy (uniqueInfiniteComponent h₀) (K' - 1) Φ₀} with hEdef
  have hEmono : Monotone E := fun K L hKL ω h K' hK' => h K' (hKL.trans hK')
  have hEone : μ (⋃ K, E K) = 1 := by
    have h0 : μ (⋃ K, E K)ᶜ = 0 := by
      have h : ∀ᵐ ω ∂μ, ω ∈ ⋃ K, E K := by
        filter_upwards [hen] with ω hω
        obtain ⟨K, hK⟩ := eventually_atTop.1 hω
        exact Set.mem_iUnion.2 ⟨K, hK⟩
      exact h
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ K, E K) + μ (⋃ K, E K)ᶜ := by
          rw [← Set.union_compl_self (⋃ K, E K)]
          exact measure_union_le _ _
      _ = μ (⋃ K, E K) := by rw [h0, add_zero]
  have hEev : ∀ᶠ K in atTop, ENNReal.ofReal (3 / 4) ≤ μ (E K) := by
    have hlt : ENNReal.ofReal (3 / 4) < ⨆ K, μ (E K) := by
      rw [← hEmono.measure_iUnion, hEone, ENNReal.ofReal_lt_one]
      norm_num
    obtain ⟨K, hK⟩ := lt_iSup_iff.1 hlt
    filter_upwards [eventually_ge_atTop K] with L hL
    exact hK.le.trans (measure_mono (hEmono hL))
  -- well connected cubes
  have hWev : ∀ᶠ K : ℕ in atTop,
      μ {ω | ¬ IsWellConnected ω 0 (4 * K)} ≤ ENNReal.ofReal (1 / 4) := by
    have h : Tendsto (fun K : ℕ => Cw * Real.exp (-(cw * ((4 * K : ℕ) : ℝ) ^ sw)))
        atTop (𝓝 (Cw * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      refine Tendsto.const_mul_atTop hcw ((tendsto_rpow_atTop hsw).comp ?_)
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun K => by simp only [id_eq]; omega) tendsto_id)
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with K hK
    exact (hWC 0 (4 * K)).trans (ENNReal.ofReal_le_ofReal hK)
  -- the finite set of pairs
  set S : ℕ → Finset (Vertex d × Vertex d) := fun K =>
    (cubeFinset d K ×ˢ cubeFinset d K).filter
      (fun q => FaceVertex K q.1 ∧ MidVertex K q.2 ∧ q.1 ≠ q.2) with hS
  set O : ℕ → Vertex d × Vertex d → Set (Configuration d) := fun K q =>
    {ω | PairEvent K q.1 q.2 (outer K ω)} with hO
  set N : ℕ → ℕ := fun K => (2 * K + 1) ^ (2 * d) with hN
  have hNpos : ∀ K, (0 : ℝ) < (N K : ℝ) := fun K => by
    rw [hN]
    positivity
  have hbig : ∀ᶠ K : ℕ in atTop, 16 * (d : ℝ) * 2 ^ (d - 1) < c6 * K :=
    (Tendsto.const_mul_atTop hc6 tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hpair : ∀ᶠ K : ℕ in atTop, ∃ q ∈ S K,
      ENNReal.ofReal (1 / (2 * (N K : ℝ))) ≤ μ (O K q) := by
    filter_upwards [hEev, hWev, hbig, h8 h7 d hd, eventually_ge_atTop 1]
      with K hEK hWK hbK h8K hK
    have hnull : μ {ω | ¬ ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)} = 0 := hgood
    have hsub : E K ⊆ ((⋃ q ∈ S K, O K q) ∪ {ω | ¬ IsWellConnected ω 0 (4 * K)}) ∪
        {ω | ¬ ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)} := by
      intro ω hω
      by_cases hg : ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)
      swap
      · exact Or.inr hg
      by_cases hw : IsWellConnected ω 0 (4 * K)
      swap
      · exact Or.inl (Or.inr hw)
      refine Or.inl (Or.inl ?_)
      obtain ⟨x, c, hx, hc, hxc, hev⟩ := exists_pairEvent h3 h4 h5 hd hK hc6 hbK
        (hg K).1 (hg K).2 (hω K le_rfl) (h8K ω hw)
      refine Set.mem_iUnion₂.2 ⟨(x, c), ?_, hev⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨face_mem_cubeFinset hx, mid_mem_cubeFinset hc⟩, hx, hc, hxc⟩
    have hU : ENNReal.ofReal (1 / 2) ≤ μ (⋃ q ∈ S K, O K q) := by
      have h34 : ENNReal.ofReal (3 / 4)
          = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have h : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4)
          ≤ μ (⋃ q ∈ S K, O K q) + ENNReal.ofReal (1 / 4) := by
        rw [← h34]
        refine hEK.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
        rw [hnull, add_zero]
        exact (measure_union_le _ _).trans (by gcongr)
      exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h
    have hne : (S K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty] at hU
      simp at hU
    by_contra hcon
    push Not at hcon
    refine absurd ((hU.trans (measure_biUnion_finset_le _ _)).trans_lt
      (ENNReal.sum_lt_sum_of_nonempty hne hcon)) (not_lt.2 ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (S K).card ≤ N K := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_product, card_cubeFinset, hN]
      simp only
      rw [two_mul d, pow_add]
    have hcard' : ((S K).card : ℝ) ≤ (N K : ℝ) := by exact_mod_cast hcard
    have := hNpos K
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- choose a pair at every scale
  have hex : ∀ K : ℕ, ∃ q : Vertex d × Vertex d,
      (∃ q ∈ S K, ENNReal.ofReal (1 / (2 * (N K : ℝ))) ≤ μ (O K q)) →
      q ∈ S K ∧ ENNReal.ofReal (1 / (2 * (N K : ℝ))) ≤ μ (O K q) := by
    intro K
    by_cases h : ∃ q ∈ S K, ENNReal.ofReal (1 / (2 * (N K : ℝ))) ≤ μ (O K q)
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose q hq using hex
  have hq' : ∀ᶠ K : ℕ in atTop, q K ∈ S K ∧
      ENNReal.ofReal (1 / (2 * (N K : ℝ))) ≤ μ (O K (q K)) :=
    hpair.mono fun K h => hq K h
  refine ⟨fun K => (q K).1, fun K => (q K).2,
    hq'.mono fun K h => (Finset.mem_filter.1 h.1).2, ?_⟩
  -- the probability bound
  set ρ : ℝ := min (p : ℝ) (1 - (p : ℝ)) with hρ
  have hρ0 : 0 < ρ := lt_min hp0 (by linarith)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by linarith)
  set M : ℕ := 2 * d * (12 * d + 481 + 2 * d * 2 ^ (d - 1)) with hM
  set c₀ : ℝ := 1 / (12 * (d : ℝ) + 480 + 9 ^ d) with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  refine ⟨c₀, hc₀0, 1 + 4 * (d : ℝ) + M * (-Real.log ρ), ?_⟩
  filter_upwards [hq', eventually_ge_atTop (max K₀ 1)] with K hqK hKmax
  have hK₀ : K₀ ≤ K := (le_max_left _ _).trans hKmax
  have hK : 1 ≤ K := (le_max_right _ _).trans hKmax
  obtain ⟨hqS, hqμ⟩ := hqK
  obtain ⟨-, hface, hmid, hne⟩ := Finset.mem_filter.1 hqS
  set A : Vertex d := (q K).1 with hA
  set C : Vertex d := (q K).2 with hC
  set P : List (Vertex d) := Pof K A C with hP
  have hpath : IsBridgePath K P A C := hPof K hK₀ A C hface hmid hne
  have hlen : P.length ≤ 12 * d * K + 481 := hpath.2.2.2.2.2.2.2
  obtain ⟨F, σ, hFint, hFcard, hFE⟩ := exists_fixed_bonds hd hK P hlen
  have hinv : ∀ ω ω' : Configuration d, (∀ b, ¬ IsInteriorBond K b → ω b = ω' b) →
      (ω ∈ O K (q K) ↔ ω' ∈ O K (q K)) := by
    intro ω ω' h
    have : outer K ω = outer K ω' := by
      funext b
      unfold outer
      split_ifs with hb
      · rfl
      · exact h b hb
    simp only [hO, Set.mem_setOf_eq, this]
  have hind := h10 d p K (O K (q K)) hinv F hFint σ
  -- on the intersection the event of the density statement occurs
  set D : Set (Configuration d) := {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K P ∧
    ∀ Φ : uniqueInfiniteComponent h → ℝ,
      IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single 0 1) Φ →
      ∀ s t : uniqueInfiniteComponent h, s.val = P.getD 0 0 → t.val = P.getD 1 0 →
        c₀ / (K : ℝ) ^ d ≤ |Φ t - Φ s|} with hD
  have hsub : O K (q K) ∩ {ω | ∀ b ∈ F, ω b = σ b} ⊆
      D ∪ {ω | ¬ ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)} := by
    rintro ω ⟨hOω, hcyl⟩
    by_cases hg : ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)
    swap
    · exact Or.inr hg
    refine Or.inl ?_
    have hE1 : InE1 K P ω 0 := hFE ω hcyl
    obtain ⟨-, h₁, a, b, ha, hb, ⟨w, hw⟩, hΦ1⟩ := hOω
    obtain ⟨h₀, hu₀, -⟩ := id (hg K).1
    obtain ⟨h₁', hu₁, -⟩ := id (hg K).2
    obtain ⟨hAmem, hins⟩ := h9 h4 d hd ω K P A C hpath hE1 (hg K).1 (hg K).2 h₀ h₁ a b ha hb
      ((8 * K + 1) ^ d) ⟨w, hw⟩
    have hhead : P.getD 0 0 = A := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hpath.1]
      rfl
    refine ⟨h₀, ⟨hE1, ?_⟩, ?_⟩
    · rw [zero_add, hhead]
      exact hAmem
    intro Φ hΦ s t hs ht
    obtain ⟨Φ₁, ⟨hΦ₁, -⟩, -⟩ := hu₁ (Pi.single 0 1) a
    have h := hins Φ Φ₁ hΦ hΦ₁ s t hs ht
    refine le_trans ?_ h
    have h481 : 481 ≤ P.length := hpath.2.2.2.2.2.2.1
    have hlenR : ((P.length - 1 : ℕ) : ℝ) ≤ 12 * (d : ℝ) * K + 480 := by
      exact_mod_cast (show P.length - 1 ≤ 12 * d * K + 480 by omega)
    have hpos : (0 : ℝ) < ((P.length - 1 : ℕ) : ℝ) + (((8 * K + 1) ^ d : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((P.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < P.length - 1 by omega)
      positivity
    have hden : ((P.length - 1 : ℕ) : ℝ) + (((8 * K + 1) ^ d : ℕ) : ℝ)
        ≤ (12 * (d : ℝ) + 480 + 9 ^ d) * (K : ℝ) ^ d := by
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hKd : (K : ℝ) ≤ (K : ℝ) ^ d := le_self_pow₀ hK1 (by omega)
      have h1d : (1 : ℝ) ≤ (K : ℝ) ^ d := one_le_pow₀ hK1
      have hN9 : (((8 * K + 1) ^ d : ℕ) : ℝ) ≤ 9 ^ d * (K : ℝ) ^ d := by
        rw [← mul_pow, Nat.cast_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast
        linarith
      have h12 : 12 * (d : ℝ) * K ≤ 12 * (d : ℝ) * (K : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hKd (by positivity)
      linarith
    calc c₀ / (K : ℝ) ^ d = 1 / ((12 * (d : ℝ) + 480 + 9 ^ d) * (K : ℝ) ^ d) := by
          rw [hc₀, div_div]
      _ ≤ 1 / (((P.length - 1 : ℕ) : ℝ) + (((8 * K + 1) ^ d : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le hpos hden
      _ ≤ |Φ₁ b - Φ₁ a| / (((P.length - 1 : ℕ) : ℝ) + (((8 * K + 1) ^ d : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (hΦ1 Φ₁ hΦ₁) hpos.le
  have hmeas : μ (O K (q K) ∩ {ω | ∀ b ∈ F, ω b = σ b}) ≤ μ D := by
    have hnull : μ {ω | ¬ ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)} = 0 := hgood
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  refine le_trans ?_ ((mul_le_mul_left hqμ _).trans (hind.trans hmeas))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hKpow : (K : ℝ) ≤ (K : ℝ) ^ (d - 1) := le_self_pow₀ (by exact_mod_cast hK) (by omega)
  have hX1 : (1 : ℝ) ≤ (K : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hK)
  have hlog : Real.log ρ ≤ 0 := Real.log_nonpos hρ0.le hρ1
  have h2N : (0 : ℝ) < 2 * (N K : ℝ) := by
    have := hNpos K
    positivity
  have hρF : (0 : ℝ) < ρ ^ F.card := pow_pos hρ0 _
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) hρF.ne', one_div, Real.log_inv,
    Real.log_mul two_ne_zero (hNpos K).ne', Real.log_pow]
  have hlogN : Real.log (N K : ℝ) ≤ 4 * (d : ℝ) * (K : ℝ) ^ (d - 1) := by
    have h3K : Real.log (2 * (K : ℝ) + 1) ≤ 2 * (K : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (K : ℝ) + 1 by positivity)
      linarith
    have hcast : (N K : ℝ) = (2 * (K : ℝ) + 1) ^ (2 * d) := by
      rw [hN]
      push_cast
      ring
    rw [hcast, Real.log_pow]
    push_cast
    calc 2 * (d : ℝ) * Real.log (2 * (K : ℝ) + 1) ≤ 2 * (d : ℝ) * (2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left h3K (by positivity)
      _ = 4 * (d : ℝ) * (K : ℝ) := by ring
      _ ≤ 4 * (d : ℝ) * (K : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hKpow (by positivity)
  have hFc : (F.card : ℝ) ≤ (M : ℝ) * (K : ℝ) ^ (d - 1) := by exact_mod_cast hFcard
  have hF' : (M : ℝ) * (K : ℝ) ^ (d - 1) * Real.log ρ ≤ (F.card : ℝ) * Real.log ρ :=
    mul_le_mul_of_nonpos_right hFc hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith [hF', hlogN, hlog2, hX1]

/-- The pieces `DensityPiece d p`, in the form in which the root of the theorem takes them, from
the ten parts of the cut which are not the assembly. -/
theorem densityPiece_of_parts
    (h1 : TransferOuter) (h2 : OuterGood) (h3 : ClusterCompare) (h4 : Potential)
    (h5 : Lemma41) (h6 : EnergyLower) (h7 : AnnulusConnected) (h8 : FaceToMid)
    (h9 : InsertPath) (h10 : IndependenceOuter) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → DensityPiece d p :=
  assembly_holds h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end IntegerRigidity.CutD
