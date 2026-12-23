/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: interpolation on separated squares, from the lower bound for the number of points where the
Laplacian is not zero and the criterion for interpolation. The values are prescribed on the
boundaries of the squares. To check the criterion, a test function is first split
into its parts which are connected at distance two, and the maximum principle fills the squares.
-/
import RigidityZeroSets.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-! ## The squares -/

private lemma radius_mono {a : ℝ} (ha : 0 < a) {j k : ℕ} (h : j ≤ k) :
    squareRadius a j ≤ squareRadius a k :=
  Int.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) ha.le)

private lemma coord_of_inSquare {a : ℝ} {j : ℕ} {x : Vertex 2} (h : InSquare a j x) :
    |(x 0 : ℝ) - 2 ^ j| ≤ a * 2 ^ j ∧ |(x 1 : ℝ)| ≤ a * 2 ^ j := by
  have h0 : |x 0 - 2 ^ j| ≤ squareRadius a j := le_trans (le_max_left _ _) h
  have h1 : |x 1 - 0| ≤ squareRadius a j := le_trans (le_max_right _ _) h
  rw [sub_zero] at h1
  have c0 := (Int.cast_le (R := ℝ)).mpr h0
  have c1 := (Int.cast_le (R := ℝ)).mpr h1
  push_cast at c0 c1
  exact ⟨c0.trans (Int.floor_le _), c1.trans (Int.floor_le _)⟩

private lemma square_index_unique {a : ℝ} (ha : a < 1 / 32) {j k : ℕ} {x : Vertex 2}
    (hj : InSquare a j x) (hk : InSquare a k x) : j = k := by
  have key : ∀ j k : ℕ, InSquare a j x → InSquare a k x → ¬ j < k := by
    intro j k hj hk hlt
    have h1 := (abs_le.mp (coord_of_inSquare hj).1).2
    have h2 := (abs_le.mp (coord_of_inSquare hk).1).1
    have h3 : (2 : ℝ) * 2 ^ j ≤ 2 ^ k := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two hlt
    have h4 : (0 : ℝ) < 2 ^ j := by positivity
    have h5 : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - a by linarith),
      mul_pos h4 (show (0 : ℝ) < 1 - 3 * a by linarith)]
  exact le_antisymm (not_lt.mp (key k j hk hj)) (not_lt.mp (key j k hj hk))

/-- The boundary of a square of radius `r` has at most `8 r` points. -/
private lemma exists_boundary (c : Vertex 2) (r : ℤ) (hr : 1 ≤ r) :
    ∃ B : Finset (Vertex 2), B.card ≤ 8 * r.toNat ∧ ∀ x, linf x c = r → x ∈ B := by
  set I : Finset ℤ := Finset.Ico (-r) r with hI
  have hcard : I.card = 2 * r.toNat := by
    rw [hI, Int.card_Ico]
    omega
  let f₁ : ℤ → Vertex 2 := fun t => ![c 0 + r, c 1 + t]
  let f₂ : ℤ → Vertex 2 := fun t => ![c 0 - t, c 1 + r]
  let f₃ : ℤ → Vertex 2 := fun t => ![c 0 - r, c 1 - t]
  let f₄ : ℤ → Vertex 2 := fun t => ![c 0 + t, c 1 - r]
  refine ⟨I.image f₁ ∪ I.image f₂ ∪ I.image f₃ ∪ I.image f₄, ?_, fun x hx => ?_⟩
  · have h1 := Finset.card_image_le (s := I) (f := f₁)
    have h2 := Finset.card_image_le (s := I) (f := f₂)
    have h3 := Finset.card_image_le (s := I) (f := f₃)
    have h4 := Finset.card_image_le (s := I) (f := f₄)
    have u1 := Finset.card_union_le (I.image f₁ ∪ I.image f₂ ∪ I.image f₃) (I.image f₄)
    have u2 := Finset.card_union_le (I.image f₁ ∪ I.image f₂) (I.image f₃)
    have u3 := Finset.card_union_le (I.image f₁) (I.image f₂)
    omega
  · have eta : ∀ a b : ℤ, x 0 = a → x 1 = b → ![a, b] = x := by
      intro a b ha hb
      funext k
      fin_cases k <;> simp [ha, hb]
    have h0 : |x 0 - c 0| ≤ r := hx ▸ le_max_left _ _
    have h1 : |x 1 - c 1| ≤ r := hx ▸ le_max_right _ _
    obtain ⟨a0, b0⟩ := abs_le.mp h0
    obtain ⟨a1, b1⟩ := abs_le.mp h1
    have hside : x 0 - c 0 = r ∨ x 0 - c 0 = -r ∨ x 1 - c 1 = r ∨ x 1 - c 1 = -r := by
      rcases max_choice |x 0 - c 0| |x 1 - c 1| with h | h
      · have : |x 0 - c 0| = r := h.symm.trans hx
        rcases (abs_eq (by omega : (0 : ℤ) ≤ r)).mp this with h' | h'
        exacts [Or.inl h', Or.inr (Or.inl h')]
      · have : |x 1 - c 1| = r := h.symm.trans hx
        rcases (abs_eq (by omega : (0 : ℤ) ≤ r)).mp this with h' | h'
        exacts [Or.inr (Or.inr (Or.inl h')), Or.inr (Or.inr (Or.inr h'))]
    have hcases : (x 0 - c 0 = r ∧ x 1 - c 1 < r) ∨ (x 1 - c 1 = r ∧ -r < x 0 - c 0) ∨
        (x 0 - c 0 = -r ∧ -r < x 1 - c 1) ∨ (x 1 - c 1 = -r ∧ x 0 - c 0 < r) := by omega
    simp only [Finset.mem_union, Finset.mem_image, hI, Finset.mem_Ico]
    rcases hcases with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩
    · exact Or.inl (Or.inl (Or.inl ⟨x 1 - c 1, by omega, eta _ _ (by omega) (by omega)⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨c 0 - x 0, by omega, eta _ _ (by omega) (by omega)⟩))
    · exact Or.inl (Or.inr ⟨c 1 - x 1, by omega, eta _ _ (by omega) (by omega)⟩)
    · exact Or.inr ⟨x 0 - c 0, by omega, eta _ _ (by omega) (by omega)⟩

/-! ## The component -/

variable {ω : Configuration 2} (C : OpenComponent ω)

private lemma linf_adj (x y : C) (h : (componentGraph C).Adj x y) : linf x.val y.val ≤ 1 := by
  have h' : (openGraph ω).Adj x.val y.val := h
  obtain ⟨hn, -⟩ := h'
  have h1 := lattice_adj_iff_l1Dist.mp hn
  rw [latticeL1Dist, Fin.sum_univ_two] at h1
  exact max_le (by linarith [abs_nonneg (x.val 1 - y.val 1)])
    (by linarith [abs_nonneg (x.val 0 - y.val 0)])

/-- A point where the Laplacian is not zero is next to the support. -/
private lemma near_support (w : C → ℝ) (y : C) (h : componentLaplacian C w y ≠ 0) :
    ∃ s : C, w s ≠ 0 ∧ linf s.val y.val ≤ 1 := by
  by_cases hy : w y ≠ 0
  · exact ⟨y, hy, by simp [linf]⟩
  · push Not at hy
    obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine ⟨z, by simpa [hy] using hne, linf_adj C z y hz.symm⟩

/-- The points where the Laplacian of a finitely supported function is not zero are finite. -/
private lemma finite_sources (w : C → ℝ) (hw : (Function.support w).Finite) :
    {x | componentLaplacian C w x ≠ 0}.Finite := by
  refine Set.Finite.subset (hw.toFinset ∪ hw.toFinset.biUnion
    fun x => (componentGraph C).neighborFinset x).finite_toSet fun y hy => ?_
  rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_biUnion]
  by_cases h : w y ≠ 0
  · exact Or.inl (hw.mem_toFinset.mpr h)
  · push Not at h
    obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine Or.inr ⟨z, hw.mem_toFinset.mpr (by simpa [h] using hne), ?_⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hz.symm

/-- The Laplacian of a finitely supported function has total sum zero. -/
private lemma sum_sources_eq_zero (w : C → ℝ) (hw : (Function.support w).Finite)
    (N : Finset C) (hN : ∀ x, componentLaplacian C w x ≠ 0 → x ∈ N) :
    ∑ x ∈ N, componentLaplacian C w x = 0 := by
  set V := hw.toFinset with hV
  set U := N ∪ V ∪ V.biUnion fun x => (componentGraph C).neighborFinset x with hU
  have hNU : N ⊆ U := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hVU : V ⊆ U := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  rw [Finset.sum_subset hNU fun x _ hx => by_contra fun h => hx (hN x h)]
  have hzero : ∀ x, x ∉ V → w x = 0 := fun x hx => by
    by_contra h
    exact hx (hw.mem_toFinset.mpr h)
  -- the sum of the values at the neighbours
  have h1 : ∑ x ∈ U, ∑ y ∈ (componentGraph C).neighborFinset x, w y
      = ∑ y ∈ V, ((componentGraph C).neighborFinset y).card • w y := by
    have inner : ∀ x, ∑ y ∈ (componentGraph C).neighborFinset x, w y
        = ∑ y ∈ V, if (componentGraph C).Adj x y then w y else 0 := by
      intro x
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun y hy => ?_) fun y hy hyn => hzero y fun hyV => hyn ?_
      · rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hy).2
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_filter.mpr ⟨hyV, hy⟩
    simp only [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 2
    ext x
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => h.2.symm, fun h => ⟨?_, h.symm⟩⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩)
    rw [SimpleGraph.mem_neighborFinset]
    exact h
  have h2 : ∑ x ∈ U, ∑ _y ∈ (componentGraph C).neighborFinset x, w x
      = ∑ y ∈ V, ((componentGraph C).neighborFinset y).card • w y := by
    simp only [Finset.sum_const]
    symm
    exact Finset.sum_subset hVU fun x _ hx => by rw [hzero x hx, smul_zero]
  unfold componentLaplacian
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- The maximum principle on a square: a harmonic function that is `β` on the boundary of the
square is at most `β` inside. -/
private lemma le_of_boundary (hinf : C.supp.Infinite) (h : C → ℝ)
    (hh : ∀ x, componentLaplacian C h x = 0) (a : ℝ) (j : ℕ) (β : ℝ)
    (hb : ∀ x : C, linf x.val (squareCentre j) = squareRadius a j → h x = β)
    (x : C) (hx : InSquare a j x.val) : h x ≤ β := by
  set F : Set C := {x | InSquare a j x.val} with hF
  have hFfin : F.Finite := by
    have hbox : {y : Vertex 2 | InSquare a j y}.Finite := by
      refine Set.Finite.subset (Set.Finite.pi fun k => Set.finite_Icc
        (squareCentre j k - squareRadius a j) (squareCentre j k + squareRadius a j))
        fun y hy k _ => ?_
      have hk : |y k - squareCentre j k| ≤ squareRadius a j := by
        refine le_trans ?_ hy
        fin_cases k
        · exact le_max_left _ _
        · exact le_max_right _ _
      obtain ⟨h1, h2⟩ := abs_le.mp hk
      exact ⟨by omega, by omega⟩
    exact Set.Finite.preimage (f := fun x : C => x.val) Subtype.val_injective.injOn hbox
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image F h hFfin ⟨x, hx⟩
  have hβ : β < h x₀ := lt_of_lt_of_le hlt (hmax x hx)
  have spread : ∀ (u t : C) (q : (componentGraph C).Walk u t), InSquare a j u.val →
      h u = h x₀ → InSquare a j t.val := by
    intro u t q
    induction q with
    | nil => exact fun hu _ => hu
    | @cons u m t hum q ih =>
      intro hu hval
      have hstrict : linf u.val (squareCentre j) < squareRadius a j := by
        refine lt_of_le_of_ne hu fun he => ?_
        rw [hb u he] at hval
        exact hβ.ne hval
      have hnb : ∀ z ∈ (componentGraph C).neighborFinset u, InSquare a j z.val := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        have h1 := linf_adj C z u hz.symm
        have h2 : linf z.val (squareCentre j)
            ≤ linf z.val u.val + linf u.val (squareCentre j) :=
          max_le ((abs_sub_le (z.val 0) (u.val 0) (squareCentre j 0)).trans
              (add_le_add (le_max_left _ _) (le_max_left _ _)))
            ((abs_sub_le (z.val 1) (u.val 1) (squareCentre j 1)).trans
              (add_le_add (le_max_right _ _) (le_max_right _ _)))
        unfold InSquare
        omega
      have hmn : m ∈ (componentGraph C).neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hum
      have hterm : ∀ z ∈ (componentGraph C).neighborFinset u, h z - h u ≤ 0 := fun z hz => by
        have := hmax z (hnb z hz)
        linarith
      have hm := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp (hh u) m hmn
      exact ih (hnb m hmn) (by linarith)
  obtain ⟨t, htC, htF⟩ := hinf.exists_notMem_finset (hFfin.image Subtype.val).toFinset
  obtain ⟨q⟩ : (componentGraph C).Reachable x₀ ⟨t, htC⟩ :=
    C.connected_toSimpleGraph.preconnected _ _
  refine htF ((hFfin.image Subtype.val).mem_toFinset.mpr ?_)
  exact ⟨⟨t, htC⟩, spread _ _ q hx₀ rfl, rfl⟩

/-- The maximum principle on a square, from both sides. -/
private lemma eq_of_boundary (hinf : C.supp.Infinite) (h : C → ℝ)
    (hh : ∀ x, componentLaplacian C h x = 0) (a : ℝ) (j : ℕ) (β : ℝ)
    (hb : ∀ x : C, linf x.val (squareCentre j) = squareRadius a j → h x = β)
    (x : C) (hx : InSquare a j x.val) : h x = β := by
  refine le_antisymm (le_of_boundary C hinf h hh a j β hb x hx) ?_
  have hneg : ∀ z, componentLaplacian C (fun y => -h y) z = 0 := by
    intro z
    have : componentLaplacian C (fun y => -h y) z = -componentLaplacian C h z := by
      unfold componentLaplacian
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hh z, neg_zero]
  have := le_of_boundary C hinf (fun y => -h y) hneg a j (-β)
    (fun y hy => by rw [hb y hy]) x hx
  linarith

/-! ## The criterion holds for the boundaries of the squares -/

/-- A test function whose Laplacian lives on the boundaries of the squares pairs to zero with the
boundary values. -/
private lemma pairing_eq_zero (a C₀ : ℝ) (ha0 : 0 < a) (ha : a < 1 / 32)
    (haC : 16 * a * C₀ < 1 / 3) (hC₀ : 0 < C₀) (j₀ J X₀ : ℕ)
    (hj₀ : 2 ≤ squareRadius a j₀) (h3X : (3 * X₀ : ℝ) ≤ 2 ^ J) (h48 : (48 : ℝ) ≤ 2 ^ J)
    (hsource : ∀ w : C → ℝ, (Function.support w).Finite →
      ConnectedAtTwo (Subtype.val '' Function.support w) → ∀ D : ℕ,
      IsGreatest (Set.image2 linf (Subtype.val '' Function.support w)
        (Subtype.val '' Function.support w)) (D : ℤ) →
      X₀ ≤ D → (∃ x ∈ Subtype.val '' Function.support w, linf 0 x ≤ 10 * D) →
      (D : ℝ) ≤ C₀ * ({x | componentLaplacian C w x ≠ 0}.ncard : ℝ))
    (v : C → ℝ) (k : ℕ) (w : Fin k → C → ℝ)
    (hw : ∀ i, (Function.support (w i)).Finite ∧ (Function.support (w i)).Nonempty ∧
      ConnectedAtTwo (Subtype.val '' Function.support (w i)) ∧
      ∀ x, componentLaplacian C (w i) x ≠ 0 → componentLaplacian C v x ≠ 0)
    (b : ℕ → ℝ) (hb : ∀ j, j < J → b j = 0) (g : C → ℝ)
    (hg : ∀ j, j₀ ≤ j → ∀ y : C, linf y.val (squareCentre j) = squareRadius a j → g y = b j)
    (T : Finset C) (hT : ∀ y, componentLaplacian C v y ≠ 0 → y ∈ T)
    (hA : ∀ y, componentLaplacian C v y ≠ 0 →
      ∃ j, j₀ ≤ j ∧ linf y.val (squareCentre j) = squareRadius a j)
    (i : Fin k) : ∑ y ∈ T, g y * componentLaplacian C (w i) y = 0 := by
  obtain ⟨hfin, hne, hconn, hsub⟩ := hw i
  set M := T.filter fun y => componentLaplacian C (w i) y ≠ 0 with hM
  have hMmem : ∀ y, componentLaplacian C (w i) y ≠ 0 → y ∈ M := fun y hy =>
    Finset.mem_filter.mpr ⟨hT y (hsub y hy), hy⟩
  have hsum : ∑ y ∈ T, g y * componentLaplacian C (w i) y
      = ∑ y ∈ M, g y * componentLaplacian C (w i) y := by
    symm
    exact Finset.sum_filter_of_ne fun y _ h => right_ne_zero_of_mul h
  rw [hsum]
  have hidx : ∀ y : M, ∃ j, j₀ ≤ j ∧ linf y.val.val (squareCentre j) = squareRadius a j :=
    fun y => hA _ (hsub _ (Finset.mem_filter.mp y.property).2)
  choose idx hidx0 hidx1 using hidx
  rcases M.eq_empty_or_nonempty with hMe | hMne
  · rw [hMe, Finset.sum_empty]
  obtain ⟨ym, -, hym⟩ := Finset.exists_max_image M.attach idx (Finset.attach_nonempty_iff.mpr hMne)
  set j := idx ym with hj
  by_cases hjJ : j < J
  · refine Finset.sum_eq_zero fun y hy => ?_
    have hle : idx ⟨y, hy⟩ ≤ j := hym _ (Finset.mem_attach _ _)
    rw [hg _ (hidx0 ⟨y, hy⟩) y (hidx1 ⟨y, hy⟩), hb _ (by omega), zero_mul]
  push Not at hjJ
  by_cases hall : ∀ y : M, idx y = j
  · have : ∀ y ∈ M, g y * componentLaplacian C (w i) y = b j * componentLaplacian C (w i) y := by
      intro y hy
      have h1 := hidx1 ⟨y, hy⟩
      rw [hall ⟨y, hy⟩] at h1
      rw [hg j (hidx0 ym) y h1]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum,
      sum_sources_eq_zero C (w i) hfin M hMmem, mul_zero]
  -- two different squares are too far apart
  exfalso
  push Not at hall
  obtain ⟨y', hy'⟩ := hall
  have hj' : idx y' < j := lt_of_le_of_ne (hym _ (Finset.mem_attach _ _)) hy'
  obtain ⟨s, hs, hsy⟩ := near_support C (w i) ym.val (Finset.mem_filter.mp ym.property).2
  obtain ⟨s', hs', hsy'⟩ := near_support C (w i) y'.val (Finset.mem_filter.mp y'.property).2
  set S : Set (Vertex 2) := Subtype.val '' Function.support (w i) with hS
  have hsS : s.val ∈ S := ⟨s, hs, rfl⟩
  have hs'S : s'.val ∈ S := ⟨s', hs', rfl⟩
  have hSfin : S.Finite := hfin.image _
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (Set.image2 linf S S) id
    (hSfin.image2 _ hSfin) ⟨_, Set.mem_image2_of_mem hsS hsS⟩
  have hm0 : 0 ≤ m := by
    have := hmax _ (Set.mem_image2_of_mem hsS hsS)
    have h0 : linf s.val s.val = 0 := by simp [linf]
    rwa [h0] at this
  set D : ℕ := m.toNat with hD
  have hDm : (D : ℤ) = m := Int.toNat_of_nonneg hm0
  have hgreat : IsGreatest (Set.image2 linf S S) (D : ℤ) := by
    rw [hDm]
    exact ⟨hm, fun z hz => hmax z hz⟩
  -- coordinates
  have hsq : InSquare a j ym.val.val := (hidx1 ym).le
  have hsq' : InSquare a (idx y') y'.val.val := (hidx1 y').le
  have coord : ∀ (p q : Vertex 2), linf p q ≤ 1 →
      |(p 0 : ℝ) - q 0| ≤ 1 ∧ |(p 1 : ℝ) - q 1| ≤ 1 := by
    intro p q h
    have h0 : |p 0 - q 0| ≤ 1 := le_trans (le_max_left _ _) h
    have h1 : |p 1 - q 1| ≤ 1 := le_trans (le_max_right _ _) h
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  obtain ⟨c0, c1⟩ := coord _ _ hsy
  obtain ⟨c0', -⟩ := coord _ _ hsy'
  obtain ⟨d0, d1⟩ := coord_of_inSquare hsq
  obtain ⟨d0', -⟩ := coord_of_inSquare hsq'
  have hpow : (2 : ℝ) * 2 ^ (idx y') ≤ 2 ^ j := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two hj'
  have h2j : (48 : ℝ) ≤ 2 ^ j := h48.trans (pow_le_pow_right₀ one_le_two hjJ)
  have hpos : (0 : ℝ) < 2 ^ (idx y') := by positivity
  have hDbig : (2 : ℝ) ^ j / 3 ≤ D := by
    have h1 : |s.val 0 - s'.val 0| ≤ (D : ℤ) :=
      le_trans (le_max_left _ _) (hgreat.2 (Set.mem_image2_of_mem hsS hs'S))
    have h2 : (s.val 0 : ℝ) - s'.val 0 ≤ D := by
      have := (le_abs_self _).trans h1
      exact_mod_cast this
    have e1 := (abs_le.mp c0).1
    have e2 := (abs_le.mp c0').2
    have e3 := (abs_le.mp d0).1
    have e4 := (abs_le.mp d0').2
    have e5 : (1 + a) * 2 ^ (idx y') ≤ (1 + a) * (2 ^ j / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e6 : a * 2 ^ j ≤ 1 / 32 * 2 ^ j := mul_le_mul_of_nonneg_right ha.le (by positivity)
    linarith
  have hnear : ∃ x ∈ S, linf 0 x ≤ 10 * (D : ℤ) := by
    refine ⟨s.val, hsS, ?_⟩
    have e6 : a * 2 ^ j ≤ 1 / 32 * 2 ^ j := mul_le_mul_of_nonneg_right ha.le (by positivity)
    have r0 : |(s.val 0 : ℝ)| ≤ 10 * D := by
      have f1 := (abs_le.mp c0).1
      have f2 := (abs_le.mp c0).2
      have f3 := (abs_le.mp d0).1
      have f4 := (abs_le.mp d0).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have r1 : |(s.val 1 : ℝ)| ≤ 10 * D := by
      have f1 := (abs_le.mp c1).1
      have f2 := (abs_le.mp c1).2
      have f3 := (abs_le.mp d1).1
      have f4 := (abs_le.mp d1).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have z0 : |s.val 0| ≤ 10 * (D : ℤ) := by exact_mod_cast r0
    have z1 : |s.val 1| ≤ 10 * (D : ℤ) := by exact_mod_cast r1
    refine max_le ?_ ?_
    · simpa [abs_sub_comm] using z0
    · simpa [abs_sub_comm] using z1
  have hXD : X₀ ≤ D := by
    have : (X₀ : ℝ) ≤ D := by
      have : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hjJ
      linarith
    exact_mod_cast this
  have hbound := hsource (w i) hfin hconn D hgreat hXD hnear
  -- the number of sources is at most the number of boundary points up to the square `j`
  have hcount : ({x | componentLaplacian C (w i) x ≠ 0}.ncard : ℝ) ≤ 16 * a * 2 ^ j := by
    have hncard : {x | componentLaplacian C (w i) x ≠ 0}.ncard = M.card := by
      rw [← Set.ncard_coe_finset M]
      congr 1
      ext x
      exact ⟨fun hx => hMmem x hx, fun hx => (Finset.mem_filter.mp hx).2⟩
    have hcover : M ⊆ (Finset.range (j + 1)).biUnion fun l =>
        M.filter fun y => j₀ ≤ l ∧ linf y.val (squareCentre l) = squareRadius a l := by
      intro y hy
      rw [Finset.mem_biUnion]
      refine ⟨idx ⟨y, hy⟩, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hym _ (Finset.mem_attach _ _))), ?_⟩
      exact Finset.mem_filter.mpr ⟨hy, hidx0 _, hidx1 ⟨y, hy⟩⟩
    have hlevel : ∀ l, ((M.filter fun y =>
        j₀ ≤ l ∧ linf y.val (squareCentre l) = squareRadius a l).card : ℝ) ≤ 8 * a * 2 ^ l := by
      intro l
      by_cases hl : j₀ ≤ l
      · have hr : 1 ≤ squareRadius a l := le_trans (by omega) (radius_mono ha0 hl)
        obtain ⟨B, hBcard, hBmem⟩ := exists_boundary (squareCentre l) (squareRadius a l) hr
        have h1 : (M.filter fun y =>
            j₀ ≤ l ∧ linf y.val (squareCentre l) = squareRadius a l).card ≤ B.card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun y hy => hBmem _ (Finset.mem_filter.mp hy).2.2) Subtype.val_injective.injOn
        have h2 : ((squareRadius a l).toNat : ℝ) ≤ a * 2 ^ l := by
          have h3 : ((squareRadius a l).toNat : ℤ) = squareRadius a l :=
            Int.toNat_of_nonneg (by omega)
          have h4 : ((squareRadius a l).toNat : ℝ) = (squareRadius a l : ℝ) := by
            exact_mod_cast h3
          rw [h4]
          exact Int.floor_le _
        have h5 := (Nat.cast_le (α := ℝ)).mpr (h1.trans hBcard)
        push_cast at h5
        linarith
      · rw [Finset.filter_false_of_mem fun y _ h => hl h.1]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hgeom : ∀ n : ℕ, ∑ l ∈ Finset.range n, (2 : ℝ) ^ l = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have h1 := (Nat.cast_le (α := ℝ)).mpr
      ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    rw [Nat.cast_sum] at h1
    have h2 := h1.trans (Finset.sum_le_sum fun l _ => hlevel l)
    rw [← Finset.mul_sum, hgeom, pow_succ] at h2
    rw [hncard]
    nlinarith
  have h1 : (D : ℝ) ≤ C₀ * (16 * a * 2 ^ j) :=
    hbound.trans (mul_le_mul_of_nonneg_left hcount hC₀.le)
  have h2 : C₀ * (16 * a * 2 ^ j) < 2 ^ j / 3 := by
    have h3 : (0 : ℝ) < 2 ^ j := by positivity
    have := mul_lt_mul_of_pos_right haC h3
    nlinarith
  linarith

/-! ## The theorem -/

theorem interpolationStep_holds : InterpolationStep := by
  intro hsplit hcrit p _ _ hbound
  obtain ⟨C₀, hC₀, hsource⟩ := hbound
  set a : ℝ := min (1 / 64) (1 / (96 * C₀)) with hadef
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha : a < 1 / 32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have haC : 16 * a * C₀ < 1 / 3 := by
    have h1 : a ≤ 1 / (96 * C₀) := min_le_right _ _
    have h2 : a * (96 * C₀) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hex : ∃ j : ℕ, 2 ≤ squareRadius a j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / a) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, Int.le_floor.mpr ?_⟩
    have := (div_lt_iff₀ ha0).mp hn
    push_cast
    linarith
  set j₀ := Nat.find hex with hj₀def
  have hj₀ : 2 ≤ squareRadius a j₀ := Nat.find_spec hex
  refine ⟨a, ha0, ha, j₀, ⟨hj₀, fun j hj => Nat.find_min' hex hj⟩, ?_⟩
  filter_upwards [hsource] with ω hω
  obtain ⟨hu, X₀, hX⟩ := hω
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (3 * X₀ : ℝ) 48) (one_lt_two : (1 : ℝ) < 2)
  set J := max j₀ n with hJdef
  have hpow : (2 : ℝ) ^ n ≤ 2 ^ J := pow_le_pow_right₀ one_le_two (le_max_right _ _)
  have h3X : (3 * X₀ : ℝ) ≤ 2 ^ J := (le_max_left _ _).trans (hn.le.trans hpow)
  have h48 : (48 : ℝ) ≤ 2 ^ J := (le_max_right _ _).trans (hn.le.trans hpow)
  refine ⟨hu, J, le_max_left _ _, fun c => ?_⟩
  have hinf := uniqueInfiniteComponent_infinite hu
  have hsplitC := hsplit ω hu
  -- the values on the squares
  set b : ℕ → ℝ := fun j => if J ≤ j then c j else 0 with hbdef
  have hbJ : ∀ j, j < J → b j = 0 := fun j hj => if_neg (by omega)
  -- the same construction over any subfield of the reals that contains the values
  have build : ∀ (F : Type) [Field F] (φ : F →+* ℝ) (bF : ℕ → F), (∀ j, φ (bF j) = b j) →
      ∃ h : uniqueInfiniteComponent hu → F,
        (∀ x, componentLaplacian (uniqueInfiniteComponent hu) (fun y => φ (h y)) x = 0) ∧
        ∀ j, j₀ ≤ j → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → φ (h x) = b j := by
    intro F _ φ bF hbF
    set A : Set (uniqueInfiniteComponent hu) :=
      {y | ∃ j, j₀ ≤ j ∧ linf y.val (squareCentre j) = squareRadius a j} with hAdef
    let g : uniqueInfiniteComponent hu → F := fun y =>
      if h : ∃ j, j₀ ≤ j ∧ linf y.val (squareCentre j) = squareRadius a j then bF h.choose else 0
    have hg : ∀ j, j₀ ≤ j → ∀ y : uniqueInfiniteComponent hu,
        linf y.val (squareCentre j) = squareRadius a j → g y = bF j := by
      intro j hj y hy
      have hex' : ∃ j, j₀ ≤ j ∧ linf y.val (squareCentre j) = squareRadius a j := ⟨j, hj, hy⟩
      have : hex'.choose = j :=
        square_index_unique ha (x := y.val) hex'.choose_spec.2.le hy.le
      simp only [g, dif_pos hex', this]
    have hlap : ∀ (u : uniqueInfiniteComponent hu → F) x,
        componentLaplacian (uniqueInfiniteComponent hu) (fun y => φ (u y)) x
          = φ (laplacianOver (uniqueInfiniteComponent hu) u x) := by
      intro u x
      unfold componentLaplacian laplacianOver
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => (map_sub φ _ _).symm
    obtain ⟨h, hharm, hval⟩ := hcrit F ω (uniqueInfiniteComponent hu) A g (by
      intro v hv hvA
      set v' : uniqueInfiniteComponent hu → ℝ := fun y => φ (v y) with hv'
      have hv'fin : (Function.support v').Finite := by
        refine hv.subset fun y hy h => hy ?_
        simp [v', h]
      have hA' : ∀ y, componentLaplacian (uniqueInfiniteComponent hu) v' y ≠ 0 → y ∈ A := by
        intro y hy
        by_contra hyA
        rw [hlap, hvA y hyA, map_zero] at hy
        exact hy rfl
      set T := (finite_sources _ v' hv'fin).toFinset with hTdef
      have hT : ∀ y, componentLaplacian (uniqueInfiniteComponent hu) v' y ≠ 0 → y ∈ T :=
        fun y hy => (Set.Finite.mem_toFinset _).mpr hy
      have hsum : ∑ᶠ y ∈ A, g y * laplacianOver (uniqueInfiniteComponent hu) v y
          = ∑ y ∈ T, g y * laplacianOver (uniqueInfiniteComponent hu) v y := by
        rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T)]
        · refine Finset.sum_congr rfl fun y hy => Set.indicator_of_mem ?_ _
          exact hA' y ((Set.Finite.mem_toFinset _).mp hy)
        · intro y hy
          rw [Function.mem_support, Set.indicator_apply_ne_zero] at hy
          refine hT y ?_
          rw [hlap]
          exact (map_ne_zero φ).mpr (right_ne_zero_of_mul hy.2)
      rw [hsum]
      refine (map_eq_zero φ).mp ?_
      rw [map_sum]
      simp only [map_mul, ← hlap]
      obtain ⟨k, w, hvw, hw⟩ := hsplitC v' hv'fin
      have hlin : ∀ y, componentLaplacian (uniqueInfiniteComponent hu) v' y
          = ∑ i, componentLaplacian (uniqueInfiniteComponent hu) (w i) y := by
        intro y
        unfold componentLaplacian
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hvw z, hvw y, Finset.sum_sub_distrib]
      change ∑ y ∈ T, φ (g y) * componentLaplacian (uniqueInfiniteComponent hu) v' y = 0
      simp only [hlin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine pairing_eq_zero (uniqueInfiniteComponent hu) a C₀ ha0 ha haC hC₀ j₀ J X₀ hj₀ h3X
        h48 hX v' k w (fun i => ?_) b hbJ (fun y => φ (g y)) (fun j hj y hy => ?_) T hT
        (fun y hy => hA' y hy) i
      · obtain ⟨h1, h2, h3, -, -, h4⟩ := hw i
        exact ⟨h1, h2, h3, h4⟩
      · rw [hg j hj y hy, hbF])
    have hh : ∀ x, componentLaplacian (uniqueInfiniteComponent hu) (fun y => φ (h y)) x = 0 :=
      fun x => by rw [hlap, hharm x, map_zero]
    refine ⟨h, hh, fun j hj x hx => ?_⟩
    refine eq_of_boundary _ hinf (fun y => φ (h y)) hh a j (b j) (fun y hy => ?_) x hx
    rw [hval y ⟨j, hj, hy⟩, hg j hj y hy, hbF]
  have hfirst : ∀ j, j₀ ≤ j → j < J → b j = 0 := fun j _ hj => hbJ j hj
  have hsecond : ∀ j, J ≤ j → b j = c j := fun j hj => if_pos hj
  by_cases hrat : ∀ j, J ≤ j → ∃ q : ℚ, c j = q
  · have hq : ∀ j, ∃ q : ℚ, (q : ℝ) = b j := by
      intro j
      by_cases hj : J ≤ j
      · obtain ⟨q, hq⟩ := hrat j hj
        exact ⟨q, by rw [hsecond j hj, hq]⟩
      · exact ⟨0, by rw [hbJ j (by omega), Rat.cast_zero]⟩
    choose bq hbq using hq
    obtain ⟨h, hh, hval⟩ := build ℚ (Rat.castHom ℝ) bq hbq
    refine ⟨fun y => (h y : ℝ), hh, fun j hj hjJ x hx => ?_, fun j hj x hx => ?_,
      fun _ x => ⟨h x, rfl⟩⟩
    · exact (hval j hj x hx).trans (hfirst j hj hjJ)
    · exact (hval j ((le_max_left _ _).trans hj) x hx).trans (hsecond j hj)
  · obtain ⟨h, hh, hval⟩ := build ℝ (RingHom.id ℝ) b fun _ => rfl
    refine ⟨h, hh, fun j hj hjJ x hx => ?_, fun j hj x hx => ?_, fun hr => absurd hr hrat⟩
    · exact (hval j hj x hx).trans (hfirst j hj hjJ)
    · exact (hval j ((le_max_left _ _).trans hj) x hx).trans (hsecond j hj)

end RigidityZeroSets

#print axioms RigidityZeroSets.interpolationStep_holds
