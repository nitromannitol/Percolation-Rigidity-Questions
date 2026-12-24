import IntegerRigidity.CutT
import LatticeProb.Prob.Percolation.LatticeBondProbability

/-!
Conditioning and counting for the transfer piece. Split by the set of blocks which show one of the
two patterns. Given that set and the bonds outside its blocks, the choices of the patterns are
independent, so the exploration estimate applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ}

/-- The event `A` is decided by the bonds in `S`. -/
private def DecidedBy (S : Finset (Bond d)) (A : Set (Configuration d)) : Prop :=
  ∀ ω ω' : Configuration d, (∀ e ∈ S, ω e = ω' e) → ω ∈ A → ω' ∈ A

private lemma eq_preimage_restrict {S : Finset (Bond d)} {A : Set (Configuration d)}
    (hA : DecidedBy S A) :
    A = (fun (ω : Configuration d) (i : S) => ω i.1) ⁻¹'
      ((fun (ω : Configuration d) (i : S) => ω i.1) '' A) := by
  ext ω
  constructor
  · exact fun h => ⟨ω, h, rfl⟩
  · rintro ⟨ω', h', e⟩
    exact hA ω' ω (fun i hi => congrFun e ⟨i, hi⟩) h'

private lemma measurableSet_of_decided {S : Finset (Bond d)} {A : Set (Configuration d)}
    (hA : DecidedBy S A) : MeasurableSet A := by
  rw [eq_preimage_restrict hA]
  exact (measurable_pi_lambda _ fun i => measurable_pi_apply i.1) (Set.toFinite _).measurableSet

private lemma measure_inter_of_decided (p : unitInterval) {S T : Finset (Bond d)}
    (hST : Disjoint S T) {A A' : Set (Configuration d)} (hA : DecidedBy S A)
    (hA' : DecidedBy T A') :
    latticeBondLaw d p (A ∩ A') = latticeBondLaw d p A * latticeBondLaw d p A' := by
  have h := (latticeBondLaw_iIndepFun (d := d) p).indepFun_finset S T hST
    (fun e => measurable_pi_apply e)
  have := h.measure_inter_preimage_eq_mul _ _
    (Set.toFinite ((fun (ω : Configuration d) (i : S) => ω i.1) '' A)).measurableSet
    (Set.toFinite ((fun (ω : Configuration d) (i : T) => ω i.1) '' A')).measurableSet
  rwa [← eq_preimage_restrict hA, ← eq_preimage_restrict hA'] at this

theorem count_holds : Count := by
  intro h12 d q hq p ι _ B a b πa πb x y E Dom V B₀ hπa hπb hB hDom hdisj hμa hμb hab hEm hEsub
    hV hfin hwit
  haveI : Fact q.Prime := ⟨hq⟩
  classical
  set μ := latticeBondLaw d p with hμ
  have hπ : 0 < πa + πb := add_pos hπa hπb
  set θ := πb / (πa + πb) with hθdef
  have hθ0 : 0 < θ := div_pos hπb hπ
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one hπ]
    linarith
  set T : ℕ := ⌈2 * (B₀ : ℝ) / θ⌉₊ with hT
  set e₀ : ℝ := Real.exp (-(B₀ : ℝ) / 4) with he₀
  have he0 : 0 ≤ e₀ := (Real.exp_pos _).le
  -- the finite sets of bonds
  set Bf : ι → Finset (Bond d) := fun i => (hB i).toFinset with hBf
  have hBfmem : ∀ i e, e ∈ Bf i ↔ e ∈ B i := fun i e => (hB i).mem_toFinset
  have hcyl : ∀ (i : ι) (c : Configuration d), DecidedBy (Bf i) (cyl (B i) c) := by
    intro i c ω ω' h hω e he
    rw [← h e ((hBfmem i e).2 he)]
    exact hω e he
  set All : Finset (Bond d) := hDom.toFinset ∪ Finset.univ.biUnion Bf with hAll
  -- the set of blocks which show one of the patterns
  set I : Configuration d → Finset ι := fun ω =>
    Finset.univ.filter fun i => ω ∈ cyl (B i) (a i) ∨ ω ∈ cyl (B i) (b i) with hIdef
  have hI : ∀ ω i, i ∈ I ω ↔ ω ∈ cyl (B i) (a i) ∨ ω ∈ cyl (B i) (b i) := by
    intro ω i
    simp [hIdef]
  have hIdec : ∀ ω ω' : Configuration d, (∀ e ∈ All, ω e = ω' e) →
      ∀ i c, ω ∈ cyl (B i) c → ω' ∈ cyl (B i) c := by
    intro ω ω' h i c
    refine hcyl i c ω ω' fun e he => h e ?_
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩)
  have hIeq : ∀ ω ω' : Configuration d, (∀ e ∈ All, ω e = ω' e) → I ω = I ω' := by
    intro ω ω' h
    ext i
    have h' : ∀ e ∈ All, ω' e = ω e := fun e he => (h e he).symm
    rw [hI, hI]
    exact or_congr ⟨hIdec ω ω' h i _, hIdec ω' ω h' i _⟩ ⟨hIdec ω ω' h i _, hIdec ω' ω h' i _⟩
  have hVeq : ∀ (J : Finset ι) (ω ω' : Configuration d), (∀ e ∈ All, ω e = ω' e) →
      V J ω = V J ω' := by
    intro J ω ω' h
    exact hV J ω ω' fun e he _ => h e (Finset.mem_union_left _ (hDom.mem_toFinset.2 he))
  -- the functionals and the event that many steps are active
  set L : (W : Submodule (ZMod q) (Vertex d → ZMod q)) → ι → (W →ₗ[ZMod q] ZMod q) := fun W i =>
    (LinearMap.proj (R := ZMod q) (φ := fun _ : Vertex d => ZMod q) (y i)
      - LinearMap.proj (R := ZMod q) (φ := fun _ : Vertex d => ZMod q) (x i)).comp W.subtype with hL
  have hLap : ∀ (W : Submodule (ZMod q) (Vertex d → ZMod q)) (i : ι) (v : W), L W i v = v.1 (y i) - v.1 (x i) := fun W i v => rfl
  set Act : (J : Finset ι) → Submodule (ZMod q) (Vertex d → ZMod q) → (J → Bool) → Prop :=
    fun J W β => T ≤ (active (fun t : Fin J.card => L W (J.equivFin.symm t).1)
      (fun t => β (J.equivFin.symm t))).ncard with hAct
  set bits : (J : Finset ι) → Configuration d → (J → Bool) := fun J ω j =>
    decide (ω ∈ cyl (B j.1) (b j.1)) with hbits
  set Bad : Finset ι → Set (Configuration d) := fun J =>
    {ω | I ω = J ∧ Act J (V J ω) (bits J ω)} with hBad
  have hIdecided : ∀ J, DecidedBy All {ω | I ω = J} := by
    intro J ω ω' h hω
    change I ω' = J
    rw [← hIeq ω ω' h]
    exact hω
  have hBaddec : ∀ J, DecidedBy All (Bad J) := by
    intro J ω ω' h hω
    have hbit : bits J ω' = bits J ω := by
      funext j
      have h' : ∀ e ∈ All, ω' e = ω e := fun e he => (h e he).symm
      simp only [hbits, decide_eq_decide]
      exact ⟨hIdec ω' ω h' _ _, hIdec ω ω' h _ _⟩
    change I ω' = J ∧ Act J (V J ω') (bits J ω')
    rw [← hIeq ω ω' h, ← hVeq J ω ω' h, hbit]
    exact hω
  -- the pointwise bound on the number of good blocks
  have hpoint : ∀ ω : Configuration d,
      ∑ i, (E i).indicator (1 : Configuration d → ℝ) ω
        ≤ T + (Fintype.card ι : ℝ) * ∑ J : Finset ι, (Bad J).indicator (1 : Configuration d → ℝ) ω := by
    intro ω
    have hsum : ∑ i, (E i).indicator (1 : Configuration d → ℝ) ω
        = ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) := by
      rw [Finset.natCast_card_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
    have hnonneg : ∀ J : Finset ι, 0 ≤ (Bad J).indicator (1 : Configuration d → ℝ) ω :=
      fun J => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rw [hsum]
    by_cases hb : ω ∈ Bad (I ω)
    · have h1 : (1 : ℝ) ≤ ∑ J : Finset ι, (Bad J).indicator (1 : Configuration d → ℝ) ω := by
        refine le_trans (le_of_eq ?_)
          (Finset.single_le_sum (fun J _ => hnonneg J) (Finset.mem_univ (I ω)))
        rw [Set.indicator_of_mem hb]
        rfl
      have h2 : ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Finset.card_le_univ _
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      have h4 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      linarith
    · have hlt : ¬ Act (I ω) (V (I ω) ω) (bits (I ω) ω) := fun h => hb ⟨rfl, h⟩
      have hcard : (Finset.univ.filter fun i => ω ∈ E i).card ≤ T := by
        set J := I ω with hJ
        set ℓ := fun t : Fin J.card => L (V J ω) (J.equivFin.symm t).1 with hℓ
        set β := fun t : Fin J.card => bits J ω (J.equivFin.symm t) with hβ
        have hsub : (J.equivFin '' {j : J | ω ∈ E j.1}) ⊆ active ℓ β := by
          rintro _ ⟨j, hj, rfl⟩
          obtain ⟨v, hv, hne, hz⟩ := hwit J ω (fun i => hI ω i) j.1 hj
          refine ⟨⟨v, hv⟩, fun s _ hs => ?_, ?_⟩
          · simp only [hβ, hbits, decide_eq_true_eq] at hs
            exact hz _ (J.equivFin.symm s).2 hs
          · simp only [hℓ, Equiv.symm_apply_apply]
            exact hne
        have hset : {i : ι | ω ∈ E i} = Subtype.val '' {j : J | ω ∈ E j.1} := by
          ext i
          constructor
          · intro hi
            exact ⟨⟨i, (hI ω i).2 (Or.inl (hEsub i hi))⟩, hi, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact hj
        have h1 : (Finset.univ.filter fun i => ω ∈ E i).card = {i : ι | ω ∈ E i}.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext i
          simp
        have h2 : {i : ι | ω ∈ E i}.ncard ≤ (active ℓ β).ncard := by
          rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective,
            ← Set.ncard_image_of_injective _ J.equivFin.injective]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have h3 : (active ℓ β).ncard < T := not_le.1 hlt
        omega
      have h1 : ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) ≤ T := by exact_mod_cast hcard
      have h2 : 0 ≤ (Fintype.card ι : ℝ) *
          ∑ J : Finset ι, (Bad J).indicator (1 : Configuration d → ℝ) ω :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun J _ => hnonneg J)
      linarith
  -- independence of the blocks
  have hprod : ∀ (c : ι → Configuration d) (K : Finset ι),
      μ (⋂ j ∈ K, cyl (B j) (c j)) = ∏ j ∈ K, μ (cyl (B j) (c j)) := by
    intro c K
    induction K using Finset.induction_on with
    | empty => simp
    | insert i K hi ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
      refine measure_inter_of_decided p (S := Bf i) (T := K.biUnion Bf) ?_ (hcyl i _) ?_
      · rw [Finset.disjoint_biUnion_right]
        intro j hj
        rw [Finset.disjoint_left]
        intro e he he'
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        exact Set.disjoint_left.1 (hdisj i j hij) ((hBfmem _ _).1 he) ((hBfmem _ _).1 he')
      · intro ω ω' h hω
        simp only [Set.mem_iInter] at hω ⊢
        intro j hj
        exact hcyl j (c j) ω ω'
          (fun e he => h e (Finset.mem_biUnion.2 ⟨j, hj, he⟩)) (hω j hj)
  -- one set of blocks
  have hJ : ∀ J : Finset ι, μ (Bad J) ≤ ENNReal.ofReal e₀ * μ {ω | I ω = J} := by
    intro J
    set c : (J → Bool) → ι → Configuration d := fun β i =>
      if h : i ∈ J then (if β ⟨i, h⟩ then b i else a i) else a i with hc
    have hcj : ∀ (β : J → Bool) (j : J), c β j.1 = if β j then b j.1 else a j.1 := by
      intro β j
      simp only [hc, dif_pos j.2, Subtype.coe_eta]
    set C : (J → Bool) → Set (Configuration d) := fun β => ⋂ j ∈ J, cyl (B j) (c β j) with hC
    set w : (J → Bool) → ℝ := fun β => ∏ j : J, (if β j then πb else πa) with hw
    have hw0 : ∀ β, 0 ≤ w β := fun β =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
    have hμC : ∀ β, μ (C β) = ENNReal.ofReal (w β) := by
      intro β
      rw [hC]
      change μ (⋂ j ∈ J, cyl (B j) (c β j)) = _
      rw [hprod (c β) J, ← Finset.prod_coe_sort J, hw]
      change _ = ENNReal.ofReal (∏ j : J, (if β j then πb else πa))
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by split_ifs <;> linarith]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hcj]
      split_ifs
      · exact hμb j.1
      · exact hμa j.1
    set O₀ : Set (Configuration d) :=
      {ω | ∀ i, i ∉ J → ω ∉ cyl (B i) (a i) ∧ ω ∉ cyl (B i) (b i)} with hO₀
    set O : (J → Bool) → Set (Configuration d) := fun β => O₀ ∩ {ω | Act J (V J ω) β} with hO
    -- what the two kinds of events see
    set S : Finset (Bond d) := J.biUnion Bf with hS
    set R : Finset (Bond d) := All \ S with hR
    have hCdec : ∀ β, DecidedBy S (C β) := by
      intro β ω ω' h hω
      simp only [hC, Set.mem_iInter] at hω ⊢
      intro j hj
      exact hcyl j _ ω ω' (fun e he => h e (Finset.mem_biUnion.2 ⟨j, hj, he⟩)) (hω j hj)
    have hout : ∀ i, i ∉ J → ∀ e ∈ Bf i, e ∈ R := by
      intro i hi e he
      refine Finset.mem_sdiff.2
        ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩), fun h => ?_⟩
      obtain ⟨j, hj, he'⟩ := Finset.mem_biUnion.1 h
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      exact Set.disjoint_left.1 (hdisj i j hij) ((hBfmem _ _).1 he) ((hBfmem _ _).1 he')
    have hO₀dec : DecidedBy R O₀ := by
      intro ω ω' h hω i hi
      have h' : ∀ e ∈ Bf i, ω' e = ω e := fun e he => (h e (hout i hi e he)).symm
      exact ⟨fun hc' => (hω i hi).1 (hcyl i _ ω' ω h' hc'),
        fun hc' => (hω i hi).2 (hcyl i _ ω' ω h' hc')⟩
    have hOdec : ∀ β, DecidedBy R (O β) := by
      intro β ω ω' h hω
      refine ⟨hO₀dec ω ω' h hω.1, ?_⟩
      have hVV : V J ω = V J ω' := by
        refine hV J ω ω' fun e he hne => h e (Finset.mem_sdiff.2
          ⟨Finset.mem_union_left _ (hDom.mem_toFinset.2 he), fun hmem => ?_⟩)
        obtain ⟨j, hj, he'⟩ := Finset.mem_biUnion.1 hmem
        exact hne j hj ((hBfmem _ _).1 he')
      change Act J (V J ω') β
      rw [← hVV]
      exact hω.2
    have hSR : Disjoint S R := Finset.disjoint_sdiff
    have hCO : ∀ β, μ (C β ∩ O β) = ENNReal.ofReal (w β) * μ (O β) := by
      intro β
      rw [hμ, measure_inter_of_decided p hSR (hCdec β) (hOdec β), ← hμ, hμC]
    have hCO₀ : ∀ β, μ (C β ∩ O₀) = ENNReal.ofReal (w β) * μ O₀ := by
      intro β
      rw [hμ, measure_inter_of_decided p hSR (hCdec β) hO₀dec, ← hμ, hμC]
    have hCmem : ∀ (β : J → Bool) ω, ω ∈ C β →
        ∀ j : J, ω ∈ cyl (B j.1) (if β j then b j.1 else a j.1) := by
      intro β ω h j
      simp only [hC, Set.mem_iInter] at h
      rw [← hcj]
      exact h j.1 j.2
    have hne : ∀ (j : ι) ω, ω ∈ cyl (B j) (a j) → ω ∉ cyl (B j) (b j) := by
      intro j ω h1 h2
      obtain ⟨e, he, h⟩ := hab j
      exact h ((h1 e he).symm.trans (h2 e he))
    -- the event that exactly `J` shows a pattern
    have hsplit : {ω | I ω = J} = ⋃ β : J → Bool, C β ∩ O₀ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨bits J ω, ?_, ?_⟩
        · simp only [hC, Set.mem_iInter]
          intro j hj
          rw [hcj (bits J ω) ⟨j, hj⟩]
          by_cases hb : ω ∈ cyl (B j) (b j)
          · rw [if_pos (by simpa [hbits] using hb)]
            exact hb
          · rw [if_neg (by simpa [hbits] using hb)]
            exact ((hI ω j).1 (h ▸ hj)).resolve_right hb
        · intro i hi
          rw [← h, hI, not_or] at hi
          exact hi
      · rintro ⟨β, hC', hO'⟩
        ext i
        rw [hI]
        constructor
        · intro h
          by_contra hi
          exact h.elim (hO' i hi).1 (hO' i hi).2
        · intro hi
          have := hCmem β ω hC' ⟨i, hi⟩
          split_ifs at this
          · exact Or.inr this
          · exact Or.inl this
    have hdisjC : Pairwise (Function.onFun Disjoint fun β : J → Bool => C β ∩ O₀) := by
      intro β β' hββ
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      refine hββ (funext fun j => ?_)
      have g1 := hCmem β ω h1 j
      have g2 := hCmem β' ω h2 j
      cases e1 : β j <;> cases e2 : β' j <;> simp only [e1, e2, Bool.false_eq_true,
        if_true, if_false] at g1 g2
      all_goals first
        | rfl
        | exact absurd g2 (hne j.1 ω g1)
        | exact absurd g1 (hne j.1 ω g2)
    have hsumw : ∑ β : J → Bool, w β = (πa + πb) ^ J.card := by
      have h := Fintype.prod_sum (fun (_ : J) (t : Bool) => if t then πb else πa)
      rw [hw]
      rw [← h]
      simp [add_comm]
    have hμI : μ {ω | I ω = J} = ENNReal.ofReal ((πa + πb) ^ J.card) * μ O₀ := by
      rw [hsplit, measure_iUnion hdisjC (fun β =>
        (measurableSet_of_decided (hCdec β)).inter (measurableSet_of_decided hO₀dec)),
        tsum_fintype]
      simp only [hCO₀]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun β _ => hw0 β, hsumw]
    have hsub : Bad J ⊆ ⋃ β : J → Bool, C β ∩ O β := by
      intro ω hω
      have h : ω ∈ {ω | I ω = J} := hω.1
      rw [hsplit] at h
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
      have hbit : β = bits J ω := by
        funext j
        have g := hCmem β ω hβ.1 j
        cases e : β j <;> simp only [e, Bool.false_eq_true, if_true, if_false] at g
        · simp only [hbits]
          exact (decide_eq_false (hne j.1 ω g)).symm
        · simp only [hbits]
          exact (decide_eq_true g).symm
      refine Set.mem_iUnion.2 ⟨β, hβ.1, hβ.2, ?_⟩
      change Act J (V J ω) β
      rw [hbit]
      exact hω.2
    -- the exploration estimate, at a fixed outer configuration
    have hexp : ∀ ω : Configuration d,
        ∑ β : J → Bool, ENNReal.ofReal (w β) * (O β).indicator (1 : Configuration d → ℝ≥0∞) ω
          ≤ O₀.indicator (fun _ => ENNReal.ofReal (e₀ * (πa + πb) ^ J.card)) ω := by
      intro ω
      by_cases hω : ω ∈ O₀
      swap
      · rw [Set.indicator_of_notMem hω]
        refine le_of_eq (Finset.sum_eq_zero fun β _ => ?_)
        rw [Set.indicator_of_notMem (fun h : ω ∈ O β => hω h.1), mul_zero]
      rw [Set.indicator_of_mem hω]
      have hterm : ∀ β : J → Bool,
          ENNReal.ofReal (w β) * (O β).indicator (1 : Configuration d → ℝ≥0∞) ω
            = ENNReal.ofReal (if Act J (V J ω) β then w β else 0) := by
        intro β
        by_cases h : Act J (V J ω) β
        · rw [Set.indicator_of_mem (show ω ∈ O β from ⟨hω, h⟩), if_pos h, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem (fun h' : ω ∈ O β => h h'.2), if_neg h, mul_zero,
            ENNReal.ofReal_zero]
      simp only [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun β _ => by split_ifs; exacts [hw0 β, le_rfl]]
      refine ENNReal.ofReal_le_ofReal ?_
      haveI := (hfin J ω).1
      have h := h12 (ZMod q) (V J ω) J.card (fun t => L (V J ω) (J.equivFin.symm t).1) θ hθ0 hθ1
        B₀ (hfin J ω).2
      set r : (J → Bool) ≃ (Fin J.card → Bool) := J.equivFin.arrowCongr (Equiv.refl Bool) with hr
      have hrap : ∀ (β : J → Bool) t, r β t = β (J.equivFin.symm t) := fun β t => rfl
      have hval : ∀ β : J → Bool, (if Act J (V J ω) β then w β else 0)
          = (πa + πb) ^ J.card *
            Set.indicator {bb : Fin J.card → Bool | ⌈2 * (B₀ : ℝ) / θ⌉₊ ≤
                (active (fun t => L (V J ω) (J.equivFin.symm t).1) bb).ncard}
              (fun bb => ∏ t, if bb t then θ else 1 - θ) (r β) := by
        intro β
        have hmem : r β ∈ {bb : Fin J.card → Bool | ⌈2 * (B₀ : ℝ) / θ⌉₊ ≤
            (active (fun t => L (V J ω) (J.equivFin.symm t).1) bb).ncard}
            ↔ Act J (V J ω) β := Iff.rfl
        have hw' : w β = (πa + πb) ^ J.card * ∏ t, (if r β t then θ else 1 - θ) := by
          have h1 : ∏ t, (if r β t then θ else 1 - θ) = ∏ j : J, (if β j then θ else 1 - θ) := by
            simp only [hrap]
            exact Equiv.prod_comp J.equivFin.symm (fun j => if β j then θ else 1 - θ)
          have h2 : (πa + πb) ^ J.card = ∏ _j : J, (πa + πb) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          rw [h1, h2, ← Finset.prod_mul_distrib, hw]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rw [hθdef]
            field_simp
          · rw [hθdef]
            field_simp
            ring
        by_cases ha : Act J (V J ω) β
        · rw [if_pos ha, Set.indicator_of_mem (hmem.2 ha), hw']
        · rw [if_neg ha, Set.indicator_of_notMem (fun h' => ha (hmem.1 h')), mul_zero]
      simp only [hval]
      rw [← Finset.mul_sum, mul_comm e₀]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hπ.le _)
      refine le_of_eq_of_le (Equiv.sum_comp r (fun bb =>
        Set.indicator {bb : Fin J.card → Bool | ⌈2 * (B₀ : ℝ) / θ⌉₊ ≤
            (active (fun t => L (V J ω) (J.equivFin.symm t).1) bb).ncard}
          (fun bb => ∏ t, if bb t then θ else 1 - θ) bb)) h
    calc μ (Bad J) ≤ μ (⋃ β : J → Bool, C β ∩ O β) := measure_mono hsub
      _ ≤ ∑ β : J → Bool, μ (C β ∩ O β) := measure_iUnion_fintype_le _ _
      _ = ∑ β : J → Bool, ∫⁻ ω, ENNReal.ofReal (w β) *
            (O β).indicator (1 : Configuration d → ℝ≥0∞) ω ∂μ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hCO, lintegral_const_mul _ (measurable_one.indicator
            (measurableSet_of_decided (hOdec β))), lintegral_indicator_one
            (measurableSet_of_decided (hOdec β))]
      _ = ∫⁻ ω, ∑ β : J → Bool, ENNReal.ofReal (w β) *
            (O β).indicator (1 : Configuration d → ℝ≥0∞) ω ∂μ := by
          rw [lintegral_finsetSum]
          exact fun β _ => (measurable_one.indicator
            (measurableSet_of_decided (hOdec β))).const_mul _
      _ ≤ ∫⁻ ω, O₀.indicator (fun _ => ENNReal.ofReal (e₀ * (πa + πb) ^ J.card)) ω ∂μ :=
          lintegral_mono hexp
      _ = ENNReal.ofReal e₀ * μ {ω | I ω = J} := by
          rw [lintegral_indicator_const (measurableSet_of_decided hO₀dec), hμI,
            ENNReal.ofReal_mul he0, mul_assoc]
  -- all sets of blocks
  have htotal : ∑ J : Finset ι, μ {ω | I ω = J} = 1 := by
    have h := sum_measure_preimage_singleton (μ := μ) (f := I) Finset.univ
      (fun J _ => measurableSet_of_decided (hIdecided J))
    rw [Finset.coe_univ, Set.preimage_univ, measure_univ] at h
    exact h
  have hBadsum : ∑ J : Finset ι, μ.real (Bad J) ≤ e₀ := by
    have h : ∑ J : Finset ι, μ (Bad J) ≤ ENNReal.ofReal e₀ := by
      refine (Finset.sum_le_sum fun J _ => hJ J).trans ?_
      rw [← Finset.mul_sum, htotal, mul_one]
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun J _ => measure_ne_top _ _]
    exact ENNReal.toReal_le_of_le_ofReal he0 h
  have hint : ∀ A : Set (Configuration d), MeasurableSet A →
      Integrable (A.indicator (1 : Configuration d → ℝ)) μ :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have hBadm : ∀ J, MeasurableSet (Bad J) := fun J => measurableSet_of_decided (hBaddec J)
  have hmain : ∑ i, μ.real (E i) ≤ T + (Fintype.card ι : ℝ) * ∑ J : Finset ι, μ.real (Bad J) := by
    have h1 : ∑ i, μ.real (E i)
        = ∫ ω, ∑ i, (E i).indicator (1 : Configuration d → ℝ) ω ∂μ := by
      rw [integral_finsetSum _ fun i _ => hint _ (hEm i)]
      exact Finset.sum_congr rfl fun i _ => (integral_indicator_one (hEm i)).symm
    have h2 : Integrable (fun ω => ∑ J : Finset ι, (Bad J).indicator (1 : Configuration d → ℝ) ω)
        μ := integrable_finsetSum _ fun J _ => hint _ (hBadm J)
    have h3 : ∫ ω, (T + (Fintype.card ι : ℝ) *
          ∑ J : Finset ι, (Bad J).indicator (1 : Configuration d → ℝ) ω) ∂μ
        = T + (Fintype.card ι : ℝ) * ∑ J : Finset ι, μ.real (Bad J) := by
      rw [integral_add (integrable_const _) (h2.const_mul _), integral_const, integral_const_mul,
        integral_finsetSum _ fun J _ => hint _ (hBadm J), probReal_univ, one_smul]
      congr 2
      exact Finset.sum_congr rfl fun J _ => integral_indicator_one (hBadm J)
    rw [h1, ← h3]
    exact integral_mono (integrable_finsetSum _ fun i _ => hint _ (hEm i))
      ((integrable_const _).add (h2.const_mul _)) hpoint
  have hTle : (T : ℝ) ≤ 2 * (B₀ : ℝ) / θ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by positivity) hθ0.le)).le
  have h4 := mul_le_mul_of_nonneg_left hBadsum (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  change ∑ i, μ.real (E i) ≤ _
  linarith

end IntegerRigidity.CutT
