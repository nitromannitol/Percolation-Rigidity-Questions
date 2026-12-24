/-
The null set statement and the transfer piece from their parts. The parts enter here as hypotheses
and are proved in other files. The result belongs to Problem 1.4.
-/
import IntegerRigidity.CutT
import IntegerRigidity.Root

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ}

/-! ## Small facts on cubes -/

private lemma finite_cube0 (R : ℕ) : (cube (0 : Vertex d) R).Finite := by
  refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-(R : ℤ)) R).subset fun y hy i _ => ?_
  have := hy i
  rw [Pi.zero_apply, sub_zero] at this
  exact Set.mem_Icc.mpr (abs_le.mp this)

private lemma innerCube_mono' (x : Vertex d) {R R' : ℕ} (h : R ≤ R') :
    innerCube x R ⊆ innerCube x R' :=
  fun _ hy i => (hy i).trans_le (by exact_mod_cast h)

private lemma shift_inner (z : Vertex d) {x : Vertex d} {K : ℕ} (hx : x ∈ innerCube 0 K) :
    z + x ∈ innerCube z K :=
  fun i => by simpa using hx i

private lemma abs_le_of_mem_centres {K R : ℕ} {z : Vertex d} (hz : z ∈ centres d K R)
    (hR : 4 * K + 4 < R) (i : Fin d) : |z i| ≤ (R : ℤ) - 2 * K - 2 := by
  rw [centres, Finset.mem_filter, Fintype.mem_piFinset] at hz
  have := Finset.mem_Icc.mp (hz.1 i)
  rw [abs_le]
  omega

private lemma not_inner_of_centres {K R : ℕ} {z z' X : Vertex d} (hz : z ∈ centres d K R)
    (hz' : z' ∈ centres d K R) (hne : z ≠ z') (hX : X ∈ cube (0 : Vertex d) K) :
    z + X ∉ innerCube z' K := by
  intro hmem
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [centres, Finset.mem_filter] at hz hz'
  have hdvd : ((2 * K + 1 : ℕ) : ℤ) ∣ |z i - z' i| :=
    (dvd_abs _ _).mpr (dvd_sub (hz.2 i) (hz'.2 i))
  have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hi)) hdvd
  have h1 : |z i + X i - z' i| < (K : ℤ) := hmem i
  have h2 : |X i - 0| ≤ (K : ℤ) := hX i
  rw [sub_zero, abs_le] at h2
  rw [abs_lt] at h1
  have h3 : |z i - z' i| < ((2 * K + 1 : ℕ) : ℤ) := by
    rw [abs_lt]
    omega
  omega

/-! ## The null set -/

theorem nullAssembly_holds : NullAssembly := by
  intro hF hW hR hRk hB hL hC hS hLim d p hp0 hp1 K R₀ q A C Yη Yw hfd z
  have hfd' := hfd
  obtain ⟨hd, hAc, hCc, hAi, -, hAC, hR0, hq, hgη, hgw, hforce⟩ := hfd
  by_cases hY : Yη = Yw
  · have hempty : badAt K q A C Yη z = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨⟨hsh, -⟩, hall⟩ := hω
      obtain ⟨v, hv, hnd⟩ := hall (K + 1) le_rfl
      subst hY
      exact hnd (hF d ω K A C R₀ q Yη z v hgη hsh hforce
        fun x hx => hv x (innerCube_mono' z (Nat.le_succ K) hx))
    rw [hempty, measure_empty]
  set μ := latticeBondLaw d p with hμ
  rw [(hS d p K q A C Yη z 1).2.2, ← hμ]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB d K p hp0 hp1
  rw [← hμ] at h4
  have hπ : ∀ Y : SimpleGraph (Vertex d), 0 < (μ (showsAt K Y 0)).toReal :=
    fun Y => ENNReal.toReal_pos (h4 Y 0).2 (measure_ne_top _ _)
  set πa := (μ (showsAt K Yη 0)).toReal with hπa
  set πb := (μ (showsAt K Yw 0)).toReal with hπb
  have hπa0 : 0 < πa := hπ Yη
  have hπb0 : 0 < πb := hπ Yw
  set θ := πb / (πa + πb) with hθdef
  have hθ : 0 < θ := div_pos hπb0 (add_pos hπa0 hπb0)
  suffices hle : (μ (badAt K q A C Yη 0)).toReal ≤ 0 by
    have h0 := le_antisymm hle ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  refine ge_of_tendsto (hLim d K hd θ hθ) ?_
  filter_upwards [eventually_gt_atTop (4 * K + 4)] with R hR4
  have h0mem : (0 : Vertex d) ∈ centres d K R := by
    rw [centres, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => by simp, fun i => by simp⟩
  have hcard : (0 : ℝ) < (centres d K R).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0mem⟩
  rw [le_div_iff₀ hcard]
  let J' : Finset (centres d K R) → Finset (Vertex d) :=
    fun J => J.map (Function.Embedding.subtype _)
  have hJ' : ∀ J, J' J ⊆ centres d K R := by
    intro J z' hz'
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz'
    exact i.2
  have hDom : (boxBonds d R).Finite := by
    have hc : (cube (0 : Vertex d) R).Finite := finite_cube0 R
    refine Set.Finite.subset (((hc.prod hc).image fun v => s(v.1, v.2)).preimage
      Subtype.val_injective.injOn) ?_
    rintro e ⟨x, y, he, hx, hy⟩
    exact ⟨(x, y), ⟨hx, hy⟩, he.symm⟩
  have hcount := hC d q hq p (centres d K R) (fun i => intBonds K i.1) (fun i => pat Yη i.1)
    (fun i => pat Yw i.1) πa πb (fun i => i.1 + A) (fun i => i.1 + C)
    (fun i => witnessEvent K q A C Yη i.1 (2 * R)) (boxBonds d R)
    (fun J ω => redSpace q ω K A C R₀ (J' J) R) (qbdry d R).card hπa0 hπb0
    (fun i => h2 _) hDom
    (fun i j hij => h3 R _ i.2 _ j.2 (Subtype.coe_ne_coe.mpr hij))
    (fun i => by
      rw [← hμ, ← h1, (h4 Yη i.1).1, hπa, ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun i => by
      rw [← hμ, ← h1, (h4 Yw i.1).1, hπb, ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun i => h5 A C R₀ Yη Yw i.1 hgη hgw hY)
    (fun i => (hS d p K q A C Yη i.1 (2 * R)).1)
    (fun i ω hω => by rw [← h1]; exact hω.1.1)
    (fun J ω ω' h => hL d q ω ω' K A C R₀ (J' J) R
      fun e he hne => h e he fun j hj => hne j.1 (Finset.mem_map_of_mem _ hj))
    (fun J ω => hRk d ω K A C R₀ q (J' J) R hR0 hq hAC hAc hCc hR4 (hJ' J))
    (by
      intro J ω hJ i hω
      obtain ⟨⟨hsh, hinf⟩, w, hw, hnd⟩ := hω
      have hwR : OpenHarmonic ω (innerCube 0 R) w := by
        intro x hx
        refine hw x fun k => ?_
        have hi := abs_le.mp (abs_le_of_mem_centres i.2 hR4 k)
        have hxk : |x k - 0| < (R : ℤ) := hx k
        rw [sub_zero, abs_lt] at hxk
        rw [abs_lt]
        omega
      have hshow : ∀ z' ∈ J' J, ω ∈ showsAt K Yη z' ∨ ω ∈ showsAt K Yw z' := by
        intro z' hz'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz'
        have := (hJ j).mp hj
        rwa [← h1, ← h1] at this
      have hred := hW d ω K A C R₀ q Yη Yw (J' J) R w hfd' hR4 (hJ' J) hshow hwR
      set S := conn ω K A C (J' J) R with hSdef
      have hmem : (fun x => ((S.indicator w x : ℤ) : ZMod q))
          ∈ redSpace q ω K A C R₀ (J' J) R :=
        Submodule.subset_span ⟨_, hred, rfl⟩
      have hcube : ∀ j : centres d K R, ∀ X : Vertex d, X ∈ cube (0 : Vertex d) K →
          j.1 + X ∈ cube (0 : Vertex d) R := by
        intro j X hX k
        have hj := abs_le.mp (abs_le_of_mem_centres j.2 hR4 k)
        have hXk : |X k - 0| ≤ (K : ℤ) := hX k
        rw [sub_zero, abs_le] at hXk
        show |j.1 k + X k - 0| ≤ (R : ℤ)
        rw [sub_zero, abs_le]
        omega
      have hedge : ∀ j ∈ J, (redGraph ω K A C (J' J) R).Adj (j.1 + A) (j.1 + C) := by
        intro j hj
        rw [redGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hAC (add_left_cancel h),
          Or.inl (Or.inr ⟨j.1, Finset.mem_map_of_mem _ hj, rfl, rfl⟩)⟩
      have hiff : ∀ j ∈ J, (j.1 + A ∈ S ↔ j.1 + C ∈ S) := by
        intro j hj
        constructor
        · rintro ⟨-, y, hy, hyb, hr⟩
          exact ⟨hcube j C hCc, y, hy, hyb, (hedge j hj).symm.reachable.trans hr⟩
        · rintro ⟨-, y, hy, hyb, hr⟩
          exact ⟨hcube j A hAc, y, hy, hyb, (hedge j hj).reachable.trans hr⟩
      have hiJ : i ∈ J := (hJ i).mpr (Or.inl (by rwa [← h1]))
      have hiA : i.1 + A ∈ S := by
        refine hR d ω K A C R₀ q Yη Yw (J' J) R (i.1 + A) hfd' hR4 (hJ' J) hshow
          (hcube i A hAc) ?_ hinf
        intro z' hz' hmemz
        by_cases hzi : i.1 = z'
        · subst hzi
          exact hAi fun k => by simpa using hmemz k
        · exact not_inner_of_centres i.2 (hJ' J hz') hzi hAc hmemz
      have hiC := (hiff i hiJ).mp hiA
      refine ⟨_, hmem, ?_, ?_⟩
      · simp only [Set.indicator_of_mem hiA, Set.indicator_of_mem hiC]
        rw [← Int.cast_sub, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hnd
      · intro j hj hb
        by_cases hjA : j.1 + A ∈ S
        · have hjC := (hiff j hj).mp hjA
          simp only [Set.indicator_of_mem hjA, Set.indicator_of_mem hjC]
          rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine hF d ω K A C R₀ q Yw j.1 w hgw (by rwa [h1]) hforce fun x hx => hwR x ?_
          intro k
          have hj' := abs_le.mp (abs_le_of_mem_centres j.2 hR4 k)
          have hxk : |x k - j.1 k| < (K : ℤ) := hx k
          rw [abs_lt] at hxk
          show |x k - 0| < (R : ℤ)
          rw [sub_zero, abs_lt]
          omega
        · have hjC : j.1 + C ∉ S := fun h => hjA ((hiff j hj).mpr h)
          simp only [Set.indicator_of_notMem hjA, Set.indicator_of_notMem hjC, sub_self])
  rw [Fintype.card_coe] at hcount
  have hsub0 : badAt K q A C Yη 0 ⊆ witnessEvent K q A C Yη 0 (2 * R) :=
    fun ω hω => ⟨hω.1, hω.2 (2 * R) (by omega)⟩
  have hsum : (μ (badAt K q A C Yη 0)).toReal * (centres d K R).card
      ≤ ∑ i : centres d K R, (μ (witnessEvent K q A C Yη i.1 (2 * R))).toReal := by
    have hterm : ∀ i : centres d K R, (μ (badAt K q A C Yη 0)).toReal
        ≤ (μ (witnessEvent K q A C Yη i.1 (2 * R))).toReal := by
      intro i
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [(hS d p K q A C Yη i.1 (2 * R)).2.1]
      exact measure_mono hsub0
    calc (μ (badAt K q A C Yη 0)).toReal * (centres d K R).card
        = ∑ _i : centres d K R, (μ (badAt K q A C Yη 0)).toReal := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  exact hsum.trans hcount

/-! ## The piece -/

/-- An integer function on a component which is harmonic on `S` extends by 0 to a function which
is harmonic for the open graph on `S`. -/
private lemma openHarmonic_ext {ω : Configuration d} (Cl : OpenComponent ω) (S : Set (Vertex d))
    (u : Cl → ℤ) (hu : HarmonicOnSet Cl S (fun y => (u y : ℝ))) :
    ∃ v : Vertex d → ℤ, (∀ y : Cl, v y.val = u y) ∧ OpenHarmonic ω S v := by
  classical
  refine ⟨fun x => if hx : x ∈ Cl.supp then u ⟨x, hx⟩ else 0, fun y => dif_pos y.2,
    fun x hx => ?_⟩
  by_cases hxC : x ∈ Cl.supp
  · set a : Cl := ⟨x, hxC⟩ with ha
    have hset : (openGraph ω).neighborSet x
        = Subtype.val '' ((componentGraph Cl).neighborFinset a : Set Cl) := by
      ext y
      constructor
      · intro hy
        have hyC : y ∈ Cl.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_congr_adj Cl hy).mp hxC
        refine ⟨⟨y, hyC⟩, ?_, rfl⟩
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact hy
      · rintro ⟨b, hb, rfl⟩
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hb
        exact hb
    have hΔ : ∑ b ∈ (componentGraph Cl).neighborFinset a, ((u b : ℝ) - (u a : ℝ)) = 0 :=
      hu a hx
    unfold flux
    rw [hset, finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]
    refine (Finset.sum_congr rfl (g := fun b => -((u b : ℝ) - (u a : ℝ))) fun b _ => ?_).trans ?_
    · have hb : b.val ∈ Cl.supp := b.2
      simp only [dif_pos hb, dif_pos hxC, Subtype.coe_eta]
      rw [neg_sub]
    · rw [Finset.sum_neg_distrib, hΔ, neg_zero]
  · unfold flux
    refine finsum_mem_of_eqOn_zero fun y hy => ?_
    have hyC : y ∉ Cl.supp :=
      fun h => hxC ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj Cl hy).mpr h)
    simp only [dif_neg hxC, dif_neg hyC, sub_self, Pi.zero_apply]

private lemma gadgets_finite (K : ℕ) (A C : Vertex d) (R₀ : ℕ) :
    {Y : SimpleGraph (Vertex d) | IsGadget K A C R₀ Y}.Finite := by
  have hc : (cube (0 : Vertex d) K).Finite := finite_cube0 K
  have hE : ((fun v : Vertex d × Vertex d => s(v.1, v.2)) ''
      (cube (0 : Vertex d) K ×ˢ cube (0 : Vertex d) K)).Finite := (hc.prod hc).image _
  refine Set.Finite.of_finite_image (f := SimpleGraph.edgeSet) (hE.finite_subsets.subset ?_)
    (fun a _ b _ h => SimpleGraph.edgeSet_inj.mp h)
  rintro _ ⟨Y, hY, rfl⟩ e he
  induction e using Sym2.ind with
  | h x y =>
    have := hY.2.1 x y he
    exact ⟨(x, y), ⟨this.1, this.2.1⟩, rfl⟩

theorem assembly_holds : Assembly := by
  intro h1 h2 h3 h4 h5 h16 d _ hd p hpc hp1 K P A C hP n W hW q hq hqn hqbig
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_lt (criticalProbability_nonneg d) hpc
  have hP' := hP
  obtain ⟨hhead, hlast, hnodup, -, hmem, hinner, hlen, hlen'⟩ := hP
  have hhead' : P[0]? = some A := by rw [← List.head?_eq_getElem?]; exact hhead
  have hlast' : P[P.length - 1]? = some C := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hP0 : P.getD 0 0 = A := by rw [List.getD_eq_getElem?_getD, hhead']; rfl
  obtain ⟨h0lt, h0⟩ := List.getElem?_eq_some_iff.mp hhead'
  obtain ⟨hllt, hl⟩ := List.getElem?_eq_some_iff.mp hlast'
  have hAm : A ∈ cube (0 : Vertex d) K := hmem A (h0 ▸ List.getElem_mem h0lt)
  have hCm : C ∈ cube (0 : Vertex d) K := hmem C (hl ▸ List.getElem_mem hllt)
  have hAC : A ≠ C := by
    intro h
    have := (hnodup.getElem_inj_iff (hi := h0lt) (hj := hllt)).mp (h0.trans (h.trans hl.symm))
    omega
  have hae : ∀ᵐ ω ∂latticeBondLaw d p, ∀ z : Vertex d,
      ∀ Y ∈ {Y : SimpleGraph (Vertex d) | IsGadget K A C (P.length - 1) Y},
        A ∉ innerCube 0 K → C ∉ innerCube 0 K → ω ∉ badAt K q A C Y z := by
    rw [ae_all_iff]
    intro z
    rw [ae_ball_iff (gadgets_finite K A C (P.length - 1)).countable]
    intro Y hY
    by_cases hA : A ∈ innerCube 0 K
    · exact ae_of_all _ fun ω h _ => absurd hA h
    by_cases hC : C ∈ innerCube 0 K
    · exact ae_of_all _ fun ω _ h => absurd hC h
    obtain ⟨hgw, hforce⟩ := h4 d K A C (P.length - 1) n W q hAm hA hC hW hq hqn (by omega)
    have hnull := h16 d p hp0 hp1 K (P.length - 1) q A C Y W
      ⟨hd, hAm, hCm, hA, hC, hAC, by omega, hq, hY, hgw, hforce⟩ z
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω h _ _ using h
  filter_upwards [hae] with ω hω h z hz
  obtain ⟨hE1, hzA⟩ := hz
  rw [hP0] at hzA
  have hinf : ω ∈ infiniteComponentEvent (z + A) := (mem_uniqueInfiniteComponent_iff h _).mp hzA
  by_cases hboth : A ∈ innerCube 0 K ∧ C ∈ innerCube 0 K
  · exact absurd hinf (h3 d ω K P A C z hP' hE1 hboth.1 hboth.2)
  by_cases hone : A ∈ innerCube 0 K ∨ C ∈ innerCube 0 K
  · have hcase : (A ∈ innerCube 0 K ∧ C ∉ innerCube 0 K) ∨
        (A ∉ innerCube 0 K ∧ C ∈ innerCube 0 K) := by tauto
    refine ⟨K + 1, fun R hR u hu s t hs ht => ?_⟩
    obtain ⟨v, hv, hharm⟩ := openHarmonic_ext _ _ u hu
    have hsub : innerCube z K ⊆ innerCube 0 R :=
      (innerCube_mono' z (Nat.le_succ K)).trans (innerCube_subset_of_le hR)
    have heq := h2 d ω K P A C z hP' hE1 hcase (fun x => (v x : ℝ))
      fun x hx => hharm x (hsub hx)
    rw [hP0] at hs
    rw [← ht, ← hs] at heq
    simp only [hv] at heq
    have : u t = u s := by exact_mod_cast heq
    rw [this, sub_self]
    exact dvd_zero _
  · rw [not_or] at hone
    obtain ⟨hA, hC⟩ := hone
    obtain ⟨hg, hsh⟩ := h5 d ω K P A C z hP' hE1 hA hC
    have hnb := hω z (localGraph ω K z) hg hA hC
    have hex : ∃ m, K + 1 ≤ m ∧ ¬ HasWitness ω q A C z m := by
      by_contra hcon
      exact hnb ⟨⟨hsh, hinf⟩, fun m hm => by_contra fun hno => hcon ⟨m, hm, hno⟩⟩
    obtain ⟨m, hm, hno⟩ := hex
    refine ⟨m, fun R hR u hu s t hs ht => ?_⟩
    obtain ⟨v, hv, hharm⟩ := openHarmonic_ext _ _ u hu
    have hvm : OpenHarmonic ω (innerCube z m) v :=
      fun x hx => hharm x (innerCube_subset_of_le hR hx)
    have hdiv : (q : ℤ) ∣ v (z + C) - v (z + A) := by
      by_contra hc
      exact hno ⟨v, hvm, hc⟩
    obtain ⟨-, -, hcur⟩ := h1 d ω K P A C z hP' hE1
    have hcur' := hcur (fun x => (v x : ℝ)) fun x hx =>
      hvm _ (innerCube_mono' z (by omega : K ≤ m) (shift_inner z (hinner x hx)))
    have hint : v (z + C) - v (z + A)
        = ((P.length - 1 : ℕ) : ℤ) * (v (z + P.getD 1 0) - v (z + A)) := by
      exact_mod_cast hcur'
    rw [hint] at hdiv
    rw [hP0] at hs
    rw [← ht, ← hs] at hdiv
    simp only [hv] at hdiv
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdiv with hc | hc
    · exfalso
      have hn : q ∣ P.length - 1 := Int.natCast_dvd_natCast.mp hc
      have := Nat.le_of_dvd (by omega) hn
      omega
    · exact hc

end IntegerRigidity.CutT
