/-
Rd3: the local events.  Outside a rare failure of the local approximation they give good
translates, they are not rare, and at separated points they are independent.
-/
import IntegerRigidity.CutR
import PercolationClusterHomogenization.Percolation.SlabIndependence
import PercolationClusterHomogenization.Percolation.RestrictedReachability
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import LatticeProb.Prob.Percolation.LatticeBondTranslationLaw

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim Rigidity.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### The Euclidean norm -/

lemma l3_norm2_eq (v : Fin d → ℝ) :
    norm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold norm2
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

lemma l3_norm2_continuous : Continuous (norm2 : (Fin d → ℝ) → ℝ) := by
  unfold norm2
  fun_prop

lemma l3_norm2_sq (v : Fin d → ℝ) : norm2 v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l3_norm2_nonneg (v : Fin d → ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma l3_norm2_comm (a b : Fin d → ℝ) : norm2 (a - b) = norm2 (b - a) := by
  rw [l3_norm2_eq, l3_norm2_eq, WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

lemma l3_norm2_tri (a b c : Fin d → ℝ) : norm2 (a - c) ≤ norm2 (a - b) + norm2 (b - c) := by
  simp only [l3_norm2_eq, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma l3_norm2_ge (a b : Fin d → ℝ) : norm2 a - norm2 (a - b) ≤ norm2 b := by
  rw [l3_norm2_eq a, l3_norm2_eq (a - b), l3_norm2_eq b, WithLp.toLp_sub]
  have := norm_sub_norm_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b)
  linarith

lemma l3_direction_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y c : E)
    (hy : y ≠ 0) (hc : c ≠ 0) : ‖‖y‖⁻¹ • y - ‖c‖⁻¹ • c‖ ≤ 2 * ‖y - c‖ / ‖c‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h : ‖y‖⁻¹ • y - ‖c‖⁻¹ • c = ‖c‖⁻¹ • (y - c) + (‖y‖⁻¹ - ‖c‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖(‖y‖⁻¹ - ‖c‖⁻¹) • y‖ ≤ ‖y - c‖ / ‖c‖ := by
    have he : ‖y‖⁻¹ - ‖c‖⁻¹ = (‖c‖ - ‖y‖) / (‖c‖ * ‖y‖) := by
      rw [inv_sub_inv hy'.ne' hc'.ne', mul_comm ‖y‖]
    rw [norm_smul, he, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hc' hy'),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hy'.ne']
    refine div_le_div_of_nonneg_right ?_ hc'.le
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm, two_mul, add_div, inv_mul_eq_div]
  exact add_le_add le_rfl h2

/-- A small change of a vector changes its direction little. -/
lemma l3_direction (a b v0 : Fin d → ℝ) (δ m e : ℝ) (hm : 0 < m) (hb : m ≤ norm2 b)
    (he : norm2 (a - b) ≤ e) (hem : e < m) (hdir : HasDirection b v0 δ) :
    HasDirection a v0 (2 * e / m + δ) := by
  have hbpos : 0 < norm2 b := lt_of_lt_of_le hm hb
  have hapos : 0 < norm2 a := by
    have h := l3_norm2_ge b a
    rw [l3_norm2_comm] at h
    linarith
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, l3_norm2_eq, WithLp.toLp_zero, norm_zero] at hapos
    exact lt_irrefl _ hapos
  have hA : (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h
    rw [l3_norm2_eq, h, norm_zero] at hapos
    exact lt_irrefl _ hapos
  have hB : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h
    rw [l3_norm2_eq, h, norm_zero] at hbpos
    exact lt_irrefl _ hbpos
  have h1 : norm2 ((norm2 a)⁻¹ • a - (norm2 b)⁻¹ • b) ≤ 2 * e / m := by
    have h := l3_direction_aux _ _ hA hB
    rw [l3_norm2_eq (_ - _), WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_smul,
      l3_norm2_eq a, l3_norm2_eq b]
    refine h.trans ?_
    rw [← WithLp.toLp_sub, ← l3_norm2_eq (a - b), ← l3_norm2_eq b]
    have he0 : 0 ≤ e := (l3_norm2_nonneg _).trans he
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he zero_le_two) hm hb
  exact ⟨ha0, (l3_norm2_tri _ ((norm2 b)⁻¹ • b) _).trans (add_le_add h1 hdir.2)⟩

lemma l3_direction_measurable (v0 : Fin d → ℝ) (δ : ℝ) :
    MeasurableSet {v : Fin d → ℝ | HasDirection v v0 δ} := by
  have hn : Measurable (norm2 : (Fin d → ℝ) → ℝ) := l3_norm2_continuous.measurable
  refine (measurableSet_singleton (0 : Fin d → ℝ)).compl.inter ?_
  exact measurableSet_le (hn.comp ((hn.inv.smul measurable_id).sub measurable_const))
    measurable_const

/-! ### Connectivity inside a region -/

lemma l3_walk_iff (Q : Set (Vertex d)) (x z : Vertex d) :
    (∃ w : (openGraph ω).Walk x z, ∀ v ∈ w.support, v ∈ Q) ↔
      x ∈ Q ∧ (openIn ω Q).Reachable x z := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨hw _ (by simp), SimpleGraph.Reachable.refl _⟩
    | @cons a b c hab q ih =>
      have ha : a ∈ Q := hw a (by simp)
      obtain ⟨hb, hr⟩ := ih fun v hv => hw v (by simp [hv])
      have hadj : (openIn ω Q).Adj a b := ⟨hab, ha, hb⟩
      exact ⟨ha, hadj.reachable.trans hr⟩
  · rintro ⟨hx, ⟨w⟩⟩
    induction w with
    | nil => exact ⟨.nil, by simpa using hx⟩
    | cons hab q ih =>
      obtain ⟨w', hw'⟩ := ih hab.2.2
      refine ⟨.cons hab.1 w', fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hx
      · exact hw' v hv

lemma l3_boundary_measurable (x y : Vertex d) (R : ℕ) :
    MeasurableSet {ω : Configuration d | x ∈ boundaryCluster ω y R} := by
  have h : {ω : Configuration d | x ∈ boundaryCluster ω y R}
      = ⋃ z, ⋃ _ : z ∈ cube y R ∧ z ∉ innerCube y R,
          {ω | x ∈ cube y R ∧ (openIn ω (cube y R)).Reachable x z} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨z, h1, h2, h3⟩ => ⟨z, ⟨h1, h2⟩, (l3_walk_iff _ x z).mp h3⟩,
      fun ⟨z, ⟨h1, h2⟩, h3⟩ => ⟨z, h1, h2, (l3_walk_iff _ x z).mpr h3⟩⟩
  rw [h]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => ?_
  exact (MeasurableSet.const _).inter (measurableSet_openIn_reachable _ _ _)

/-- A walk from the interior of a cube to the outside passes the face boundary. -/
lemma l3_exit (y : Vertex d) (R : ℕ) {x u : Vertex d} (w : (openGraph ω).Walk x u)
    (hx : x ∈ innerCube y R) (hu : u ∉ cube y R) :
    x ∈ boundaryCluster ω y R := by
  have hstep : ∀ a b : Vertex d, (openGraph ω).Adj a b → a ∈ innerCube y R → b ∈ cube y R := by
    intro a b hab ha i
    have hn : (nearestNeighborGraph d).Adj a b := openGraph_le ω hab
    have h1 : latticeL1Dist a b = 1 := lattice_adj_iff_l1Dist.mp hn
    have h2 : |a i - b i| ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => |a k - b k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h3 := ha i
    rw [abs_lt] at h3
    rw [abs_le] at h2 ⊢
    omega
  have key : ∀ {x u : Vertex d} (w : (openGraph ω).Walk x u), x ∈ innerCube y R → u ∉ cube y R →
      ∃ z ∈ cube y R, z ∉ innerCube y R ∧
        ∃ w : (openGraph ω).Walk x z, ∀ v ∈ w.support, v ∈ cube y R := by
    intro x u w
    induction w with
    | nil => exact fun hx hu => (hu fun i => (hx i).le).elim
    | @cons a b c hab q ih =>
      intro ha hc
      have haQ : a ∈ cube y R := fun i => (ha i).le
      have hbQ := hstep a b hab ha
      by_cases hb : b ∈ innerCube y R
      · obtain ⟨z, hz, hzi, w', hw'⟩ := ih hb hc
        refine ⟨z, hz, hzi, .cons hab w', fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact haQ
        · exact hw' v hv
      · refine ⟨b, hbQ, hb, .cons hab .nil, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact haQ
        · exact hbQ
  exact key w hx hu

/-! ### Translations -/

lemma l3_adj_shift (z a b : Vertex d) (ω : Configuration d) :
    (openGraph (configurationTranslation (-z) ω)).Adj a b ↔ (openGraph ω).Adj (z + a) (z + b) := by
  have h := openGraph_adj_translation_iff (-z) ω (z + a) (z + b)
  rwa [add_comm z a, add_comm z b, add_neg_cancel_right, add_neg_cancel_right,
    add_comm a z, add_comm b z] at h

def l3_iso (z : Vertex d) (ω : Configuration d) :
    openGraph (configurationTranslation (-z) ω) ≃g openGraph ω where
  toEquiv := Equiv.addLeft z
  map_rel_iff' := by
    intro a b
    exact (l3_adj_shift z a b ω).symm

lemma l3_reach_shift (z a b : Vertex d) (ω : Configuration d) :
    (openGraph (configurationTranslation (-z) ω)).Reachable a b ↔
      (openGraph ω).Reachable (z + a) (z + b) :=
  (SimpleGraph.Iso.reachable_iff (φ := l3_iso z ω) (u := a) (v := b)).symm

lemma l3_infinite_shift (z x : Vertex d) (ω : Configuration d) :
    configurationTranslation (-z) ω ∈ infiniteComponentEvent x ↔
      ω ∈ infiniteComponentEvent (z + x) := by
  classical
  rw [mem_infiniteComponentEvent_iff, mem_infiniteComponentEvent_iff]
  constructor
  · intro h s
    obtain ⟨y, hy, hr⟩ := h (s.image fun v => -z + v)
    refine ⟨z + y, fun hm => hy ?_, (l3_reach_shift z x y ω).mp hr⟩
    exact Finset.mem_image.mpr ⟨_, hm, neg_add_cancel_left z y⟩
  · intro h s
    obtain ⟨y, hy, hr⟩ := h (s.image fun v => z + v)
    refine ⟨-z + y, fun hm => hy ?_, (l3_reach_shift z x (-z + y) ω).mpr ?_⟩
    · exact Finset.mem_image.mpr ⟨_, hm, add_neg_cancel_left z y⟩
    · rwa [add_neg_cancel_left]

lemma l3_cube_shift (z y x : Vertex d) (R : ℕ) : z + x ∈ cube (z + y) R ↔ x ∈ cube y R := by
  simp only [cube, Set.mem_setOf_eq, Pi.add_apply, add_sub_add_left_eq_sub]

lemma l3_inner_shift (z y x : Vertex d) (R : ℕ) :
    z + x ∈ innerCube (z + y) R ↔ x ∈ innerCube y R := by
  simp only [innerCube, Set.mem_setOf_eq, Pi.add_apply, add_sub_add_left_eq_sub]

lemma l3_boundary_shift (z y x : Vertex d) (R : ℕ) (ω : Configuration d) :
    x ∈ boundaryCluster (configurationTranslation (-z) ω) y R ↔
      z + x ∈ boundaryCluster ω (z + y) R := by
  constructor
  · rintro ⟨u, hu, hui, w, hw⟩
    refine ⟨z + u, (l3_cube_shift z y u R).mpr hu, fun h => hui ((l3_inner_shift z y u R).mp h),
      w.map (l3_iso z ω).toHom, fun v hv => ?_⟩
    have hv2 : v ∈ w.support.map (l3_iso z ω).toHom := by
      rw [← SimpleGraph.Walk.support_map]
      exact hv
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv2
    exact (l3_cube_shift z y v' R).mpr (hw v' hv')
  · rintro ⟨u, hu, hui, w, hw⟩
    have hcancel : ∀ v : Vertex d, z + (-z + v) = v := fun v => add_neg_cancel_left z v
    refine ⟨-z + u, (l3_cube_shift z y _ R).mp (by rwa [hcancel]),
      fun h => hui (by rw [← hcancel u]; exact (l3_inner_shift z y _ R).mpr h), ?_⟩
    have key : ∀ {a b : Vertex d} (w : (openGraph ω).Walk a b), (∀ v ∈ w.support,
        v ∈ cube (z + y) R) → ∀ a' b' : Vertex d, z + a' = a → z + b' = b →
        ∃ w' : (openGraph (configurationTranslation (-z) ω)).Walk a' b',
          ∀ v ∈ w'.support, v ∈ cube y R := by
      intro a b w
      induction w with
      | nil =>
        intro hs a' b' ha hb
        have hab : a' = b' := add_left_cancel (ha.trans hb.symm)
        subst hab
        refine ⟨.nil, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        subst hv
        exact (l3_cube_shift z y _ R).mp (ha.symm ▸ hs _ (by simp))
      | @cons a c b hac q ih =>
        intro hs a' b' ha hb
        obtain ⟨w', hw'⟩ := ih (fun v hv => hs v (by simp [hv])) (-z + c) b' (hcancel c) hb
        have hadj : (openGraph (configurationTranslation (-z) ω)).Adj a' (-z + c) := by
          rw [l3_adj_shift, ha, hcancel]
          exact hac
        refine ⟨.cons hadj w', fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact (l3_cube_shift z y _ R).mp (ha.symm ▸ hs _ (by simp))
        · exact hw' v hv
    exact key w hw x (-z + u) rfl (hcancel u)

lemma l3_InE1_shift (K : ℕ) (P : List (Vertex d)) (z : Vertex d) (ω : Configuration d) :
    InE1 K P (configurationTranslation (-z) ω) 0 ↔ InE1 K P ω z := by
  have hn : ∀ a b : Vertex d, (nearestNeighborGraph d).Adj (z + a) (z + b) ↔
      (nearestNeighborGraph d).Adj a b := by
    intro a b
    rw [add_comm z a, add_comm z b]
    exact nearestNeighborGraph_adj_add_iff a b z
  have hc : ∀ a : Vertex d, z + a ∈ cube z K ↔ a ∈ cube 0 K := by
    intro a
    have := l3_cube_shift z 0 a K
    rwa [add_zero] at this
  have hi : ∀ a : Vertex d, z + a ∈ innerCube z K ↔ a ∈ innerCube 0 K := by
    intro a
    have := l3_inner_shift z 0 a K
    rwa [add_zero] at this
  have hcancel : ∀ v : Vertex d, z + (-z + v) = v := fun v => add_neg_cancel_left z v
  constructor
  · intro H x y
    have h := H (-z + x) (-z + y)
    have e : ∀ v : Vertex d, v - z = -z + v := fun v => by abel
    rw [← hn, ← hc, ← hc, ← hi, ← hi, l3_adj_shift] at h
    simp only [hcancel, sub_zero] at h
    rw [e x, e y]
    exact h
  · intro H x y
    have h := H (z + x) (z + y)
    rw [hn, hc, hc, hi, hi] at h
    simp only [add_sub_cancel_left] at h
    simp only [sub_zero, l3_adj_shift]
    exact h

/-! ### Elementary limits -/

lemma l3_pow_exp (A c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ K : ℕ in atTop, A * (K : ℝ) ^ n < Real.exp (c * K) := by
  have h : Tendsto (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-c * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have h' := (h.comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_lt_const one_pos] with K hK
  simp only [Function.comp_apply, Real.rpow_natCast, neg_mul, Real.exp_neg] at hK
  rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hK
  exact hK

/-! ### The part -/

theorem localEvents_holds : LocalEvents := by
  intro hGF hLC h51 hSC d _ p hs A C P hbr hdens V η hV hη hη24 hnet
  classical
  have hd : 2 ≤ d := hs.1
  obtain ⟨c₀, C₂, hc₀, hC₂, hsec⟩ := hSC d p hs A C P hbr hdens V η hV hnet
  obtain ⟨Cb, cb, hCb, hcb, N, h51'⟩ := h51 d p hs
  refine ⟨c₀, C₂, hc₀, hC₂, ?_⟩
  set μ := latticeBondLaw d p with hμ
  obtain ⟨hgm, hgst, _⟩ := hGF d p hs
  set X : ℕ → ℝ := fun K => (K : ℝ) ^ (d - 1) with hXdef
  have hXK : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ X K := by
    intro K hK
    exact le_self_pow₀ (by exact_mod_cast hK) (by omega)
  have hXtop : Tendsto X atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hXK) tendsto_natCast_atTop_atTop
  have huniq : ∀ᵐ ω ∂μ, HasUniqueInfiniteOpenComponent ω := by
    have h1 := uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hs.2.1
    exact (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr h1
  have hVc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hbig1 : ∀ᶠ K : ℕ in atTop, 9 * (K : ℝ) ^ 1 < Real.exp (4 * C₂ * K) :=
    l3_pow_exp 9 (4 * C₂) (by positivity) 1
  have hbig2 : ∀ᶠ K : ℕ in atTop,
      128 * Cb / (η ^ 2 * c₀ ^ 2) * (K : ℝ) ^ (2 * d) < Real.exp (C₂ * K) :=
    l3_pow_exp _ C₂ hC₂ _
  have hR1top : Tendsto (fun K => ⌊Real.exp (4 * C₂ * X K)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (hXtop.const_mul_atTop (by positivity)))
  filter_upwards [hsec, hbr, hbig1, hbig2, hR1top.eventually_ge_atTop N,
    hXtop.eventually_ge_atTop (2 * Cb), hXtop.eventually_ge_atTop ((1 + 5 * C₂) / (cb * C₂ ^ 2)),
    (Real.tendsto_exp_atTop.comp (hXtop.const_mul_atTop (show 0 < 4 * C₂ by positivity)))
      |>.eventually_ge_atTop (2 * (V.card : ℝ)), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop c₀]
    with K hK hbrK h9 h128 hRN hX1 hX2 hXV hK1 hKc
  obtain ⟨v0, hv0, hGood⟩ := hK
  refine ⟨v0, hv0, ?_⟩
  set R1 : ℕ := ⌊Real.exp (4 * C₂ * (K : ℝ) ^ (d - 1))⌋₊ with hR1
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hXpos : (1 : ℝ) ≤ X K := le_trans (by exact_mod_cast hK1) (hXK K hK1)
  have h8K : 8 * K ≤ R1 := by
    refine Nat.le_floor ?_
    have h1 : Real.exp (4 * C₂ * K) ≤ Real.exp (4 * C₂ * X K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hXK K hK1) (by positivity))
    rw [pow_one] at h9
    push_cast
    change (8 : ℝ) * K ≤ Real.exp (4 * C₂ * X K)
    linarith
  have hR1half : Real.exp (4 * C₂ * X K) / 2 ≤ (R1 : ℝ) := by
    have h5 : Real.exp (4 * C₂ * X K) < (R1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h7 : (1 : ℝ) ≤ (R1 : ℝ) := by
      have : 1 ≤ R1 := by omega
      exact_mod_cast this
    linarith
  have hR1pos : (0 : ℝ) < R1 := lt_of_lt_of_le (by positivity) hR1half
  -- the edge
  have hPlen : 481 ≤ (P K).length := hbrK.2.2.2.2.2.2.1
  obtain ⟨a, b, c, rest, hP⟩ : ∃ a b c rest, P K = a :: b :: c :: rest := by
    match hPK : P K with
    | a :: b :: c :: rest => exact ⟨a, b, c, rest, rfl⟩
    | [] => rw [hPK] at hPlen; simp at hPlen
    | [_] => rw [hPK] at hPlen; simp at hPlen
    | [_, _] => rw [hPK] at hPlen; simp at hPlen
  have hs0 : (P K).getD 0 0 = a := by rw [hP]; rfl
  have ht0 : (P K).getD 1 0 = b := by rw [hP]; rfl
  have haQ : a ∈ cube (0 : Vertex d) K := hbrK.2.2.2.2.1 a (by rw [hP]; simp)
  have hbI : b ∈ innerCube (0 : Vertex d) K := hbrK.2.2.2.2.2.1 b (by
    rw [hP, List.tail_cons, List.dropLast_cons_cons]
    exact List.mem_cons_self)
  have hbQ : b ∈ cube (0 : Vertex d) K := fun i => (hbI i).le
  have hab : (nearestNeighborGraph d).Adj a b := by
    have hch := hbrK.2.2.2.1
    rw [hP] at hch
    exact (List.isChain_cons_cons.mp hch).1
  have hsmallcube : ∀ x : Vertex d, x ∈ cube (0 : Vertex d) K → x ∈ cube (0 : Vertex d) (R1 / 8) := by
    intro x hx i
    refine (hx i).trans ?_
    exact_mod_cast (show K ≤ R1 / 8 by omega)
  obtain ⟨y0, hy0, hint, hfin⟩ := h51' R1 hRN a b hab (hsmallcube a haQ) (hsmallcube b hbQ)
  have hy0i : ∀ i, |y0 i| ≤ (R1 : ℤ) / 4 := by
    intro i
    have := hy0 i
    rw [Pi.zero_apply, sub_zero] at this
    exact_mod_cast this
  -- cubes
  have hQK : ∀ z x : Vertex d, x ∈ cube z K → x ∈ cube (z + y0) R1 := by
    intro z x hx i
    have h1 := hx i
    have h2 := hy0i i
    have h3 := abs_sub (x i - z i) (y0 i)
    rw [show x i - z i - y0 i = x i - (z + y0) i by rw [Pi.add_apply]; ring] at h3
    have h4 : (K : ℤ) + (R1 : ℤ) / 4 ≤ R1 := by omega
    exact (h3.trans (add_le_add h1 h2)).trans h4
  have haz : ∀ z : Vertex d, z + a ∈ cube z K := by
    intro z i
    have := haQ i
    rw [Pi.zero_apply, sub_zero] at this
    rwa [Pi.add_apply, add_sub_cancel_left]
  have hbz : ∀ z : Vertex d, z + b ∈ cube z K := by
    intro z i
    have := hbQ i
    rw [Pi.zero_apply, sub_zero] at this
    rwa [Pi.add_apply, add_sub_cancel_left]
  set δ : ℝ := η * (c₀ / (K : ℝ) ^ d) / 4 with hδ
  have hKd : (0 : ℝ) < (K : ℝ) ^ d := pow_pos hKpos d
  set m : ℝ := c₀ / (K : ℝ) ^ d with hm
  have hm0 : 0 < m := div_pos hc₀ hKd
  have hm1 : m ≤ 1 := by
    rw [hm, div_le_one hKd]
    exact hKc.trans (le_self_pow₀ (by exact_mod_cast hK1) (by omega))
  have hδ0 : 0 < δ := by
    rw [hδ]
    have := mul_pos hη hm0
    linarith
  have hδm : δ ≤ m / 96 := by
    rw [hδ]
    have := mul_le_mul_of_nonneg_right hη24 hm0.le
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  -- measurability of the local events
  have hlg : ∀ y s t : Vertex d, Measurable (fun ω : Configuration d => localGrad ω y R1 s t) :=
    fun y s t => measurable_pi_lambda _ fun i => (hLC d y R1).2.2.1 s t i
  have hmeas : ∀ z : Vertex d, MeasurableSet (localEvent K (P K) y0 R1 c₀ η v0 z) := by
    intro z
    have hadj : ∀ x y : Vertex d, Measurable (fun ω : Configuration d => (openGraph ω).Adj x y) :=
      fun x y => measurableSet_setOf.mp (measurableSet_openGraph_adj x y)
    have h1 : MeasurableSet {ω : Configuration d | InE1 K (P K) ω z} := by
      refine measurableSet_setOf.mpr ?_
      unfold InE1
      refine Measurable.forall fun x => Measurable.forall fun y => ?_
      refine measurable_const.imp (measurable_const.imp (measurable_const.imp
        (measurable_const.imp ?_)))
      exact (measurable_const.imp (hadj x y)).and
        (measurable_const.imp (measurable_const.imp (hadj x y).not))
    have h2 := measurableSet_openGraph_adj (z + (P K).getD 0 0) (z + (P K).getD 1 0)
    have h3 := l3_boundary_measurable (z + (P K).getD 0 0) (z + y0) R1
    have h4 : MeasurableSet {ω : Configuration d | 3 / 4 * m ≤ norm2 (localGrad ω (z + y0) R1
        (z + (P K).getD 0 0) (z + (P K).getD 1 0))} :=
      measurableSet_le measurable_const (l3_norm2_continuous.measurable.comp (hlg _ _ _))
    have h5 : MeasurableSet {ω : Configuration d | HasDirection (localGrad ω (z + y0) R1
        (z + (P K).getD 0 0) (z + (P K).getD 1 0)) v0 (3 / 2 * η)} :=
      (l3_direction_measurable v0 (3 / 2 * η)).preimage (hlg _ _ _)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  -- translations
  have hshift : ∀ z : Vertex d, localEvent K (P K) y0 R1 c₀ η v0 z
      = configurationTranslation (-z) ⁻¹' localEvent K (P K) y0 R1 c₀ η v0 0 := by
    intro z
    ext ω
    have hlgs : ∀ s t : Vertex d, localGrad (configurationTranslation (-z) ω) y0 R1 s t
        = localGrad ω (z + y0) R1 (z + s) (z + t) := by
      intro s t
      rw [(hLC d y0 R1).2.2.2 (-z) ω s t]
      simp only [sub_neg_eq_add, add_comm z]
    simp only [localEvent, Set.mem_preimage, Set.mem_setOf_eq, zero_add, l3_InE1_shift,
      l3_adj_shift, l3_boundary_shift, hlgs]
  have hTmp : ∀ z : Vertex d, MeasurePreserving (configurationTranslation (-z)) μ μ :=
    fun z => measurePreserving_configurationTranslation p (-z)
  -- the good translate
  have hgoodae : ∀ᵐ ω ∂μ, ∀ z : Vertex d, ω ∈ localEvent K (P K) y0 R1 c₀ η v0 z →
      ω ∉ approxFailure K (P K) y0 R1 c₀ η z →
      ∃ h : HasUniqueInfiniteOpenComponent ω,
        z ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
        m / 2 ≤ norm2 (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0)) ∧
        HasDirection (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0)) v0 (3 * η) := by
    filter_upwards [huniq] with ω h z hloc hnot
    obtain ⟨hIn, hadj, hbd, hlarge, hdir⟩ := hloc
    have hsupp : z + (P K).getD 0 0 ∈ (uniqueInfiniteComponent h).supp := by
      by_contra hn
      exact hnot ⟨h, hadj, Or.inl ⟨hbd, hn⟩⟩
    have herr : norm2 (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0)
        - localGrad ω (z + y0) R1 (z + (P K).getD 0 0) (z + (P K).getD 1 0)) < δ := by
      by_contra hn
      exact hnot ⟨h, hadj, Or.inr ⟨hsupp, not_lt.mp hn⟩⟩
    refine ⟨h, ⟨hIn, hsupp⟩, ?_, ?_⟩
    · have h1 := l3_norm2_ge
        (localGrad ω (z + y0) R1 (z + (P K).getD 0 0) (z + (P K).getD 1 0))
        (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0))
      rw [l3_norm2_comm] at h1
      linarith
    · have h1 := l3_direction _ _ v0 _ (3 / 4 * m) δ (by linarith) hlarge herr.le
        (by linarith) hdir
      refine ⟨h1.1, h1.2.trans ?_⟩
      have h2 : 2 * δ / (3 / 4 * m) = 2 * η / 3 := by
        rw [hδ]
        field_simp
        try ring
      rw [h2]
      linarith
  -- the failure is rare
  set E : Set (Configuration d) := {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    a ∈ (uniqueInfiniteComponent h).supp ∧ (openGraph ω).Adj a b} with hE
  set f : Configuration d → ℝ := Set.indicator E
    (fun ω => min 1 (∑ i, (grad ω a b i - localGrad ω y0 R1 a b i) ^ 2)) with hf
  have hEm : MeasurableSet E := by
    have h : E = uniqueInfiniteComponentEvent d
        ∩ (infiniteComponentEvent a ∩ {ω | (openGraph ω).Adj a b}) := by
      ext ω
      constructor
      · rintro ⟨h, h1, h2⟩
        exact ⟨h, (mem_uniqueInfiniteComponent_iff h a).mp h1, h2⟩
      · rintro ⟨h, h1, h2⟩
        exact ⟨h, (mem_uniqueInfiniteComponent_iff h a).mpr h1, h2⟩
    rw [h]
    exact (measurableSet_uniqueInfiniteComponentEvent d).inter
      ((measurableSet_infiniteComponentEvent a).inter (measurableSet_openGraph_adj a b))
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Set.indicator_nonneg
    (fun _ _ => le_min zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ω
  have hfint : Integrable f μ := by
    have hfm : AEMeasurable f μ := by
      refine (AEMeasurable.min aemeasurable_const ?_).indicator hEm
      exact Finset.aemeasurable_fun_sum _ fun i _ =>
        ((hgm a b i).sub ((hLC d y0 R1).2.2.1 a b i).aemeasurable).pow_const 2
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hf0 ω)]
    exact Set.indicator_le' (fun _ _ => min_le_left _ _) (fun _ _ => zero_le_one) ω
  have hfail0 : μ (approxFailure K (P K) y0 R1 c₀ η 0)
      ≤ ENNReal.ofReal (Real.exp (-(5 * C₂ * X K))) := by
    set half : ℝ := Real.exp (-(5 * C₂ * X K)) / 2 with hhalf
    have hhalf0 : 0 < half := div_pos (Real.exp_pos _) two_pos
    have hsub : approxFailure K (P K) y0 R1 c₀ η 0
        ⊆ {ω | ∃ h : HasUniqueInfiniteOpenComponent ω, (openGraph ω).Adj a b ∧
            a ∈ boundaryCluster ω y0 R1 ∧ a ∉ (uniqueInfiniteComponent h).supp}
          ∪ {ω | δ ^ 2 ≤ f ω} := by
      rintro ω ⟨h, hadj, hor⟩
      simp only [zero_add, hs0, ht0] at hadj hor
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h, hadj, h1, h2⟩
      · refine Or.inr ?_
        have hmem : ω ∈ E := ⟨h, h1, hadj⟩
        show δ ^ 2 ≤ f ω
        rw [hf, Set.indicator_of_mem hmem]
        refine le_min (pow_le_one₀ hδ0.le hδ1) ?_
        have h3 := pow_le_pow_left₀ hδ0.le h2 2
        rw [l3_norm2_sq] at h3
        exact h3
    have hA1 : μ {ω | ∃ h : HasUniqueInfiniteOpenComponent ω, (openGraph ω).Adj a b ∧
        a ∈ boundaryCluster ω y0 R1 ∧ a ∉ (uniqueInfiniteComponent h).supp}
        ≤ ENNReal.ofReal half := by
      refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : Real.exp (2 * C₂ * X K) / 2 ≤ Real.sqrt R1 := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : (Real.exp (2 * C₂ * X K) / 2) ^ 2 = Real.exp (4 * C₂ * X K) / 4 := by
          rw [div_pow, ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * (2 * C₂ * X K) = 4 * C₂ * X K by push_cast; ring]
          norm_num
        rw [h1]
        have := Real.exp_pos (4 * C₂ * X K)
        linarith
      have hexp : (2 * C₂ * X K) ^ 2 / 2 ≤ Real.exp (2 * C₂ * X K) := by
        have h := Real.quadratic_le_exp_of_nonneg (x := 2 * C₂ * X K) (by positivity)
        have : 0 ≤ 2 * C₂ * X K := by positivity
        linarith
      have hmain : Real.log (2 * Cb) + 5 * C₂ * X K ≤ cb * Real.sqrt R1 := by
        have h1 : Real.log (2 * Cb) ≤ X K :=
          (Real.log_le_self (by positivity)).trans hX1
        have h2 : 1 + 5 * C₂ ≤ cb * C₂ ^ 2 * X K := by
          rw [div_le_iff₀ (by positivity)] at hX2
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ X K by linarith)
        have h4 : (2 * C₂ * X K) ^ 2 / 4 ≤ Real.sqrt R1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hcb.le
        nlinarith
      have h6 : 2 * Cb * Real.exp (5 * C₂ * X K) ≤ Real.exp (cb * Real.sqrt R1) := by
        rw [← Real.exp_log (show 0 < 2 * Cb by positivity), ← Real.exp_add]
        exact Real.exp_le_exp.mpr hmain
      rw [hhalf, Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      linarith
    have hA2 : μ {ω | δ ^ 2 ≤ f ω} ≤ ENNReal.ofReal half := by
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hfint (δ ^ 2)
      have h1 : μ.real {ω | δ ^ 2 ≤ f ω} ≤ half := by
        refine le_of_mul_le_mul_left (hmk.trans (hint.trans ?_)) (pow_pos hδ0 2)
        have hr : (R1 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 4 * Real.exp (-(6 * C₂ * X K)) := by
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hR1half
            (show (-(3 / 2) : ℝ) ≤ 0 by norm_num)
          refine h2.trans ?_
          rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
            show 4 * C₂ * X K * (-(3 / 2)) = -(6 * C₂ * X K) by ring,
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans (le_of_eq ?_)
          rw [Real.rpow_two]
          norm_num
        have h3 : 128 * Cb / (η ^ 2 * c₀ ^ 2) * (K : ℝ) ^ (2 * d) ≤ Real.exp (C₂ * X K) :=
          h128.le.trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hXK K hK1) hC₂.le))
        have h4 : δ ^ 2 * (128 * Cb / (η ^ 2 * c₀ ^ 2) * (K : ℝ) ^ (2 * d)) = 8 * Cb := by
          rw [hδ, hm, pow_mul']
          field_simp
          try ring
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
        rw [h4] at h5
        have h6 : Real.exp (-(6 * C₂ * X K)) * Real.exp (C₂ * X K)
            = Real.exp (-(5 * C₂ * X K)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h7 : 8 * Cb * Real.exp (-(6 * C₂ * X K))
            ≤ δ ^ 2 * Real.exp (-(5 * C₂ * X K)) := by
          rw [← h6]
          exact (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans
            (le_of_eq (by ring))
        refine (mul_le_mul_of_nonneg_left hr hCb.le).trans ?_
        rw [hhalf]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | δ ^ 2 ≤ f ω})]
      exact ENNReal.ofReal_le_ofReal h1
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hA1 hA2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hhalf0.le hhalf0.le, hhalf, add_halves]
  have hfail : ∀ z : Vertex d, μ (approxFailure K (P K) y0 R1 c₀ η z)
      ≤ ENNReal.ofReal (Real.exp (-(5 * C₂ * X K))) := by
    intro z
    have hsub : (approxFailure K (P K) y0 R1 c₀ η z : Set (Configuration d))
        ≤ᵐ[μ] (configurationTranslation (-z) ⁻¹' approxFailure K (P K) y0 R1 c₀ η 0
          : Set (Configuration d)) := by
      filter_upwards [(hTmp z).quasiMeasurePreserving.ae huniq, hgst (-z)] with ω h' hg
      intro hmem
      obtain ⟨h, hadj, hor⟩ := hmem
      show configurationTranslation (-z) ω ∈ approxFailure K (P K) y0 R1 c₀ η 0
      have hsupp : ∀ x : Vertex d, x ∈ (uniqueInfiniteComponent h').supp ↔
          z + x ∈ (uniqueInfiniteComponent h).supp := by
        intro x
        rw [mem_uniqueInfiniteComponent_iff, mem_uniqueInfiniteComponent_iff, l3_infinite_shift]
      have hlgs : ∀ s' t' : Vertex d, localGrad (configurationTranslation (-z) ω) y0 R1 s' t'
          = localGrad ω (z + y0) R1 (z + s') (z + t') := by
        intro s' t'
        rw [(hLC d y0 R1).2.2.2 (-z) ω s' t']
        simp only [sub_neg_eq_add, add_comm z]
      have hgs : ∀ s' t' : Vertex d, grad (configurationTranslation (-z) ω) s' t'
          = grad ω (z + s') (z + t') := by
        intro s' t'
        rw [hg s' t']
        simp only [sub_neg_eq_add, add_comm z]
      refine ⟨h', ?_⟩
      simp only [zero_add, l3_adj_shift, l3_boundary_shift, hsupp, hlgs, hgs]
      exact ⟨hadj, hor⟩
    refine (measure_mono_ae hsub).trans ?_
    refine le_trans (measure_mono (Set.preimage_mono (subset_toMeasurable μ _))) ?_
    rw [(hTmp z).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    exact hfail0
  -- the local event is not rare
  have hprob : ∀ z : Vertex d, ENNReal.ofReal (Real.exp (-(C₂ * X K)) / (2 * V.card))
      ≤ μ (localEvent K (P K) y0 R1 c₀ η v0 z) := by
    intro z
    rw [hshift z, (hTmp z).measure_preimage (hmeas 0).nullMeasurableSet]
    set G : Set (Configuration d) := {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
      (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
      c₀ / (K : ℝ) ^ d ≤ norm2 (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) ∧
      HasDirection (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) v0 η} with hG
    have hsub : G ⊆ localEvent K (P K) y0 R1 c₀ η v0 0
        ∪ approxFailure K (P K) y0 R1 c₀ η 0 := by
      rintro ω ⟨h, ⟨hIn, hsupp⟩, hlarge, hdir⟩
      by_cases hfl : ω ∈ approxFailure K (P K) y0 R1 c₀ η 0
      · exact Or.inr hfl
      refine Or.inl ?_
      rw [zero_add, hs0] at hsupp
      rw [hs0, ht0] at hlarge hdir
      have hadj : (openGraph ω).Adj a b := by
        have h1 := hIn a b hab haQ hbQ (Or.inr hbI)
        refine h1.1 ?_
        rw [sub_zero, sub_zero]
        refine Or.inl ?_
        rw [hP]
        simp
      have hbd : a ∈ boundaryCluster ω y0 R1 := by
        have hinf := uniqueInfiniteComponent_infinite h
        have hfinc : (cube y0 R1).Finite := by
          refine Set.Finite.subset (Set.Finite.pi (t := fun i =>
            Set.Icc (y0 i - (R1 : ℤ)) (y0 i + R1)) fun _ => Set.finite_Icc _ _) ?_
          intro x hx i _
          have := abs_le.mp (hx i)
          exact ⟨by omega, by omega⟩
        obtain ⟨u, hu, hunot⟩ := (hinf.sdiff hfinc).nonempty
        have hreach : (openGraph ω).Reachable a u :=
          SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ hsupp hu
        obtain ⟨w⟩ := hreach
        refine l3_exit y0 R1 w (fun i => ?_) hunot
        have h1 := haQ i
        rw [Pi.zero_apply, sub_zero] at h1
        have h2 := hy0i i
        have h3 := abs_sub (a i) (y0 i)
        have h4 : (K : ℤ) + (R1 : ℤ) / 4 < R1 := by omega
        exact (h3.trans (add_le_add h1 h2)).trans_lt h4
      have herr : norm2 (grad ω a b - localGrad ω y0 R1 a b) < δ := by
        by_contra hn
        refine hfl ⟨h, ?_⟩
        simp only [zero_add, hs0, ht0]
        exact ⟨hadj, Or.inr ⟨hsupp, not_lt.mp hn⟩⟩
      have hlg1 : 3 / 4 * m ≤ norm2 (localGrad ω y0 R1 a b) := by
        have h1 := l3_norm2_ge (grad ω a b) (localGrad ω y0 R1 a b)
        linarith
      have hdir1 : HasDirection (localGrad ω y0 R1 a b) v0 (3 / 2 * η) := by
        have h1 := l3_direction (localGrad ω y0 R1 a b) (grad ω a b) v0 η m δ hm0 hlarge
          (by rw [l3_norm2_comm]; exact herr.le) (by linarith) hdir
        refine ⟨h1.1, h1.2.trans ?_⟩
        have h2 : 2 * δ / m = η / 2 := by
          rw [hδ]
          field_simp
          try ring
        rw [h2]
        linarith
      show _ ∧ _
      simp only [zero_add, hs0, ht0]
      exact ⟨hIn, hadj, hbd, hlg1, hdir1⟩
    set e : ℝ := Real.exp (-(C₂ * X K)) / (2 * V.card) with he
    have he0 : 0 ≤ e := div_nonneg (Real.exp_pos _).le (by linarith)
    have h5e : Real.exp (-(5 * C₂ * X K)) ≤ e := by
      have h1 : 2 * (V.card : ℝ) ≤ Real.exp (4 * C₂ * X K) := hXV
      have h2 : Real.exp (-(5 * C₂ * X K)) * Real.exp (4 * C₂ * X K)
          = Real.exp (-(C₂ * X K)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, le_div_iff₀ (mul_pos two_pos hVc), ← h2]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h2e : ENNReal.ofReal e + ENNReal.ofReal e
        ≤ μ (localEvent K (P K) y0 R1 c₀ η v0 0) + ENNReal.ofReal e := by
      have h1 : ENNReal.ofReal e + ENNReal.ofReal e
          = ENNReal.ofReal (Real.exp (-(C₂ * (K : ℝ) ^ (d - 1))) / V.card) := by
        rw [← ENNReal.ofReal_add he0 he0]
        congr 1
        rw [he]
        change _ = Real.exp (-(C₂ * X K)) / V.card
        ring
      rw [h1]
      refine hGood.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ?_)))
      exact hfail0.trans (ENNReal.ofReal_le_ofReal h5e)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2e
  -- independence
  have hlocal : ∀ (z : Vertex d) (ω ω' : Configuration d),
      (∀ e ∈ localBonds (cube (z + y0) R1), ω e = ω' e) →
      ω ∈ localEvent K (P K) y0 R1 c₀ η v0 z → ω' ∈ localEvent K (P K) y0 R1 c₀ η v0 z := by
    intro z ω ω' hagree hmem
    have hadj : ∀ x y : Vertex d, x ∈ cube (z + y0) R1 → y ∈ cube (z + y0) R1 →
        ((openGraph ω).Adj x y ↔ (openGraph ω').Adj x y) := by
      intro x y hx hy
      rw [openGraph_adj_iff, openGraph_adj_iff]
      refine exists_congr fun h => ?_
      have : ω (bondOfAdjacent h) = ω' (bondOfAdjacent h) := by
        refine hagree _ fun v hv => ?_
        have hv' : v ∈ s(x, y) := hv
        rcases Sym2.mem_iff.mp hv' with rfl | rfl
        · exact hx
        · exact hy
      rw [this]
    obtain ⟨hIn, hopen, hbd, hlarge, hdir⟩ := hmem
    have hsQ : z + (P K).getD 0 0 ∈ cube (z + y0) R1 := by
      rw [hs0]
      exact hQK z _ (haz z)
    have htQ : z + (P K).getD 1 0 ∈ cube (z + y0) R1 := by
      rw [ht0]
      exact hQK z _ (hbz z)
    obtain ⟨hbc, hlgeq⟩ := (hLC d (z + y0) R1).2.1 ω ω' fun e he => hagree e he
    have hlge := hlgeq _ hsQ _ htQ
    refine ⟨?_, (hadj _ _ hsQ htQ).mp hopen, ?_, ?_, ?_⟩
    · intro x y hn hx hy hi
      have h := hIn x y hn hx hy hi
      rwa [hadj x y (hQK z x hx) (hQK z y hy)] at h
    · rw [← hbc]
      exact hbd
    · rw [← hlge]
      exact hlarge
    · rw [← hlge]
      exact hdir
  have hsig : ∀ z : Vertex d, MeasurableSet[localBondSigma (cube (z + y0) R1)]
      (localEvent K (P K) y0 R1 c₀ η v0 z) := by
    intro z
    set U : Set (Vertex d) := cube (z + y0) R1 with hU
    set res : Configuration d → Configuration d :=
      fun ω e => if e ∈ localBonds U then ω e else false with hres
    have hm1' : ∀ e, @Measurable _ _ (localBondSigma U) _ (fun ω => res ω e) := by
      intro e
      by_cases he : e ∈ localBonds U
      · have h : (fun ω => res ω e) = fun ω : Configuration d => ω e := by
          funext ω
          simp only [hres, if_pos he]
        rw [h]
        exact Measurable.of_comap_le (le_iSup₂ (f := fun (e : Bond d) (_ : e ∈ localBonds U) =>
          MeasurableSpace.comap (fun ω : Configuration d => ω e) inferInstance) e he)
      · have h : (fun ω => res ω e) = fun _ : Configuration d => false := by
          funext ω
          simp only [hres, if_neg he]
        rw [h]
        exact measurable_const
    have hm' : @Measurable _ _ (localBondSigma U) _ res := by
      refine measurable_iff_comap_le.mpr ?_
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun e => ?_
      rw [MeasurableSpace.comap_comp]
      exact (hm1' e).comap_le
    have heq : res ⁻¹' localEvent K (P K) y0 R1 c₀ η v0 z
        = localEvent K (P K) y0 R1 c₀ η v0 z := by
      ext ω
      have hag : ∀ e ∈ localBonds U, res ω e = ω e := fun e he => by
        simp only [hres, if_pos he]
      exact ⟨fun h => hlocal z _ _ hag h, fun h => hlocal z _ _ (fun e he => (hag e he).symm) h⟩
    rw [← heq]
    exact hm' (hmeas z)
  have hind : iIndepSet (fun w : Vertex d =>
      localEvent K (P K) y0 R1 c₀ η v0 ((4 * (R1 : ℤ)) • w)) μ := by
    rw [iIndepSet_iff_meas_biInter (fun w => hmeas _)]
    intro S
    refine measure_biInter_localBond p (fun w => cube ((4 * (R1 : ℤ)) • w + y0) R1) _ ?_
      (fun w => hsig _) S
    intro w w' hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := hx i
    have h2 := hx' i
    have h3 := abs_sub_le (((4 * (R1 : ℤ)) • w + y0) i) (x i) (((4 * (R1 : ℤ)) • w' + y0) i)
    rw [abs_sub_comm _ (x i)] at h3
    have h4 : ((4 * (R1 : ℤ)) • w + y0) i - ((4 * (R1 : ℤ)) • w' + y0) i
        = (4 * (R1 : ℤ)) * (w i - w' i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h5 : 1 ≤ |w i - w' i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    have h6 : (4 * (R1 : ℤ)) * 1 ≤ (4 * (R1 : ℤ)) * |w i - w' i| :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    rw [h4, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * (R1 : ℤ))] at h3
    have h7 : (0 : ℤ) < R1 := by exact_mod_cast hR1pos
    linarith
  exact ⟨y0, hy0, hgoodae, hfail, hprob, hmeas, hind⟩

end IntegerRigidity.CutR
