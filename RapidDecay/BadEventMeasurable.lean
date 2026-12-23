/-
Measurability of the event of Theorem 1.1 (piece B), up to a
null set. A potential is the limit of the solutions of the Dirichlet problem on finite sets of
vertices, which are measurable since they solve finite linear systems; the corrected planes are
taken from the measurable rooted plane of the library.
-/
import RapidDecay.PotentialUnique
import RapidDecay.LibraryInputs
import LatticeProb.Prob.Percolation.MeasurableRootedPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ}

/-- The finitely many vertices that can be neighbors of `x`. -/
noncomputable def latticeNbrs (x : Vertex d) : Finset (Vertex d) :=
  (openGraph (fun _ : Bond d => true)).neighborFinset x

lemma mem_latticeNbrs_of_adj {ω : Configuration d} {x y : Vertex d} (h : (openGraph ω).Adj x y) :
    y ∈ latticeNbrs x := by
  obtain ⟨h', _⟩ := h
  rw [latticeNbrs, SimpleGraph.mem_neighborFinset]
  exact ⟨h', rfl⟩

/-- The matrix of the Dirichlet problem on `S`: minus the Laplacian in the rows of the vertices
of the infinite cluster, the identity in the other rows. -/
noncomputable def dirMatrix (ω : Configuration d) (S : Finset (Vertex d)) : Matrix S S ℝ :=
  fun x y =>
    if ω ∈ infiniteComponentEvent x.val then
      (if x = y then ∑ z ∈ latticeNbrs x.val, (if (openGraph ω).Adj x.val z then (1 : ℝ) else 0)
        else 0) - (if (openGraph ω).Adj x.val y.val then 1 else 0)
    else if x = y then 1 else 0

noncomputable def dirSource (ω : Configuration d) (f : Vertex d → ℝ) (S : Finset (Vertex d)) :
    S → ℝ :=
  fun x => if ω ∈ infiniteComponentEvent x.val then f x.val else 0

/-- The solution of the Dirichlet problem on `S`, extended by zero. -/
noncomputable def dirSol (ω : Configuration d) (f : Vertex d → ℝ) (S : Finset (Vertex d))
    (x : Vertex d) : ℝ :=
  if h : x ∈ S then ((dirMatrix ω S)⁻¹.mulVec (dirSource ω f S)) ⟨x, h⟩ else 0

/-! ### Measurability -/

lemma measurable_adjIndicator (x y : Vertex d) :
    Measurable fun ω : Configuration d => if (openGraph ω).Adj x y then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_openGraph_adj x y) measurable_const measurable_const

lemma measurable_dirMatrix (S : Finset (Vertex d)) (x y : S) :
    Measurable fun ω : Configuration d => dirMatrix ω S x y := by
  unfold dirMatrix
  refine Measurable.ite (measurableSet_infiniteComponentEvent x.val) ?_ measurable_const
  refine Measurable.sub ?_ (measurable_adjIndicator _ _)
  by_cases h : x = y
  · simp only [if_pos h]
    exact Finset.measurable_sum _ fun z _ => measurable_adjIndicator _ _
  · simp only [if_neg h]
    exact measurable_const

lemma measurable_det_of_entries {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℝ) (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM (σ i) i).const_smul (Equiv.Perm.sign σ)

lemma measurable_dirSol (f : Vertex d → ℝ) (S : Finset (Vertex d)) (x : Vertex d) :
    Measurable fun ω : Configuration d => dirSol ω f S x := by
  unfold dirSol
  by_cases h : x ∈ S
  swap
  · simp only [dif_neg h]
    exact measurable_const
  simp only [dif_pos h, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ ?_
  · simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
    refine (measurable_det_of_entries _ (measurable_dirMatrix S)).inv.mul
      (measurable_det_of_entries _ fun i j => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact measurable_dirMatrix S i j
  · exact Measurable.ite (measurableSet_infiniteComponentEvent y.val) measurable_const
      measurable_const

/-! ### The Dirichlet problem -/

/-- On an infinite component let `w` vanish at infinity, and suppose `Δw(x) = 0` at each `x` with
`|w x| > ε`, where `ε ≥ 0`. Then `|w| ≤ ε` everywhere. -/
lemma abs_le_of_harmonic_where_large {ω : Configuration d} (C : OpenComponent ω)
    (hC : C.supp.Infinite) (w : C → ℝ) (hw : VanishesAtInfinity C w) (ε : ℝ) (hε : 0 ≤ ε)
    (hharm : ∀ x, ε < |w x| → componentLaplacian C w x = 0) : ∀ x, |w x| ≤ ε := by
  have key : ∀ v : C → ℝ, VanishesAtInfinity C v →
      (∀ x, ε < v x → componentLaplacian C v x = 0) → ∀ x, v x ≤ ε := by
    intro v hv hvh x
    have hz : VanishesAtInfinity C fun y => max (v y - ε) 0 := by
      have h0 : Tendsto (fun y => max (v y - ε) 0) cofinite (𝓝 (max (0 - ε) 0)) :=
        (Filter.Tendsto.sub_const hv ε).max tendsto_const_nhds
      rwa [max_eq_right (by linarith : 0 - ε ≤ 0)] at h0
    have h := nonpos_of_subharmonic C hC _ hz (fun y hy => by
      have hy' : ε < v y := by
        by_contra hc
        have : max (v y - ε) 0 = 0 := max_eq_right (by linarith [not_lt.mp hc])
        linarith
      refine (hvh y hy').symm.trans_le ?_
      unfold componentLaplacian
      refine Finset.sum_le_sum fun z _ => ?_
      show v z - v y ≤ max (v z - ε) 0 - max (v y - ε) 0
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ v y - ε)]
      have := le_max_left (v z - ε) 0
      linarith) x
    have := le_max_left (v x - ε) 0
    linarith
  intro x
  have h1 := key w hw (fun y hy => hharm y (lt_of_lt_of_le hy (le_abs_self _))) x
  have h2 := key (fun y => -w y) (by simpa [VanishesAtInfinity] using hw.neg)
    (fun y hy => by
      rw [componentLaplacian_neg, hharm y (lt_of_lt_of_le hy (neg_le_abs _)), neg_zero]) x
  rw [abs_le]
  exact ⟨by linarith, h1⟩

lemma vanishes_of_finite_support {ω : Configuration d} (C : OpenComponent ω) (S : Finset (Vertex d))
    (w : C → ℝ) (hw : ∀ x : C, x.val ∉ S → w x = 0) : VanishesAtInfinity C w := by
  have hfin : {x : C | x.val ∈ S}.Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  refine tendsto_nhds_of_eventually_eq ?_
  rw [Filter.eventually_cofinite]
  exact hfin.subset fun x hx => by_contra fun h => hx (hw x h)

/-- The rows of the matrix at vertices of the cluster are minus the Laplacian. -/
lemma dirMatrix_mulVec_eq {ω : Configuration d} (C : OpenComponent ω) (S : Finset (Vertex d))
    (v : S → ℝ) (W : Vertex d → ℝ) (hW : ∀ y : S, W y.val = v y) (hW0 : ∀ y, y ∉ S → W y = 0)
    (x : C) (hx : x.val ∈ S) (hxI : ω ∈ infiniteComponentEvent x.val) :
    (dirMatrix ω S).mulVec v ⟨x.val, hx⟩ = -componentLaplacian C (fun z => W z.val) x := by
  have hnb : ∑ z ∈ (componentGraph C).neighborFinset x, (W z.val - W x.val)
      = ∑ y ∈ (latticeNbrs x.val).filter (fun y => (openGraph ω).Adj x.val y),
          (W y - W x.val) := by
    refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      have hadj : (openGraph ω).Adj x.val z.val := hz
      exact Finset.mem_filter.mpr ⟨mem_latticeNbrs_of_adj hadj, hadj⟩
    · intro a _ b _ hab
      exact Subtype.val_injective hab
    · intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y, C.mem_supp_of_adj_mem_supp x.property hadj⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hsum : ∑ y : S, (if (openGraph ω).Adj x.val y.val then (1 : ℝ) else 0) * v y
      = ∑ y ∈ latticeNbrs x.val, (if (openGraph ω).Adj x.val y then (1 : ℝ) else 0) * W y := by
    have h1 : ∑ y : S, (if (openGraph ω).Adj x.val y.val then (1 : ℝ) else 0) * v y
        = ∑ y ∈ S, (if (openGraph ω).Adj x.val y then (1 : ℝ) else 0) * W y := by
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun y _ => by rw [hW y]
    rw [h1, Finset.sum_subset (Finset.subset_union_left (s₂ := latticeNbrs x.val))
        (fun y _ hy => by rw [hW0 y hy, mul_zero]),
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := S))
        (fun y _ hy => by
          rw [if_neg (fun h => hy (mem_latticeNbrs_of_adj h)), zero_mul])]
  have hrow : (dirMatrix ω S).mulVec v ⟨x.val, hx⟩
      = (∑ z ∈ latticeNbrs x.val, (if (openGraph ω).Adj x.val z then (1 : ℝ) else 0)) * W x.val
        - ∑ y : S, (if (openGraph ω).Adj x.val y.val then (1 : ℝ) else 0) * v y := by
    simp only [Matrix.mulVec, dotProduct, dirMatrix, if_pos hxI, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hW ⟨x.val, hx⟩]
  rw [hrow, hsum, componentLaplacian, hnb, Finset.sum_filter, ← Finset.sum_neg_distrib,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

variable {ω : Configuration d}

lemma det_dirMatrix_ne_zero (h : HasUniqueInfiniteOpenComponent ω) (S : Finset (Vertex d)) :
    (dirMatrix ω S).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  set C := uniqueInfiniteComponent h
  set W : Vertex d → ℝ := fun y => if hy : y ∈ S then v ⟨y, hy⟩ else 0 with hWdef
  have hW : ∀ y : S, W y.val = v y := fun y => by simp [hWdef, y.property]
  have hW0 : ∀ y, y ∉ S → W y = 0 := fun y hy => by simp [hWdef, hy]
  have hzero := abs_le_of_harmonic_where_large C (uniqueInfiniteComponent_infinite h)
    (fun z => W z.val) (vanishes_of_finite_support C S _ fun x hx => hW0 _ hx) 0 le_rfl
    (fun x hx => by
      have hxS : x.val ∈ S := by
        by_contra hc
        rw [hW0 _ hc, abs_zero] at hx
        exact lt_irrefl _ hx
      have hxI := (mem_uniqueInfiniteComponent_iff h x.val).mp x.property
      have := dirMatrix_mulVec_eq C S v W hW hW0 x hxS hxI
      rw [hv] at this
      exact neg_eq_zero.mp this.symm)
  funext y
  show v y = 0
  by_cases hy : ω ∈ infiniteComponentEvent y.val
  · have := hzero ⟨y.val, (mem_uniqueInfiniteComponent_iff h y.val).mpr hy⟩
    rw [← hW y]
    exact abs_nonpos_iff.mp this
  · have hrow := congrFun hv y
    simpa only [Matrix.mulVec, dotProduct, dirMatrix, if_neg hy, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] using hrow

lemma dirSol_solves (h : HasUniqueInfiniteOpenComponent ω) (f : Vertex d → ℝ)
    (S : Finset (Vertex d)) (x : uniqueInfiniteComponent h) (hx : x.val ∈ S) :
    -componentLaplacian (uniqueInfiniteComponent h) (fun z => dirSol ω f S z.val) x = f x.val := by
  have hxI := (mem_uniqueInfiniteComponent_iff h x.val).mp x.property
  have hsys : (dirMatrix ω S).mulVec ((dirMatrix ω S)⁻¹.mulVec (dirSource ω f S))
      = dirSource ω f S := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_dirMatrix_ne_zero h S).isUnit,
      Matrix.one_mulVec]
  rw [← dirMatrix_mulVec_eq (uniqueInfiniteComponent h) S
    ((dirMatrix ω S)⁻¹.mulVec (dirSource ω f S)) (dirSol ω f S)
    (fun y => by simp [dirSol, y.property]) (fun y hy => by simp [dirSol, hy]) x hx hxI, hsys]
  exact if_pos hxI

/-- The solutions on finite sets converge to the potential. -/
lemma tendsto_dirSol (h : HasUniqueInfiniteOpenComponent ω) (f : Vertex d → ℝ)
    (u : uniqueInfiniteComponent h → ℝ)
    (hu : IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u)
    (x : uniqueInfiniteComponent h) :
    Tendsto (fun S : Finset (Vertex d) => dirSol ω f S x.val) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {y : uniqueInfiniteComponent h | ε / 2 ≤ |u y|}.Finite := by
    have h1 : ∀ᶠ y in cofinite, dist (u y) 0 < ε / 2 := Metric.tendsto_nhds.mp hu.2 _ (half_pos hε)
    rw [Filter.eventually_cofinite] at h1
    simpa only [Real.dist_eq, sub_zero, not_lt] using h1
  refine ⟨hfin.toFinset.image Subtype.val, fun S hS => ?_⟩
  have hv0 : ∀ y : uniqueInfiniteComponent h, y.val ∉ S → dirSol ω f S y.val = 0 :=
    fun y hy => by simp [dirSol, hy]
  have hb := abs_le_of_harmonic_where_large (uniqueInfiniteComponent h)
    (uniqueInfiniteComponent_infinite h) (fun z => dirSol ω f S z.val - u z)
    (by
      have := Filter.Tendsto.sub (vanishes_of_finite_support _ S _ hv0) hu.2
      simpa [VanishesAtInfinity] using this)
    (ε / 2) (half_pos hε).le (fun y hy => by
      have hyS : y.val ∈ S := by
        by_contra hc
        rw [hv0 y hc, zero_sub, abs_neg] at hy
        exact hc (hS (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hy.le)))
      have h1 := dirSol_solves h f S y hyS
      have h2 := hu.1 y
      rw [componentLaplacian_sub]
      linarith) x
  rw [Real.dist_eq]
  linarith

/-! ### The event -/

/-- The event that the limit of the solutions on finite sets is not zero at infinitely many
vertices of the cluster. -/
def infiniteSupportEvent (f : Vertex d → ℝ) : Set (Configuration d) :=
  ⋂ F : Finset (Vertex d), ⋃ x : Vertex d, ⋃ _ : x ∉ F, infiniteComponentEvent x ∩
    ⋃ k : ℕ, ⋂ S₀ : Finset (Vertex d), ⋃ S : Finset (Vertex d), ⋃ _ : S₀ ≤ S,
      {ω | 1 / ((k : ℝ) + 1) ≤ |dirSol ω f S x|}

lemma measurableSet_infiniteSupportEvent (f : Vertex d → ℝ) :
    MeasurableSet (infiniteSupportEvent f) := by
  refine MeasurableSet.iInter fun F => MeasurableSet.iUnion fun x =>
    MeasurableSet.iUnion fun _ => (measurableSet_infiniteComponentEvent x).inter
      (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun S₀ =>
        MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => ?_)
  exact measurableSet_le measurable_const (measurable_dirSol f S x).norm

lemma mem_infiniteSupportEvent_iff (h : HasUniqueInfiniteOpenComponent ω) (f : Vertex d → ℝ)
    (u : uniqueInfiniteComponent h → ℝ)
    (hu : IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u) :
    ω ∈ infiniteSupportEvent f ↔ ¬ (Function.support u).Finite := by
  simp only [infiniteSupportEvent, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_setOf_eq, exists_prop]
  constructor
  · intro hI hfin
    obtain ⟨x, hxF, hxI, k, hk⟩ := hI (hfin.toFinset.image Subtype.val)
    set y : uniqueInfiniteComponent h := ⟨x, (mem_uniqueInfiniteComponent_iff h x).mpr hxI⟩
    have hy : u y = 0 := by
      by_contra hc
      exact hxF (Finset.mem_image.mpr ⟨y, hfin.mem_toFinset.mpr hc, rfl⟩)
    have ht := tendsto_dirSol h f u hu y
    rw [hy] at ht
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp ht (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨S, hS, hle⟩ := hk S₀
    have := hS₀ S hS
    rw [Real.dist_eq, sub_zero] at this
    exact absurd hle (not_le.mpr this)
  · intro hinf F
    have hF : {y : uniqueInfiniteComponent h | y.val ∈ F}.Finite :=
      F.finite_toSet.preimage Subtype.val_injective.injOn
    have : ¬ Function.support u ⊆ {y : uniqueInfiniteComponent h | y.val ∈ F} :=
      fun hs => hinf (hF.subset hs)
    obtain ⟨y, hy, hyF⟩ := Set.not_subset.mp this
    have hpos : 0 < |u y| := abs_pos.mpr hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
    refine ⟨y.val, hyF, (mem_uniqueInfiniteComponent_iff h y.val).mp y.property, k, fun S₀ => ?_⟩
    obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp (tendsto_dirSol h f u hu y) (|u y| / 2)
      (half_pos hpos)
    refine ⟨S₀ ⊔ S₁, le_sup_left, ?_⟩
    have h1 := hS₁ (S₀ ⊔ S₁) le_sup_right
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (u y) (dirSol ω f (S₀ ⊔ S₁) y.val)
    linarith

lemma finsum_component_eq_sum (C : OpenComponent ω) (f g : Vertex d → ℝ) (T : Finset (Vertex d))
    (hT : ∀ x, x ∈ T ↔ f x ≠ 0) (hsupp : ∀ x, f x ≠ 0 → x ∈ C.supp) :
    (∑ᶠ x : C, f x.val * g x.val) = ∑ x ∈ T, f x * g x := by
  refine (finsum_set_coe_eq_finsum_mem (f := fun x => f x * g x) C.supp).trans ?_
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext x
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe]
  constructor
  · rintro ⟨_, hx⟩
    exact ⟨(hT x).mpr (left_ne_zero_of_mul hx), hx⟩
  · rintro ⟨hxT, hx⟩
    exact ⟨hsupp x ((hT x).mp hxT), hx⟩

/-- Orthogonality to the corrected planes of slope `q` is a measurable condition on a measurable
set of configurations on which the planes are unique. -/
lemma exists_measurableSet_orthogonal [NeZero d] (G : Set (Configuration d))
    (hG : MeasurableSet G) (hvalid : G ⊆ correctorValidEvent d) (f : Vertex d → ℝ)
    (T : Finset (Vertex d)) (hT : ∀ x, x ∈ T ↔ f x ≠ 0) (h0 : ∑ x ∈ T, f x = 0)
    (q : Fin d → ℝ) :
    ∃ J : Set (Configuration d), MeasurableSet J ∧ ∀ ω ∈ G,
      ∀ h : HasUniqueInfiniteOpenComponent ω,
        (∀ x, f x ≠ 0 → x ∈ (uniqueInfiniteComponent h).supp) →
          (ω ∈ J ↔ ∀ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l →
            (∑ᶠ x : uniqueInfiniteComponent h, f x.val * l x) = 0) := by
  choose F hF hgraph using fun o : Vertex d =>
    exists_measurable_rooted_plane_on_valid_set G hG hvalid o
  let B : Vertex d → Set (Configuration d) := fun o => G ∩ infiniteComponentEvent o
  let Z : ∀ o, Set ↥(B o) := fun o => {w | ∑ x ∈ T, f x * F o (w, q) x = 0}
  have hZ : ∀ o, MeasurableSet (Z o) := fun o => by
    refine measurableSet_eq_fun (Finset.measurable_sum _ fun x _ => ?_) measurable_const
    exact measurable_const.mul
      ((measurable_pi_apply x).comp ((hF o).comp (measurable_id.prodMk measurable_const)))
  refine ⟨⋃ o, Subtype.val '' Z o, MeasurableSet.iUnion fun o =>
    (hG.inter (measurableSet_infiniteComponentEvent o)).subtype_image (hZ o), ?_⟩
  intro ω hωG h hsupp
  -- the rooted plane at a vertex of the cluster
  have hroot : ∀ (o : Vertex d) (ho : ω ∈ infiniteComponentEvent o),
      ∃ U : Vertex d → ℝ, F o (⟨ω, hωG, ho⟩, q) = U ∧
        ∀ (ho' : o ∈ (uniqueInfiniteComponent h).supp),
          U o = 0 ∧ IsCorrectedPlane (uniqueInfiniteComponent h) q (fun x => U x.val) := by
    intro o ho
    refine ⟨_, rfl, fun _ => ?_⟩
    have hC := (eq_uniqueInfiniteComponent_iff h ((openGraph ω).connectedComponentMk o)).mpr ho
    have hs := (hgraph o (⟨ω, hωG, ho⟩, q) _).mpr rfl
    rw [← hC]
    exact ⟨hs.1, hs.2.1⟩
  have hfs : ∀ U : Vertex d → ℝ,
      (∑ᶠ x : uniqueInfiniteComponent h, f x.val * U x.val) = ∑ x ∈ T, f x * U x :=
    fun U => finsum_component_eq_sum _ f U T hT hsupp
  constructor
  · intro hJ l hl
    obtain ⟨o, w, hw, hwω⟩ := Set.mem_iUnion.mp hJ
    have ho : ω ∈ infiniteComponentEvent o := hwω ▸ w.property.2
    have hwe : w = ⟨ω, hωG, ho⟩ := Subtype.ext hwω
    have ho' := (mem_uniqueInfiniteComponent_iff h o).mpr ho
    obtain ⟨U, hU, hUp⟩ := hroot o ho
    obtain ⟨hU0, hUl⟩ := hUp ho'
    have hsum : ∑ x ∈ T, f x * U x = 0 := by
      rw [← hU, ← hwe]
      exact hw
    set o' : uniqueInfiniteComponent h := ⟨o, ho'⟩
    have hsub : IsCorrectedPlane (uniqueInfiniteComponent h) q (fun x => l x - l o') := by
      have := isCorrectedPlane_sub _ hl (isCorrectedPlane_const (uniqueInfiniteComponent h) (l o'))
      rw [sub_zero] at this
      exact this
    have huniq := ((hvalid hωG).2 h).1 q o'
    have heq : (fun x => l x - l o') = fun x => U x.val :=
      huniq.unique ⟨hsub, sub_self _⟩ ⟨hUl, hU0⟩
    set L : Vertex d → ℝ := fun x => U x + l o' with hL
    have hlL : ∀ x, l x = L x.val := fun x => by
      have := congrFun heq x
      simp only [hL]
      linarith
    simp only [hlL]
    rw [hfs L]
    simp only [hL, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, h0, zero_mul,
      add_zero]
  · intro hall
    obtain ⟨o, ho'⟩ := (uniqueInfiniteComponent h).nonempty_supp
    have ho := (mem_uniqueInfiniteComponent_iff h o).mp ho'
    obtain ⟨U, hU, hUp⟩ := hroot o ho
    have hsum := hall _ (hUp ho').2
    rw [hfs U] at hsum
    refine Set.mem_iUnion.mpr ⟨o, ⟨ω, hωG, ho⟩, ?_, rfl⟩
    show ∑ x ∈ T, f x * F o (⟨ω, hωG, ho⟩, q) x = 0
    rw [hU]
    exact hsum

/-- S13 for Theorem 1.1, from the unique cluster, the corrected planes and the existence of
potentials. -/
theorem badEventMeasurable_of [NeZero d] (p : unitInterval) (hU : UniqueCluster d p)
    (hP : PlaneInput d p) (hE : PotentialExists d p) : BadEventMeasurable d p := by
  intro f hf
  set g : Vertex d → ℝ := fun x => (f x : ℝ) with hg
  have hg0 : ∀ x, g x ≠ 0 ↔ f x ≠ 0 := fun x => by simp [hg]
  set T := hf.toFinset with hTdef
  have hT : ∀ x, x ∈ T ↔ g x ≠ 0 := fun x => by
    rw [hTdef, Set.Finite.mem_toFinset, Function.mem_support, hg0]
  by_cases h0 : ∑ x ∈ T, g x = 0
  swap
  · have : badEvent f = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => h0 ?_
      obtain ⟨h, hsupp, hsum, -⟩ := hω
      have := finsum_component_eq_sum (uniqueInfiniteComponent h) g (fun _ => 1) T hT
        (fun x hx => hsupp x ((hg0 x).mp hx))
      simp only [mul_one] at this
      rw [← this]
      exact hsum
    rw [this]
    exact MeasurableSet.empty.nullMeasurableSet
  have hae : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ correctorValidEvent d := by
    filter_upwards [hU, hP] with ω h1 h2
    exact ⟨h1, h2⟩
  set G : Set (Configuration d) :=
    (toMeasurable (latticeBondLaw d p) (correctorValidEvent d)ᶜ)ᶜ with hGdef
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hvalid : G ⊆ correctorValidEvent d := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have hGae : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ G := by
    rw [ae_iff] at hae ⊢
    have : {ω | ω ∉ G} = toMeasurable (latticeBondLaw d p) (correctorValidEvent d)ᶜ := by
      ext ω
      simp [hGdef]
    rw [this, measure_toMeasurable]
    exact hae
  obtain ⟨J, hJ, hJiff⟩ := exists_measurableSet_orthogonal G hG hvalid g T hT h0
    (Pi.single 0 1)
  set E : Set (Configuration d) :=
    (⋂ x : Vertex d, ⋂ _ : f x ≠ 0, infiniteComponentEvent x) ∩ J ∩ infiniteSupportEvent g
  have hEm : MeasurableSet E :=
    ((MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_infiniteComponentEvent x).inter hJ).inter
        (measurableSet_infiniteSupportEvent g)
  refine hEm.nullMeasurableSet.congr ?_
  filter_upwards [hGae, hE] with ω hωG hωE
  refine propext ?_
  show ω ∈ E ↔ ω ∈ badEvent f
  have h : HasUniqueInfiniteOpenComponent ω := (hvalid hωG).1
  have hsuppiff : (∀ x, f x ≠ 0 → x ∈ (uniqueInfiniteComponent h).supp) ↔
      ω ∈ ⋂ x : Vertex d, ⋂ _ : f x ≠ 0, infiniteComponentEvent x := by
    simp only [Set.mem_iInter, mem_uniqueInfiniteComponent_iff h]
  have hgfin : (Function.support fun x : uniqueInfiniteComponent h => g x.val).Finite := by
    refine (T.finite_toSet.preimage Subtype.val_injective.injOn).subset fun x hx => ?_
    exact (hT x.val).mpr hx
  obtain ⟨u, hu⟩ := hωE h _ hgfin
  have hzero : (∀ x, f x ≠ 0 → x ∈ (uniqueInfiniteComponent h).supp) →
      (∑ᶠ x : uniqueInfiniteComponent h, g x.val) = 0 := by
    intro hsupp
    have := finsum_component_eq_sum (uniqueInfiniteComponent h) g (fun _ => 1) T hT
      (fun x hx => hsupp x ((hg0 x).mp hx))
    simp only [mul_one] at this
    rw [this]
    exact h0
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hsupp := hsuppiff.mpr h1
    exact ⟨h, hsupp, hzero hsupp,
      (hJiff ω hωG h (fun x hx => hsupp x ((hg0 x).mp hx))).mp h2,
      u, hu, (mem_infiniteSupportEvent_iff h g u hu).mp h3⟩
  · rintro ⟨_, hsupp, -, horth, v, hv, hinf⟩
    exact ⟨⟨hsuppiff.mp hsupp,
      (hJiff ω hωG h (fun x hx => hsupp x ((hg0 x).mp hx))).mpr horth⟩,
      (mem_infiniteSupportEvent_iff h g v hv).mpr hinf⟩

/-- Piece B for `d ≥ 3` in the supercritical phase. -/
theorem BadEventMeasurable_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : BadEventMeasurable d p :=
  badEventMeasurable_of p (uniqueCluster_holds d p hpc) (planeInput_holds d hd p hpc hp1)
    (potentialExists_holds d hd p hpc hp1)

end RigidityDecay

#print axioms RigidityDecay.badEventMeasurable_of
#print axioms RigidityDecay.BadEventMeasurable_holds
