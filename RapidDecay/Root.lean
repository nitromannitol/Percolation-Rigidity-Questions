/-
The four theorems and the three examples of Statements.lean follow from the pieces of Pieces.lean.
Nothing is assumed here except the pieces, which appear as hypotheses.
-/
import RapidDecay.Pieces
import LatticeProb.Prob.Percolation.CorrectedPlaneAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### Balls and counts -/

theorem embedding_zero : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
  ext i; simp [latticeEuclideanEmbedding]

theorem finite_enorm_lt (C : OpenComponent ω) (r : ℝ) : {x : C | enorm' x < r}.Finite := by
  refine (finite_componentEuclideanBall C 0 r).subset ?_
  intro x hx
  have h : enorm' x < r := hx
  simpa [enorm', embedding_zero] using h

theorem finite_edges_ball (C : OpenComponent ω) (R : ℝ) :
    {e : C × C | e ∈ orientedEdges C ∧ e.1 ∈ componentEuclideanBall C 0 R}.Finite := by
  have hinj : Function.Injective (fun e : C × C => (e.1.val, e.2.val)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  refine Set.Finite.of_finite_image (f := fun e : C × C => (e.1.val, e.2.val)) ?_ hinj.injOn
  refine (((componentEuclideanBall C 0 R).finite_toSet.prod
    (Set.finite_univ (α := Fin d))).image
    (fun a => (a.1.val, a.1.val + Pi.single a.2 1))).subset ?_
  rintro _ ⟨e, ⟨⟨_, i, hi⟩, hb⟩, rfl⟩
  exact ⟨(e.1, i), ⟨hb, trivial⟩, by simp [hi]⟩

theorem edgeCount_le_add (C : OpenComponent ω) {A B S : Set (C × C)}
    (hB : B ⊆ orientedEdges C) (hS : S ⊆ orientedEdges C) (h : A ⊆ S ∪ B) (R : ℝ) :
    edgeCount C A R ≤ edgeCount C S R + edgeCount C B R := by
  unfold edgeCount
  have fS : {e | e ∈ S ∧ e.1 ∈ componentEuclideanBall C 0 R}.Finite :=
    (finite_edges_ball C R).subset fun e he => ⟨hS he.1, he.2⟩
  have fB : {e | e ∈ B ∧ e.1 ∈ componentEuclideanBall C 0 R}.Finite :=
    (finite_edges_ball C R).subset fun e he => ⟨hB he.1, he.2⟩
  refine (Set.ncard_le_ncard ?_ (fS.union fB)).trans (Set.ncard_union_le _ _)
  rintro e ⟨he, hb⟩
  rcases h he with h1 | h1
  exacts [Or.inl ⟨h1, hb⟩, Or.inr ⟨h1, hb⟩]

theorem lowerDensity_of_subset_union (C : OpenComponent ω) {A B S : Set (C × C)}
    (hA : PositiveLowerDensity C A) (hB : ¬ PositiveUpperDensity C B)
    (hBo : B ⊆ orientedEdges C) (hSo : S ⊆ orientedEdges C) (h : A ⊆ S ∪ B) :
    PositiveLowerDensity C S := by
  obtain ⟨c, hc, R₀, hR⟩ := hA
  have h1 : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → (edgeCount C B R : ℝ) < c / 2 * R ^ d := by
    by_contra hcon
    push Not at hcon
    exact hB ⟨c / 2, by positivity, hcon⟩
  obtain ⟨R₁, h1⟩ := h1
  refine ⟨c / 2, by positivity, max R₀ R₁, fun R hRR => ?_⟩
  have h2 := hR R (le_trans (le_max_left _ _) hRR)
  have h3 := h1 R (le_trans (le_max_right _ _) hRR)
  have h4 : (edgeCount C A R : ℝ) ≤ edgeCount C S R + edgeCount C B R := by
    exact_mod_cast edgeCount_le_add C hBo hSo h R
  linarith

theorem not_upperDensity_of_finite [NeZero d] (C : OpenComponent ω) {B : Set (C × C)}
    (hB : B.Finite) : ¬ PositiveUpperDensity C B := by
  rintro ⟨c, hc, h⟩
  obtain ⟨R, hR, hcount⟩ := h (max 1 ((B.ncard + 1) / c))
  have h1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
  have h2 : ((B.ncard : ℝ) + 1) / c ≤ R := (le_max_right _ _).trans hR
  have h3 : R ≤ R ^ d := le_self_pow₀ h1 (NeZero.ne d)
  have h4 : (edgeCount C B R : ℝ) ≤ B.ncard := by
    have h6 : edgeCount C B R ≤ B.ncard :=
      Set.ncard_le_ncard (fun e (he : e ∈ B ∧ e.1 ∈ componentEuclideanBall C 0 R) => he.1) hB
    exact_mod_cast h6
  have h5 : (B.ncard : ℝ) + 1 ≤ c * R := by rwa [div_le_iff₀' hc] at h2
  nlinarith

theorem nonempty_of_lowerDensity (C : OpenComponent ω) {S : Set (C × C)}
    (hS : PositiveLowerDensity C S) : S.Nonempty := by
  obtain ⟨c, hc, R₀, h⟩ := hS
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 := h (max 1 R₀) (le_max_right _ _)
  have h2 : (0 : ℝ) < c * (max 1 R₀) ^ d := by positivity
  simp [edgeCount, hne] at h1
  linarith

/-! ### Decay -/

theorem vanishes_of_decaysFast (C : OpenComponent ω) {u : C → ℝ} (h : DecaysFast C u) :
    VanishesAtInfinity C u := by
  unfold VanishesAtInfinity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, hR⟩ := h (ε / 2) (by positivity)
  rw [Filter.eventually_cofinite]
  refine (finite_enorm_lt C (max R₀ 1)).subset ?_
  intro x hx
  by_contra hlt
  have h1 : max R₀ 1 ≤ enorm' x := not_lt.mp hlt
  have h2 : (1 : ℝ) ≤ enorm' x := (le_max_right _ _).trans h1
  have h3 : R₀ ≤ enorm' x := (le_max_left _ _).trans h1
  have h4 := hR (2 * enorm' x) (by linarith) x (by linarith) (by linarith)
  have h5 : (1 : ℝ) ≤ (2 * enorm' x) ^ (d - 1) := one_le_pow₀ (by linarith)
  have h6 : |u x| ≤ (2 * enorm' x) ^ (d - 1) * |u x| := le_mul_of_one_le_left (abs_nonneg _) h5
  apply hx
  rw [Real.dist_eq, sub_zero]
  linarith

theorem small_of_bound (C : OpenComponent ω) {u : C → ℝ} (n : ℕ) {M : ℝ}
    (hM : ∀ x, (1 + enorm' x) ^ (n + 1) * |u x| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ x : C,
      R / 2 ≤ enorm' x → enorm' x < R → R ^ n * |u x| ≤ ε := by
  intro ε hε
  refine ⟨max 1 (2 ^ (n + 1) * |M| / ε), fun R hR x h1 _ => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
  have hR2 : 2 ^ (n + 1) * |M| / ε ≤ R := (le_max_right _ _).trans hR
  have h2 : R ^ (n + 1) ≤ (2 * (1 + enorm' x)) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : R ^ (n + 1) * |u x| ≤ 2 ^ (n + 1) * |M| := by
    calc R ^ (n + 1) * |u x| ≤ (2 * (1 + enorm' x)) ^ (n + 1) * |u x| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = 2 ^ (n + 1) * ((1 + enorm' x) ^ (n + 1) * |u x|) := by rw [mul_pow]; ring
      _ ≤ 2 ^ (n + 1) * |M| :=
          mul_le_mul_of_nonneg_left ((hM x).trans (le_abs_self M)) (by positivity)
  have h4 : 2 ^ (n + 1) * |M| ≤ ε * R := by rwa [div_le_iff₀' hε] at hR2
  have h5 : R * (R ^ n * |u x|) ≤ R * ε := by
    calc R * (R ^ n * |u x|) = R ^ (n + 1) * |u x| := by ring
      _ ≤ ε * R := h3.trans h4
      _ = R * ε := by ring
  exact le_of_mul_le_mul_left h5 (by linarith)

/-! ### Dipoles -/

theorem finite_support_ite (C : OpenComponent ω) (a : C) (g : C → ℝ) :
    (Function.support fun x => (if x = a then (1 : ℝ) else 0) * g x).Finite := by
  refine (Set.finite_singleton a).subset ?_
  intro x hx
  by_contra hne
  exact hx (by simp [show x ≠ a from hne])

theorem finsum_ite (C : OpenComponent ω) (a : C) (g : C → ℝ) :
    (∑ᶠ x, (if x = a then (1 : ℝ) else 0) * g x) = g a := by
  rw [finsum_eq_single _ a (by intro x hx; simp [hx])]
  simp

theorem finsum_dipole (C : OpenComponent ω) (e : C × C) (g : C → ℝ) :
    (∑ᶠ x, dipole C e x * g x) = g e.1 - g e.2 := by
  simp only [dipole, sub_mul]
  rw [finsum_sub_distrib (finite_support_ite C _ g) (finite_support_ite C _ g), finsum_ite,
    finsum_ite]

/-- The dipole as an integer function on all of `ℤ^d`. -/
noncomputable def intDipole (a b : Vertex d) (x : Vertex d) : ℤ :=
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

theorem intDipole_eq (C : OpenComponent ω) (e : C × C) :
    (fun x : C => (intDipole e.1.val e.2.val x.val : ℝ)) = dipole C e := by
  funext x
  have h : ∀ a : C, (x.val = a.val) ↔ (x = a) := fun a => Subtype.ext_iff.symm
  simp only [intDipole, dipole, h]
  push_cast
  rfl

theorem finite_intDipole (a b : Vertex d) : (Function.support (intDipole a b)).Finite := by
  refine ((Set.finite_singleton a).union (Set.finite_singleton b)).subset ?_
  intro x hx
  by_contra hne
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hne
  exact hx (by simp [intDipole, hne.1, hne.2])

theorem finite_dipole (C : OpenComponent ω) (e : C × C) :
    (Function.support (dipole C e)).Finite := by
  refine ((Set.finite_singleton e.1).union (Set.finite_singleton e.2)).subset ?_
  intro x hx
  by_contra hne
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hne
  exact hx (by simp [dipole, hne.1, hne.2])

/-! ### Corrected planes -/

theorem harmonic_of_plane (C : OpenComponent ω) {q : Fin d → ℝ} {l : C → ℝ}
    (hl : IsCorrectedPlane C q l) (x : C) : componentLaplacian C l x = 0 :=
  ((mem_harmonicGrowthSpace_iff C 1 l).mp hl.1).1 x

theorem plane_unique (C : OpenComponent ω) (hP : PlanesAt C) {q : Fin d → ℝ} {l₁ l₂ : C → ℝ}
    (h₁ : IsCorrectedPlane C q l₁) (h₂ : IsCorrectedPlane C q l₂) (o : C) :
    ∀ x, l₁ x = l₂ x + (l₁ o - l₂ o) := by
  have key : ∀ l : C → ℝ, IsCorrectedPlane C q l → IsCorrectedPlane C q (l - fun _ => l o) := by
    intro l hl
    simpa using isCorrectedPlane_sub C hl (isCorrectedPlane_const C (l o))
  obtain ⟨u, _, hu⟩ := hP.1 q o
  have e1 := hu _ ⟨key l₁ h₁, by simp⟩
  have e2 := hu _ ⟨key l₂ h₂, by simp⟩
  intro x
  have e3 := congrFun (e1.trans e2.symm) x
  simp only [Pi.sub_apply] at e3
  linarith

theorem plane_combination (C : OpenComponent ω) {Φ : Fin d → C → ℝ}
    (hΦ : IsHarmonicCoordinates C Φ) (q : Fin d → ℝ) :
    IsCorrectedPlane C q (∑ i, q i • Φ i) := by
  have h : ∀ s : Finset (Fin d),
      IsCorrectedPlane C (∑ i ∈ s, q i • (Pi.single i 1 : Fin d → ℝ)) (∑ i ∈ s, q i • Φ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact isCorrectedPlane_const C 0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact isCorrectedPlane_add C (isCorrectedPlane_smul C (hΦ a) (q a)) ih
  have hq : (∑ i, q i • (Pi.single i 1 : Fin d → ℝ)) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 := h Finset.univ
  rwa [hq] at h1

theorem plane_eq_of_coordinates (C : OpenComponent ω) (hP : PlanesAt C) {Φ : Fin d → C → ℝ}
    (hΦ : IsHarmonicCoordinates C Φ) {q : Fin d → ℝ} {l : C → ℝ} (hl : IsCorrectedPlane C q l)
    {a b : C} (hab : ∀ i, Φ i a = Φ i b) : l a = l b := by
  have h1 := plane_unique C hP hl (plane_combination C hΦ q) a
  have h2 : (∑ i, q i • Φ i) a = (∑ i, q i • Φ i) b := by
    simp only [Finset.sum_apply, Pi.smul_apply, hab]
  have h3 := h1 b
  rw [h3, ← h2]
  ring

theorem exists_vertex (h : HasUniqueInfiniteOpenComponent ω) :
    Nonempty (uniqueInfiniteComponent h) := by
  obtain ⟨x, hx⟩ := (uniqueInfiniteComponent_infinite h).nonempty
  exact ⟨⟨x, hx⟩⟩

theorem exists_plane (C : OpenComponent ω) (hP : PlanesAt C) (o : C) (q : Fin d → ℝ) :
    ∃ l, IsCorrectedPlane C q l := by
  obtain ⟨l, hl, _⟩ := hP.1 q o
  exact ⟨l, hl.1⟩

/-! ### Theorem 1.3 -/

variable [NeZero d] {p : unitInterval}

theorem sensitivity_of (hU : UniqueCluster d p) (hE : PotentialExists d p) (hP : PlaneInput d p)
    (hR : ZeroGradientRare d p) (hD : PlaneEdgesDense d p) : Sensitivity d p := by
  filter_upwards [hU, hE, hP, hR, hD] with ω h hE hP hR hD
  obtain ⟨o⟩ := exists_vertex h
  refine ⟨h, fun f hf _ => ⟨hE h f hf, fun u hu hinf q hq =>
    ⟨exists_plane _ (hP h) o q, fun l hl => ?_⟩⟩⟩
  choose Φ hΦ using fun i : Fin d => exists_plane _ (hP h) o (Pi.single i 1)
  refine lowerDensity_of_subset_union _ (hD h q hq l hl) (hR h Φ hΦ f u hf hu hinf)
    (fun e he => he.1) (fun e he => he.1) ?_
  rintro e ⟨he, hne⟩
  by_cases hu0 : u e.1 = u e.2
  · refine Or.inr ⟨he, ?_, hu0⟩
    by_contra hcon
    push Not at hcon
    exact hne (plane_eq_of_coordinates _ (hP h) hΦ hl hcon)
  · exact Or.inl ⟨he, hu0, hne⟩

/-! ### Theorem 1.1 -/

theorem edgeCount_le_leaveCount (h : HasUniqueInfiniteOpenComponent ω)
    (H : Set (Configuration d))
    (S : Set (uniqueInfiniteComponent h × uniqueInfiniteComponent h))
    (hS : ∀ e ∈ S, ∀ i : Fin d, e.2.val = e.1.val + Pi.single i 1 →
      flipBond ω (dirBond e.1.val i) ∉ H)
    (hSo : S ⊆ orientedEdges (uniqueInfiniteComponent h)) (R : ℝ) :
    edgeCount (uniqueInfiniteComponent h) S R ≤ leaveCount H ω R := by
  have hdir : ∀ e : uniqueInfiniteComponent h × uniqueInfiniteComponent h, ∃ i : Fin d,
      e ∈ S → e.2.val = e.1.val + Pi.single i 1 := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨i, hi⟩ := (hSo he).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose dir hdir using hdir
  refine Set.ncard_le_ncard_of_injOn (fun e => (e.1.val, dir e)) ?_ ?_ ?_
  · rintro e ⟨he, hb⟩
    exact ⟨(mem_componentEuclideanBall _ _ _ _).mp hb, hS e he _ (hdir e he)⟩
  · rintro e ⟨he, _⟩ e' ⟨he', _⟩ hee
    simp only [Prod.mk.injEq] at hee
    refine Prod.ext (Subtype.ext hee.1) (Subtype.ext ?_)
    rw [hdir e he, hdir e' he', hee.1, hee.2]
  · refine ((finite_latticeEuclideanBall (0 : Vertex d) R).prod
      (Set.finite_univ (α := Fin d))).subset ?_
    rintro a ⟨ha, _⟩
    exact ⟨ha, trivial⟩

theorem badEvent_null (hU : UniqueCluster d p) (hE : PotentialExists d p) (hP : PlaneInput d p)
    (hF : FlipStable d p) (hSV : SameVertices d) (hPF : PlaneAfterFlip d) (hFL : FlipLemma d p)
    (hM : BadEventMeasurable d p) (hS : Sensitivity d p) (f : Vertex d → ℤ)
    (hf : (Function.support f).Finite) : ∀ᵐ ω ∂latticeBondLaw d p, ω ∉ badEvent f := by
  rw [← measure_eq_zero_iff_ae_notMem]
  refine hFL (badEvent f) (hM f hf) ?_
  have hflip := hF {ω | HasUniqueInfiniteOpenComponent ω ∧
    ∀ h : HasUniqueInfiniteOpenComponent ω,
      (∀ g : uniqueInfiniteComponent h → ℝ, (Function.support g).Finite →
        ∃ v, IsPotential (uniqueInfiniteComponent h) g v) ∧
      PlanesAt (uniqueInfiniteComponent h)} (by
    filter_upwards [hU, hE, hP] with ω h hE hP
    exact ⟨h, fun h => ⟨hE h, hP h⟩⟩)
  filter_upwards [hS, hP, hflip] with ω hsens hP hflip hbad
  obtain ⟨h, hsens⟩ := hsens
  obtain ⟨_, hsupp, hsum, horth, u, hu, hinf⟩ := hbad
  obtain ⟨o⟩ := exists_vertex h
  have hq : (Pi.single 0 1 : Fin d → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have hfin : (Function.support fun x : uniqueInfiniteComponent h => (f x.val : ℝ)).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (hf.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    intro h0
    exact hx (by simp [h0])
  have hfin' : (Function.support fun x : Vertex d => (f x : ℝ)).Finite := by
    refine hf.subset ?_
    intro x hx h0
    exact hx (by simp [h0])
  obtain ⟨⟨l, hl⟩, hl2⟩ := (hsens _ hfin hsum).2 u hu hinf (Pi.single 0 1) hq
  obtain ⟨c, hc, R₀, hR⟩ := hl2 l hl
  refine ⟨c, hc, R₀, fun R hRR => (hR R hRR).trans ?_⟩
  have hcount := edgeCount_le_leaveCount h (badEvent f)
    {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧ u e.1 ≠ u e.2 ∧ l e.1 ≠ l e.2} ?_
    (fun e he => he.1) R
  · exact_mod_cast hcount
  rintro e ⟨he, hue, hle⟩ i hi ⟨h', _, _, horth', _⟩
  obtain ⟨_, hgood⟩ := hflip (dirBond e.1.val i)
  obtain ⟨hpot', hP'⟩ := hgood h'
  obtain ⟨o'⟩ := exists_vertex h'
  obtain ⟨l', hl'⟩ := exists_plane _ hP' o' (Pi.single 0 1)
  have hsame := hSV ω h e i he.1 hi _ l hl hle h'
  obtain ⟨r, hr, hform⟩ := hPF ω h e i he.1 hi h' hsame hpot'
    (fun q l₁ l₂ h₁ h₂ => ⟨_, plane_unique _ (hP h) h₁ h₂ o⟩)
  have h0 := hform (fun x => (f x : ℝ)) hfin' (fun x hx => hsupp x (by
      intro h0; exact hx (by simp [h0]))) hsum _ l u l' hl hl' (horth l hl) hu
  rw [horth' l' hl'] at h0
  have h1 : (1 + r) * (u e.1 - u e.2) * (l e.1 - l e.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hue)) (sub_ne_zero.mpr hle)
  exact h1 h0.symm

theorem fastDecay_of (hU : UniqueCluster d p) (hOD : OrthogonalOfDecay d p)
    (hbad : ∀ f : Vertex d → ℤ, (Function.support f).Finite →
      ∀ᵐ ω ∂latticeBondLaw d p, ω ∉ badEvent f) : FastDecayFiniteSupport d p := by
  have hall : ∀ᵐ ω ∂latticeBondLaw d p, ∀ g : Vertex d →₀ ℤ, ω ∉ badEvent (g : Vertex d → ℤ) :=
    ae_all_iff.mpr fun g => hbad g g.hasFiniteSupport
  filter_upwards [hU, hOD, hall] with ω h hOD hall
  refine ⟨h, fun f hf u hsol hdec => ?_⟩
  by_contra hinf
  let f' : Vertex d → ℤ := fun x => if x ∈ (uniqueInfiniteComponent h).supp then f x else 0
  have hf' : (Function.support f').Finite := by
    refine hf.subset ?_
    intro x hx h0
    exact hx (by simp [f', h0])
  have hagree : ∀ x : uniqueInfiniteComponent h, f' x.val = f x.val := by
    intro x
    exact if_pos x.2
  have hu : IsPotential (uniqueInfiniteComponent h) (fun x => (f' x.val : ℝ)) u := by
    simp only [hagree]
    exact ⟨hsol, vanishes_of_decaysFast _ hdec⟩
  have hfin : (Function.support fun x : uniqueInfiniteComponent h => (f' x.val : ℝ)).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (hf'.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    intro h0
    exact hx (by simp [h0])
  have horth := hOD h _ u hfin hu hdec
  refine hall (Finsupp.ofSupportFinite f' hf') ⟨h, ?_, ?_, ?_, u, hu, hinf⟩
  · intro x hx
    by_contra hnot
    exact hx (if_neg hnot)
  · have h1 := horth _ (const_mem_harmonicGrowthSpace _ 1 1)
    simp only [mul_one] at h1
    exact h1
  · intro l hl
    exact horth l hl.1

/-! ### Theorem 1.2 -/

theorem orthogonal_of (hU : UniqueCluster d p) (hE : PotentialExists d p)
    (hPU : PotentialUnique d) (hN : OrthogonalNull d p) : OrthogonalFiniteSupport d p := by
  have hall : ∀ᵐ ω ∂latticeBondLaw d p, ∀ D : Finset (Vertex d), D.Nonempty →
      ω ∉ momentEvent D := by
    refine ae_all_iff.mpr fun D => ?_
    by_cases hD : D.Nonempty
    · filter_upwards [hN D hD] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hD
  filter_upwards [hU, hE, hall] with ω h hE hall
  refine ⟨h, fun D f hf0 horth => ?_⟩
  have hfin : (Function.support f).Finite := by
    refine D.finite_toSet.subset ?_
    intro x hx
    by_contra hnot
    exact hx (hf0 x hnot)
  refine ⟨hE h f hfin, fun u hu => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | hD
  · have h0 : IsPotential (uniqueInfiniteComponent h) f (fun _ => 0) := by
      refine ⟨fun x => ?_, tendsto_const_nhds⟩
      simp [componentLaplacian, hf0 x]
    rw [hPU ω h f u _ hu h0]
    simp
  · by_contra hinf
    let f' : Vertex d → ℝ := fun x =>
      if hx : x ∈ (uniqueInfiniteComponent h).supp then f ⟨x, hx⟩ else 0
    have hagree : ∀ x : uniqueInfiniteComponent h, f' x.val = f x := by
      intro x
      exact dif_pos x.2
    let D' : Finset (Vertex d) := D.map ⟨Subtype.val, Subtype.val_injective⟩
    have hmem : ∀ x : uniqueInfiniteComponent h, x.val ∈ D' ↔ x ∈ D := by
      intro x
      simp [D']
    refine hall D' (hD.map) ⟨h, ?_, f', ?_, ?_, u, ?_, hinf⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
      exact x.2
    · intro x hx
      by_cases hxC : x ∈ (uniqueInfiniteComponent h).supp
      · have h1 : (⟨x, hxC⟩ : uniqueInfiniteComponent h) ∉ D := fun h2 => hx ((hmem ⟨x, hxC⟩).mpr h2)
        exact (hagree ⟨x, hxC⟩).trans (hf0 _ h1)
      · exact dif_neg hxC
    · intro q hq
      rw [Finset.card_map] at hq
      simp only [hagree]
      rw [finsum_eq_sum_of_support_subset (s := D) _ ?_]
      · exact horth q hq
      · intro x hx
        by_contra hnot
        exact hx (by simp [hf0 x (fun h => hnot h)])
    · simp only [hagree]
      exact hu

/-! ### Theorem 1.4 -/

theorem levelSets_of (hU : UniqueCluster d p) (hE : PotentialExists d p) (hP : PlaneInput d p)
    (hFO : FiniteOrthogonal d) (hDec : DecayOfOrthogonal d p) (hR : ZeroGradientRare d p)
    (hfast : FastDecayFiniteSupport d p) : LevelSets d p := by
  filter_upwards [hU, hE, hP, hDec, hR, hfast] with ω h hE hP hDec hR hfast
  obtain ⟨_, hfast⟩ := hfast
  obtain ⟨o⟩ := exists_vertex h
  refine ⟨h, ?_, fun Φ hΦ => ⟨fun e he => ⟨fun hzero => ?_, ?_⟩, ?_⟩⟩
  · choose Φ hΦ using fun i : Fin d => exists_plane _ (hP h) o (Pi.single i 1)
    exact ⟨Φ, hΦ⟩
  · obtain ⟨u, hu⟩ := hE h _ (finite_dipole _ e)
    have horth : ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 1,
        (∑ᶠ x, dipole (uniqueInfiniteComponent h) e x * q x) = 0 := by
      intro q hq
      obtain ⟨s, hs, _⟩ := (hP h).2 q hq
      rw [finsum_dipole, plane_eq_of_coordinates _ (hP h) hΦ hs hzero, sub_self]
    obtain ⟨M, hM⟩ := hDec h 1 _ u (finite_dipole _ e) horth hu
    have hfin : (Function.support u).Finite := by
      refine hfast (intDipole e.1.val e.2.val) (finite_intDipole _ _) u ?_
        (small_of_bound _ (d - 1) hM)
      rw [intDipole_eq]
      exact hu.1
    refine ⟨hfin.toFinset ∪ {e.1, e.2}, by simp, by simp, fun g hg => ?_⟩
    have h1 := hFO ω _ _ u g hfin hu.1 (fun x hx => hg x (by simp [hx]))
    rw [finsum_dipole] at h1
    linarith
  · rintro ⟨K, _, _, hK⟩ i
    exact hK (Φ i) fun x _ => harmonic_of_plane _ (hΦ i) x
  · intro u hu hvan hdens
    by_contra hinf
    refine hR h Φ hΦ (fun x => -componentLaplacian (uniqueInfiniteComponent h) u x) u ?_
      ⟨fun x => rfl, hvan⟩ hinf hdens
    refine hu.subset ?_
    intro x hx h0
    exact hx (by simp [h0])

/-! ### The three examples -/

/-- The potential of a dipole on an edge where some coordinate is not constant. -/
theorem dipole_example (hU : UniqueCluster d p) (hE : PotentialExists d p) (hP : PlaneInput d p)
    (hZ : OrderZeroConst d p) (hFO : FiniteOrthogonal d) (hDec : DecayOfOrthogonal d p)
    (hD : PlaneEdgesDense d p) :
    ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
      ∃ f : Vertex d → ℤ, (Function.support f).Finite ∧
      ∃ u : uniqueInfiniteComponent h → ℝ,
        IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
        (∃ M : ℝ, ∀ x : uniqueInfiniteComponent h, (1 + enorm' x) ^ (d - 1) * |u x| ≤ M) ∧
        ¬ (Function.support u).Finite := by
  filter_upwards [hU, hE, hP, hZ, hDec, hD] with ω h hE hP hZ hDec hD
  obtain ⟨o⟩ := exists_vertex h
  have hq : (Pi.single 0 1 : Fin d → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  obtain ⟨l, hl⟩ := exists_plane _ (hP h) o (Pi.single 0 1)
  obtain ⟨e, he, hne⟩ := nonempty_of_lowerDensity _ (hD h _ hq l hl)
  obtain ⟨u, hu⟩ := hE h _ (finite_dipole _ e)
  refine ⟨h, intDipole e.1.val e.2.val, finite_intDipole _ _, u, ?_, ?_, fun hfin => ?_⟩
  · rw [intDipole_eq]
    exact hu.1
  · refine hDec h 0 _ u (finite_dipole _ e) ?_ hu
    intro q hq
    obtain ⟨c, hc⟩ := hZ h q hq
    rw [finsum_dipole, hc, hc, sub_self]
  · have h1 := hFO ω _ _ u l hfin hu.1 (fun x _ => harmonic_of_plane _ hl x)
    rw [finsum_dipole] at h1
    exact hne (by linarith)

omit [NeZero d] in
theorem enorm'_nonneg {C : OpenComponent ω} (x : C) : 0 ≤ enorm' x := norm_nonneg _

theorem printedLevelSet_of (hU : UniqueCluster d p) (hE : PotentialExists d p)
    (hFO : FiniteOrthogonal d) (hD1 : DegreeOneDense d p) : PrintedLevelSetProblemFalse d p := by
  filter_upwards [hU, hE, hD1] with ω h hE hD1
  obtain ⟨y⟩ := exists_vertex h
  have hfin1 : (Function.support fun x : uniqueInfiniteComponent h =>
      if x = y then (1 : ℝ) else 0).Finite := by
    simpa using finite_support_ite (uniqueInfiniteComponent h) y (fun _ => 1)
  obtain ⟨u, hu⟩ := hE h _ hfin1
  have hharm : ∀ x, x ≠ y → componentLaplacian (uniqueInfiniteComponent h) u x = 0 := by
    intro x hx
    have h1 := hu.1 x
    simp only [if_neg hx] at h1
    linarith
  have hleaf : ∀ a b : uniqueInfiniteComponent h, a ≠ y →
      (componentGraph (uniqueInfiniteComponent h)).degree a = 1 →
      (componentGraph (uniqueInfiniteComponent h)).Adj a b → u a = u b := by
    intro a b ha hdeg hab
    have h1 := hharm a ha
    unfold componentLaplacian at h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
      ((SimpleGraph.card_neighborFinset_eq_degree _ a).trans hdeg)
    have hb : b ∈ (componentGraph (uniqueInfiniteComponent h)).neighborFinset a :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
    rw [hc] at h1 hb
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [Finset.sum_singleton] at h1
    linarith
  refine ⟨h, u, ?_, hu.2, ?_, fun hfin => ?_⟩
  · refine (Set.finite_singleton y).subset ?_
    intro x hx
    by_contra hne
    exact hx (hharm x hne)
  · refine lowerDensity_of_subset_union _ (hD1 h)
      (B := {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧ (e.1 = y ∨ e.2 = y)})
      (not_upperDensity_of_finite _ ?_) (fun e he => he.1) (fun e he => he.1) ?_
    · have hinj : Function.Injective
          (fun e : uniqueInfiniteComponent h × uniqueInfiniteComponent h =>
            (e.1.val, e.2.val)) := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      refine Set.Finite.of_finite_image ?_ hinj.injOn
      refine ((Set.finite_range fun i : Fin d => (y.val, y.val + Pi.single i 1)).union
        (Set.finite_range fun i : Fin d => (y.val - Pi.single i 1, y.val))).subset ?_
      rintro _ ⟨e, ⟨⟨_, i, hi⟩, hy⟩, rfl⟩
      rcases hy with hy | hy
      · refine Or.inl ⟨i, ?_⟩
        simp only [hi, hy]
      · refine Or.inr ⟨i, ?_⟩
        rw [hy] at hi
        simp only [hy, hi, add_sub_cancel_right]
    · rintro e ⟨he, hdeg⟩
      by_cases hy : e.1 = y ∨ e.2 = y
      · exact Or.inr ⟨he, hy⟩
      · push Not at hy
        refine Or.inl ⟨he, ?_⟩
        have hadj : (componentGraph (uniqueInfiniteComponent h)).Adj e.1 e.2 := he.1
        rcases hdeg with hdeg | hdeg
        · exact hleaf _ _ hy.1 hdeg hadj
        · exact (hleaf _ _ hy.2 hdeg hadj.symm).symm
  · have h1 := hFO ω _ _ u (fun _ => 1) hfin hu.1 (fun x _ => by simp [componentLaplacian])
    rw [finsum_ite] at h1
    exact one_ne_zero h1

/-! ### Everything together -/

theorem all_of (hd : 3 ≤ d) (H : AllPieces d p) :
    FastDecayFiniteSupport d p ∧ OrthogonalFiniteSupport d p ∧ Sensitivity d p ∧
      LevelSets d p ∧ RateIsSharp d p ∧ PrintedFastDecayProblemFalse d p ∧
      PrintedLevelSetProblemFalse d p := by
  have hS := sensitivity_of H.unique H.potential H.planes H.rare H.planeEdges
  have hbad := badEvent_null H.unique H.potential H.planes H.flip H.sameVertices H.planeAfterFlip
    H.flipLemma H.measurable hS
  have hfast := fastDecay_of H.unique H.orthogonal hbad
  have hdip := dipole_example H.unique H.potential H.planes H.zero H.finiteOrthogonal H.decay
    H.planeEdges
  refine ⟨hfast, orthogonal_of H.unique H.potential H.potentialUnique H.moments, hS,
    levelSets_of H.unique H.potential H.planes H.finiteOrthogonal H.decay H.rare hfast, ?_, ?_,
    printedLevelSet_of H.unique H.potential H.finiteOrthogonal H.degreeOne⟩
  · filter_upwards [hdip] with ω hω
    obtain ⟨h, f, hf, u, hu, ⟨M, hM⟩, hinf⟩ := hω
    refine ⟨h, f, hf, u, hu, ⟨M, fun x => le_trans ?_ (hM x)⟩, hinf⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (enorm'_nonneg x) (by linarith) _) (abs_nonneg _)
  · filter_upwards [hdip] with ω hω
    obtain ⟨h, f, hf, u, hu, ⟨M, hM⟩, hinf⟩ := hω
    refine ⟨h, f, hf, u, hu, ?_, hinf⟩
    have h1 : ∀ x : uniqueInfiniteComponent h, (1 + enorm' x) ^ (1 + 1) * |u x| ≤ M := by
      intro x
      refine le_trans ?_ (hM x)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [enorm'_nonneg x]) (by omega)) (abs_nonneg _)
    simpa using small_of_bound _ 1 h1

/-- The target of Statements.lean from the pieces. -/
theorem rapidDecayResult_of
    (H : ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → AllPieces d p) : RapidDecayResult :=
  fun d _ hd p hp hp1 => all_of hd (H d hd p hp hp1)

end RigidityDecay

#print axioms RigidityDecay.rapidDecayResult_of
