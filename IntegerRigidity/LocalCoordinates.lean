/-
Rb1: the local coordinates of a cube.  They solve a finite Dirichlet problem on the points of
the boundary cluster which lie inside the cube, so they exist and are unique, see only the bonds
of the cube, are measurable, and move with translations.
-/
import IntegerRigidity.LocalEvents

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation LatticeProb.Network Rigidity.External

variable {d : ℕ} {ω ω' : Configuration d} {y : Vertex d} {R : ℕ}

lemma rb_cube_finite (y : Vertex d) (R : ℕ) : (cube y R).Finite := by
  have h : cube y R ⊆ Set.pi Set.univ fun i => Set.Icc (y i - (R : ℤ)) (y i + R) := by
    intro x hx i _
    have := abs_le.mp (hx i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset h

lemma rb_inner_sub {x : Vertex d} (h : x ∈ innerCube y R) : x ∈ cube y R :=
  fun i => le_of_lt (h i)

lemma rb_nbr {x z : Vertex d} (h : (openGraph ω).Adj x z) (i : Fin d) : |z i - x i| ≤ 1 := by
  obtain ⟨h, -⟩ := h
  have h1 := lattice_adj_iff_l1Dist.mp h
  have h2 := Finset.single_le_sum (f := fun j => |x j - z j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  rw [abs_sub_comm]
  exact h2.trans_eq h1

/-- A neighbour of an inner point lies in the cube. -/
lemma rb_nbr_mem {x z : Vertex d} (h : (openGraph ω).Adj x z) (hx : x ∈ innerCube y R) :
    z ∈ cube y R := by
  intro i
  have h1 := rb_nbr h i
  have h2 : |x i - y i| < (R : ℤ) := hx i
  have h3 := abs_sub_le (z i) (x i) (y i)
  omega

lemma rb_adj_congr (hω : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω b = ω' b)
    {a c : Vertex d} (ha : a ∈ cube y R) (hc : c ∈ cube y R) (h : (openGraph ω).Adj a c) :
    (openGraph ω').Adj a c := by
  obtain ⟨h, ho⟩ := h
  refine ⟨h, ?_⟩
  rw [← hω (bondOfAdjacent h) fun v hv => ?_]
  · exact ho
  · rcases Sym2.mem_iff.mp (show v ∈ s(a, c) from hv) with rfl | rfl
    · exact ha
    · exact hc

lemma rb_bc_congr (hω : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω b = ω' b) :
    boundaryCluster ω y R = boundaryCluster ω' y R := by
  have hω' : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω' b = ω b := fun b hb => (hω b hb).symm
  have hIn : openIn ω (cube y R) = openIn ω' (cube y R) := by
    ext a c
    exact ⟨fun h => ⟨rb_adj_congr hω h.2.1 h.2.2 h.1, h.2⟩,
      fun h => ⟨rb_adj_congr hω' h.2.1 h.2.2 h.1, h.2⟩⟩
  ext x
  change (∃ z ∈ cube y R, z ∉ innerCube y R ∧
      ∃ w : (openGraph ω).Walk x z, ∀ v ∈ w.support, v ∈ cube y R) ↔
    (∃ z ∈ cube y R, z ∉ innerCube y R ∧
      ∃ w : (openGraph ω').Walk x z, ∀ v ∈ w.support, v ∈ cube y R)
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [l3_walk_iff (ω := ω), l3_walk_iff (ω := ω'), hIn]

lemma rb_coord_congr (hω : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω b = ω' b)
    (i : Fin d) (φ : Vertex d → ℝ) : IsLocalCoord ω y R i φ ↔ IsLocalCoord ω' y R i φ := by
  classical
  have hω' : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω' b = ω b := fun b hb => (hω b hb).symm
  have hlap : ∀ x ∈ innerCube y R, openLaplacian ω φ x = openLaplacian ω' φ x := by
    intro x hx
    unfold openLaplacian
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => rb_adj_congr hω (rb_inner_sub hx) (rb_nbr_mem h hx) h,
      fun h => rb_adj_congr hω' (rb_inner_sub hx) (rb_nbr_mem h hx) h⟩
  unfold IsLocalCoord
  rw [← rb_bc_congr hω]
  refine and_congr_left' (forall₂_congr fun x _ => imp_congr_right fun hi => ?_)
  rw [hlap x hi]

lemma rb_existsUnique (ω : Configuration d) (y : Vertex d) (R : ℕ) (i : Fin d) :
    ∃! φ, IsLocalCoord ω y R i φ := by
  classical
  have hfin : (boundaryCluster ω y R ∩ innerCube y R).Finite :=
    (rb_cube_finite y R).subset fun x hx => rb_inner_sub hx.2
  set g : Vertex d → ℝ := fun x =>
    if x ∈ boundaryCluster ω y R then (x i : ℝ) - (y i : ℝ) else 0 with hg
  have hacc : BoundaryAccessible (openGraph ω) hfin.toFinset := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨z, -, hzi, w, -⟩ := hv.1
    exact ⟨z, fun h => hzi (hfin.mem_toFinset.mp h).2, w.reachable⟩
  have hiff : ∀ φ, IsLocalCoord ω y R i φ ↔ SolvesDirichlet (openGraph ω)
      (unitCond (openGraph ω)) hfin.toFinset g φ := by
    intro φ
    unfold IsLocalCoord SolvesDirichlet
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · obtain ⟨hvB, hvi⟩ := hfin.mem_toFinset.mp hv
        rw [← openLaplacian_eq_netLaplacian]
        exact h1 v hvB hvi
      · by_cases hvB : v ∈ boundaryCluster ω y R
        · have hvi : v ∉ innerCube y R := fun h => hv (hfin.mem_toFinset.mpr ⟨hvB, h⟩)
          simp only [hg, if_pos hvB]
          exact h2 v hvB hvi
        · simp only [hg, if_neg hvB]
          exact h3 v hvB
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx hxi => ?_, fun x hx hxi => ?_, fun x hx => ?_⟩
      · rw [openLaplacian_eq_netLaplacian]
        exact h1 x (hfin.mem_toFinset.mpr ⟨hx, hxi⟩)
      · rw [h2 x fun h => hxi (hfin.mem_toFinset.mp h).2]
        simp only [hg, if_pos hx]
      · rw [h2 x fun h => hx (hfin.mem_toFinset.mp h).1]
        simp only [hg, if_neg hx]
  exact (existsUnique_congr hiff).mpr (existsUnique_dirichlet isCond_unitCond _ hacc g)

lemma rb_localGrad_eq {i : Fin d} {φ : Vertex d → ℝ} (hφ : IsLocalCoord ω y R i φ)
    (s t : Vertex d) : localGrad ω y R s t i = φ t - φ s := by
  have H : ∃ φ, IsLocalCoord ω y R i φ := ⟨φ, hφ⟩
  unfold localGrad
  rw [dif_pos H, (rb_existsUnique ω y R i).unique H.choose_spec hφ]

lemma rb_grad_congr (hω : ∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω b = ω' b)
    (s t : Vertex d) : localGrad ω y R s t = localGrad ω' y R s t := by
  funext i
  obtain ⟨φ, hφ, -⟩ := rb_existsUnique ω y R i
  rw [rb_localGrad_eq hφ, rb_localGrad_eq ((rb_coord_congr hω i φ).mp hφ)]

lemma rb_grad_measurable (y : Vertex d) (R : ℕ) (s t : Vertex d) (i : Fin d) :
    Measurable (fun ω : Configuration d => localGrad ω y R s t i) := by
  classical
  let S : Set (Bond d) := {b | ∀ v ∈ b.1, v ∈ cube y R}
  have hS : S.Finite := by
    have hQ := rb_cube_finite y R
    have h : S ⊆ Subtype.val ⁻¹' ((fun q : Vertex d × Vertex d => s(q.1, q.2)) ''
        (cube y R ×ˢ cube y R)) := by
      intro b hb
      obtain ⟨a, c, e, -⟩ := b.2
      exact ⟨(a, c), ⟨hb a (by rw [e]; exact Sym2.mem_mk_left _ _),
        hb c (by rw [e]; exact Sym2.mem_mk_right _ _)⟩, e.symm⟩
    exact (((hQ.prod hQ).image _).preimage Subtype.val_injective.injOn).subset h
  haveI : Finite S := hS.to_subtype
  let res : Configuration d → (S → Bool) := fun ω b => ω b.1
  let ext : (S → Bool) → Configuration d := fun τ b => if h : b ∈ S then τ ⟨b, h⟩ else false
  have e : (fun ω : Configuration d => localGrad ω y R s t i)
      = (fun τ => localGrad (ext τ) y R s t i) ∘ res := by
    funext ω
    refine congrFun (rb_grad_congr (fun b hb => ?_) s t) i
    have hb' : b ∈ S := hb
    simp only [ext, res, dif_pos hb']
  rw [e]
  exact (measurable_of_finite _).comp
    (measurable_pi_lambda _ fun b => measurable_pi_apply _)

lemma rb_grad_translation (z : Vertex d) (ω : Configuration d) (y : Vertex d) (R : ℕ)
    (s t : Vertex d) :
    localGrad (configurationTranslation z ω) y R s t
      = localGrad ω (y - z) R (s - z) (t - z) := by
  classical
  funext i
  have hadj : ∀ a c : Vertex d, (openGraph (configurationTranslation z ω)).Adj a c ↔
      (openGraph ω).Adj (a - z) (c - z) := by
    intro a c
    have h := openGraph_adj_translation_iff z ω (a - z) (c - z)
    rwa [sub_add_cancel, sub_add_cancel] at h
  have hbs : ∀ x, x ∈ boundaryCluster (configurationTranslation z ω) y R ↔
      x - z ∈ boundaryCluster ω (y - z) R := by
    intro x
    have h := l3_boundary_shift (-z) y x R ω
    rwa [neg_neg, neg_add_eq_sub, neg_add_eq_sub] at h
  have hin : ∀ x : Vertex d, x ∈ innerCube (y - z) R ↔ x + z ∈ innerCube y R := by
    intro x
    refine forall_congr' fun j => ?_
    rw [show x j - (y - z) j = (x + z) j - y j by simp only [Pi.add_apply, Pi.sub_apply]; ring]
  obtain ⟨φ, hφ, -⟩ := rb_existsUnique (configurationTranslation z ω) y R i
  have hlap : ∀ x, openLaplacian ω (fun v => φ (v + z)) x
      = openLaplacian (configurationTranslation z ω) φ (x + z) := by
    intro x
    unfold openLaplacian
    refine Finset.sum_bij' (fun w _ => w + z) (fun w _ => w - z) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rw [hadj, add_sub_cancel_right, add_sub_cancel_right]
      exact hw
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have h := (hadj _ _).mp hw
      rwa [add_sub_cancel_right] at h
    · intro w _
      exact add_sub_cancel_right _ _
    · intro w _
      exact sub_add_cancel _ _
    · intro w _
      rfl
  have hψ : IsLocalCoord ω (y - z) R i (fun v => φ (v + z)) := by
    have hback : ∀ x, x ∈ boundaryCluster ω (y - z) R →
        x + z ∈ boundaryCluster (configurationTranslation z ω) y R := by
      intro x hx
      rw [hbs, add_sub_cancel_right]
      exact hx
    refine ⟨fun x hx hxi => ?_, fun x hx hxi => ?_, fun x hx => ?_⟩
    · rw [hlap]
      exact hφ.1 (x + z) (hback x hx) ((hin x).mp hxi)
    · change φ (x + z) = _
      rw [hφ.2.1 (x + z) (hback x hx) fun h => hxi ((hin x).mpr h)]
      simp only [Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
    · refine hφ.2.2 (x + z) fun h => hx ?_
      have h' := (hbs _).mp h
      rwa [add_sub_cancel_right] at h'
  rw [rb_localGrad_eq hφ, rb_localGrad_eq hψ]
  simp only [sub_add_cancel]

theorem localCoordinates_holds : LocalCoordinates := by
  intro d _ y R
  exact ⟨fun ω i => rb_existsUnique ω y R i,
    fun ω ω' hω => ⟨rb_bc_congr hω, fun s _ t _ => rb_grad_congr hω s t⟩,
    fun s t i => rb_grad_measurable y R s t i,
    fun z ω s t => rb_grad_translation z ω y R s t⟩

end IntegerRigidity.CutR
