/-
D3: closing the bonds inside a cube changes the infinite cluster by a finite set only.  The new
cluster lies in the old one, and a vertex of the old cluster which is lost can still be joined
in the new configuration to a point of the cube, whose new component is then finite.
-/
import IntegerRigidity.CutD

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.CutD

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

lemma cc_adj_le (K : ℕ) : openGraph (outer K ω) ≤ openGraph ω := by
  rintro x y ⟨h, ho⟩
  refine ⟨h, ?_⟩
  unfold outer at ho
  split at ho
  · exact absurd ho Bool.false_ne_true
  · exact ho

/-- A bond which is lost has both ends in the cube. -/
lemma cc_lost_mem (K : ℕ) {x y : Vertex d} (h : (openGraph ω).Adj x y)
    (hn : ¬ (openGraph (outer K ω)).Adj x y) : x ∈ cube (0 : Vertex d) K := by
  obtain ⟨h, ho⟩ := h
  by_cases hb : IsInteriorBond K (bondOfAdjacent h)
  · obtain ⟨x', y', h', e, hx', hy', -⟩ := hb
    have e' : s(x, y) = s(x', y') := congrArg Subtype.val e
    rcases Sym2.eq_iff.mp e' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hx'
    · exact hy'
  · refine absurd ⟨h, ?_⟩ hn
    unfold outer
    rw [if_neg hb]
    exact ho

/-- A walk of the old configuration is a walk of the new one, or its start can be joined in the
new configuration to a point of the cube. -/
lemma cc_walk (K : ℕ) {v w : Vertex d} (p : (openGraph ω).Walk v w) :
    (openGraph (outer K ω)).Reachable v w ∨
      ∃ a ∈ cube (0 : Vertex d) K, (openGraph (outer K ω)).Reachable v a := by
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons v u w h p ih =>
    by_cases hvu : (openGraph (outer K ω)).Adj v u
    · rcases ih with h1 | ⟨a, ha, h1⟩
      · exact Or.inl (hvu.reachable.trans h1)
      · exact Or.inr ⟨a, ha, hvu.reachable.trans h1⟩
    · exact Or.inr ⟨v, cc_lost_mem K h hvu, SimpleGraph.Reachable.refl _⟩

lemma cc_cube_finite (K : ℕ) : (cube (0 : Vertex d) K).Finite := by
  have h : cube (0 : Vertex d) K
      = Set.pi Set.univ fun _ : Fin d => Set.Icc (-(K : ℤ)) K := by
    ext y
    simp [cube, abs_le, Pi.le_def, forall_and]
  rw [h]
  exact Set.Finite.pi fun _ => Set.finite_Icc _ _

theorem clusterCompare_holds : ClusterCompare := by
  intro d ω K h₀ h₁
  have hsub : (uniqueInfiniteComponent h₁).supp ⊆ (uniqueInfiniteComponent h₀).supp := by
    intro x hx
    rw [mem_uniqueInfiniteComponent_iff]
    change ((openGraph ω).connectedComponentMk x).supp.Infinite
    refine (uniqueInfiniteComponent_infinite h₁).mono fun y hy => ?_
    have hyx : (openGraph (outer K ω)).Reachable y x :=
      SimpleGraph.ConnectedComponent.exact (hy.trans hx.symm)
    exact SimpleGraph.ConnectedComponent.sound (hyx.mono (cc_adj_le K))
  refine ⟨hsub, ?_⟩
  let S : Vertex d → Set (Vertex d) := fun a =>
    {v | (openGraph (outer K ω)).Reachable v a ∧
      ((openGraph (outer K ω)).connectedComponentMk a).supp.Finite}
  have hS : ∀ a, (S a).Finite := by
    intro a
    by_cases hf : ((openGraph (outer K ω)).connectedComponentMk a).supp.Finite
    · exact hf.subset fun v hv => SimpleGraph.ConnectedComponent.sound hv.1
    · exact Set.finite_empty.subset fun v hv => absurd hv.2 hf
  refine ((cc_cube_finite (d := d) K).biUnion fun a _ => hS a).subset ?_
  rintro v ⟨hv0, hv1⟩
  -- the new component of a lost vertex is finite
  have hfin : ((openGraph (outer K ω)).connectedComponentMk v).supp.Finite := by
    by_contra hinf
    exact hv1 ((mem_uniqueInfiniteComponent_iff h₁ v).mpr hinf)
  obtain ⟨x, hx⟩ := (uniqueInfiniteComponent_infinite h₁).nonempty
  have hvx : (openGraph ω).Reachable v x :=
    SimpleGraph.ConnectedComponent.exact (hv0.trans (hsub hx).symm)
  obtain ⟨p⟩ := hvx
  rcases cc_walk K p with h | ⟨a, ha, h⟩
  · exact absurd ((SimpleGraph.ConnectedComponent.sound h).trans hx) hv1
  · refine Set.mem_biUnion ha ⟨h, ?_⟩
    rw [← SimpleGraph.ConnectedComponent.sound h]
    exact hfin

end IntegerRigidity.CutD
