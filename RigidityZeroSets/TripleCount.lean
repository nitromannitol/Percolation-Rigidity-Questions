/-
The planar count of Step 4: `t` disjoint connected sets, each next to a common set `E`, to a set
of the first kind and to a set of the second kind, are at most `2 n - 2` in number.

It is Euler's bound for planar bipartite graphs, in the form
`StationaryHarmonic.Planarity.planar_bipartite_bound` of the library stationary-harmonic-lean.
-/
import RigidityZeroSets.Pieces
import StationaryHarmonic.Planarity.Euler

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation StationaryHarmonic.Planarity

/-- Neighbours in the square grid are neighbours in the sense of the planarity library. -/
private lemma zadj_of_grid {x y : Vertex 2} (h : grid.Adj x y) : ZAdj x y := by
  obtain ⟨⟨i, h | h⟩, -⟩ := h
  · exact ⟨i, Or.inl h⟩
  · refine ⟨i, Or.inr ?_⟩
    rw [h]
    exact (add_sub_cancel_right y _).symm

private lemma zconnected_of_connected {A : Finset (Vertex 2)}
    (h : (grid.induce (↑A : Set (Vertex 2))).Connected) :
    A.Nonempty ∧ ZConnected (↑A : Set (Vertex 2)) := by
  constructor
  · obtain ⟨a⟩ := h.nonempty
    exact ⟨a.val, a.property⟩
  · intro x hx y hy
    have hr := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    exact hr.lift Subtype.val (fun a b hab => ⟨a.property, b.property, zadj_of_grid hab⟩)

theorem tripleCount_holds : TripleCount := by
  intro n t E P σ β hE hP hβ hEP hEβ hPβ hPd hβd hadjE hadjP hadjN ht
  let A : Unit ⊕ Fin n ⊕ Fin t → Finset (Vertex 2) := Sum.elim (fun _ => E) (Sum.elim P β)
  let W : Set (Unit ⊕ Fin n ⊕ Fin t) := Set.range fun k => Sum.inr (Sum.inr k)
  have hA : ∀ i, (grid.induce (↑(A i) : Set (Vertex 2))).Connected := by
    rintro (_ | j | k)
    exacts [hE, hP j, hβ k]
  have hdisj : Pairwise fun a b => Disjoint (A a) (A b) := by
    rintro (a | j | k) (b | l | m) h
    · exact absurd rfl h
    · exact hEP l
    · exact hEβ m
    · exact (hEP j).symm
    · exact hPd fun e => h (by rw [e])
    · exact hPβ j m
    · exact (hEβ k).symm
    · exact (hPβ l k).symm
    · exact hβd fun e => h (by rw [e])
  choose xe hxe ye hye hxye using hadjE
  choose j hj x hx y hy hxy using hadjP
  choose j' hj' x' hx' y' hy' hxy' using hadjN
  have hjj : ∀ k, j k ≠ j' k := fun k h => hj' k (h ▸ hj k)
  have hn : 2 ≤ n := by
    have := Fintype.one_lt_card_iff.mpr ⟨_, _, hjj ⟨0, ht⟩⟩
    rw [Fintype.card_fin] at this
    omega
  have hcard : Fintype.card (Unit ⊕ Fin n ⊕ Fin t) = 1 + n + t := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  -- three edges of the contracted graph at each `β k`
  let f : Fin t × Fin 3 → (Unit ⊕ Fin n ⊕ Fin t) × (Unit ⊕ Fin n ⊕ Fin t) := fun p =>
    (Sum.inr (Sum.inr p.1),
      ![Sum.inl (), Sum.inr (Sum.inl (j p.1)), Sum.inr (Sum.inl (j' p.1))] p.2)
  have hf : Function.Injective f := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : k = l := Sum.inr_injective (Sum.inr_injective h1)
    have key : a = b := by
      fin_cases a <;> fin_cases b <;> simp [hjj, (hjj _).symm] at h2 ⊢
    rw [key]
  have hsub : Finset.univ.image f ⊆ contractEdges A W := by
    intro p hp
    obtain ⟨⟨k, a⟩, -, rfl⟩ := Finset.mem_image.mp hp
    simp only [contractEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (f (k, a)).1 ∈ W := ⟨k, rfl⟩
    refine ⟨h1, ?_⟩
    fin_cases a
    · refine ⟨?_, xe k, hxe k, ye k, hye k, zadj_of_grid (hxye k)⟩
      rintro ⟨l, hl⟩
      simp [f] at hl
    · refine ⟨?_, x k, hx k, y k, hy k, zadj_of_grid (hxy k)⟩
      rintro ⟨l, hl⟩
      simp [f] at hl
    · refine ⟨?_, x' k, hx' k, y' k, hy' k, zadj_of_grid (hxy' k)⟩
      rintro ⟨l, hl⟩
      simp [f] at hl
  have h3 : 3 * t ≤ (contractEdges A W).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at this
    omega
  have hE4 := planar_bipartite_bound A (fun i => (zconnected_of_connected (hA i)).1)
    (fun i => (zconnected_of_connected (hA i)).2) hdisj W (by omega)
  omega

end RigidityZeroSets

#print axioms RigidityZeroSets.tripleCount_holds
#print axioms StationaryHarmonic.Planarity.planar_bipartite_bound
