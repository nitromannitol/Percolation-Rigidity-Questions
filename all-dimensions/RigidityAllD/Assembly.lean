import RigidityAllD.StatementsA

/-!
# The theorem, and the failure of the printed problem

The deterministic theorem is applied on the unique infinite cluster, on the event of probability
one where the heat kernel bound `HeatBound` and the density bound `DensityBound` hold at all large
dyadic scales. The function is bounded on a set of positive density and is not constant, which
contradicts the printed problem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- A set of positive density stays one when it is enlarged. -/
private lemma positiveDensity_mono {d : ℕ} {ω : Configuration d} (K : OpenComponent ω)
    {A B : Set K} (hAB : A ⊆ B) (hA : PositiveDensity K A) : PositiveDensity K B := by
  obtain ⟨c, hc, h⟩ := hA
  refine ⟨c, hc, h.mono fun N hN => hN.trans ?_⟩
  have h1 : (latticeBall d N).Finite := by
    refine (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N)).finite_toSet.subset
      fun y hy => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have h2 : |(y i : ℝ)| ≤ N := by
      have h3 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hy
      rw [Real.norm_eq_abs] at h3
      exact h3
    have h4 := abs_le.1 h2
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  have h5 : (sitesIn K B N).Finite :=
    (h1.preimage (f := fun x : K => x.val)
      (Set.injOn_of_injective Subtype.val_injective)).subset fun x hx => hx.2
  exact_mod_cast Set.ncard_le_ncard (show sitesIn K A N ⊆ sitesIn K B N from
    fun x hx => ⟨hAB hx.1, hx.2⟩) h5

/-- The theorem of `SmallOnDenseSet` for every `p` above the critical value, and the failure of
`PrintedProblem`. -/
theorem assembly_of : Assembly := by
  intro hcarl hcore hheat hdens hDG hconc hclus d _ hd
  obtain ⟨P, hP, hgeo, hC⟩ := hcarl d hd
  have hε : 0 < P.ε := hP.2.1
  refine ⟨P.ε / 2, 1, by positivity, one_pos, fun p hpc hp1 => ?_⟩
  obtain ⟨hθ, huniq⟩ := hclus d hd p hpc hp1
  obtain ⟨κ, C₀, hκ, hC₀, hH1⟩ := hheat d hd (hDG d hd) p hpc hp1 hθ
  have hH2 := hdens d hd hconc p hpc hp1 hθ
  obtain ⟨L₁, hL₁⟩ := hcore d hd P hP hgeo hC (theta d p) κ C₀ hθ hκ hC₀
  have hmain : SmallOnDenseSet d p (P.ε / 2) 1 := by
    filter_upwards [huniq, hH1, hH2] with ω hu h1 h2
    obtain ⟨R₁, h1⟩ := h1 hu
    obtain ⟨R₂, h2⟩ := h2 hu
    obtain ⟨n, hn⟩ : ∃ n : ℕ, L₁ + R₁ + R₂ ≤ 2 ^ n :=
      ⟨L₁ + R₁ + R₂, Nat.lt_two_pow_self.le⟩
    obtain ⟨h, hharm, hne, hfar, hpos⟩ := hL₁ ω (uniqueInfiniteComponent hu) (2 ^ n) ⟨n, rfl⟩
      (by omega) fun R hR hLR => ⟨h1 R hR (by omega), h2 R hR (by omega)⟩
    refine ⟨hu, h, hharm, hne, 16 * 2 ^ n, fun T hT hTL x hx => ?_, hpos⟩
    rw [neg_one_mul]
    exact hfar T hT hTL x hx
  refine ⟨hmain, fun hprinted => ?_⟩
  have : IsProbabilityMeasure (latticeBondLaw d p) := by
    unfold latticeBondLaw; infer_instance
  obtain ⟨ω, ⟨hu, h, hharm, ⟨x, y, hne⟩, T₀, hfar, hpos⟩, ⟨hu', hconst⟩⟩ :=
    (hmain.and hprinted).exists
  refine hne (hconst h hharm ⟨1, positiveDensity_mono _ ?_ hpos⟩ x y)
  rintro z ⟨T, hT, hTL, hz⟩
  refine (hfar T hT hTL z hz).trans (Real.exp_le_one_iff.2 ?_)
  rw [neg_one_mul, neg_nonpos]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end RigidityAllD

#print axioms RigidityAllD.assembly_of
