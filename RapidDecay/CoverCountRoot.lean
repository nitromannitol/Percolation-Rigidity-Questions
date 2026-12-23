/-
`CoverCount` from its lemmas. The lemmas are hypotheses; none of them is proved here.
-/
import RapidDecay.PiecesMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical

namespace RigidityDecay

open LatticeProb.Percolation

/-- The number of points of `Z` in the open ball of radius `r` about `z`. -/
noncomputable def ballCount {d : ℕ} (Z : Finset (Vertex d)) (z : Vertex d) (r : ℝ) : ℕ :=
  (Z.filter fun y => vdist y z < r).card

/-- Lattice points in a ball. -/
def CardLeOfVdistLt (d : ℕ) : Prop :=
  ∀ (z : Vertex d) (r : ℝ), 1 ≤ r → ∀ Y : Finset (Vertex d),
    (∀ y ∈ Y, vdist y z < r) → (Y.card : ℝ) ≤ (3 * r) ^ d

/-- One step: a maximal separated subset of the ball has fewer than `m` points, and the balls of
radius `t` about its points cover. -/
def BallCountStep (d : ℕ) : Prop :=
  ∀ (Z : Finset (Vertex d)) (z₀ : Vertex d) (s t : ℝ), 0 < t → ∀ m K : ℕ,
    (∀ Y ⊆ Z, (∀ y ∈ Y, vdist y z₀ < s) →
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → t ≤ vdist y y') → Y.card < m) →
    (∀ z ∈ Z, ballCount Z z t ≤ K) → ballCount Z z₀ s ≤ m * K

/-- The iteration: after `n` steps the radius `s ^ ((1 - ε) ^ n)` is at most `T`. -/
def BallCountIterate (d : ℕ) : Prop :=
  ∀ (Z : Finset (Vertex d)) (m K : ℕ), 1 ≤ m → ∀ ε T S : ℝ, 0 < ε → ε < 1 →
    (∀ z₀ ∈ Z, ∀ s : ℝ, T ≤ s → s ≤ S → ∀ Y ⊆ Z, (∀ y ∈ Y, vdist y z₀ < s) →
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → s ^ (1 - ε) ≤ vdist y y') → Y.card < m) →
    (∀ z ∈ Z, ∀ s : ℝ, 1 ≤ s → s ≤ T → ballCount Z z s ≤ K) →
    ∀ (n : ℕ) (s : ℝ), 1 ≤ s → s ≤ S → s ^ ((1 - ε) ^ n) ≤ T →
    ∀ z ∈ Z, ballCount Z z s ≤ m ^ n * K

/-- The number of steps and the size of `m ^ n`. -/
def ExistsSteps : Prop :=
  ∀ (m : ℕ) (ε A : ℝ), 1 ≤ m → 0 < ε → ε < 1 → 0 < A →
    ∃ B R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → 1 ≤ scaleT A R ∧ scaleT A R ≤ 4 * R ∧
      ∃ n : ℕ, (4 * R) ^ ((1 - ε) ^ n) ≤ scaleT A R ∧ (m : ℝ) ^ n ≤ Real.log (2 + R) ^ B

/-- The constant of the last count goes into one more power of the logarithm. -/
def TerminalLe : Prop :=
  ∀ (A B : ℝ) (d : ℕ), 0 < A → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    Real.log (2 + R) ^ B * (3 * scaleT A R) ^ d ≤ Real.log (2 + R) ^ (B + A * d + 1)

/-- `CoverCount` from the lemmas. `BallCountStep` serves only the proof of `BallCountIterate`;
it is listed so that the statement names everything that is open. -/
theorem coverCount_of (d : ℕ) (hcard : CardLeOfVdistLt d) (_hstep : BallCountStep d)
    (hiter : BallCountIterate d) (hsteps : ExistsSteps) (hterm : TerminalLe) : CoverCount d := by
  intro m ε A hm hε hε1 hA
  obtain ⟨B, R₁, h₁⟩ := hsteps m ε A hm hε hε1 hA
  obtain ⟨R₂, h₂⟩ := hterm A B d hA
  refine ⟨B + A * d + 1, max (max R₁ R₂) 1, fun R hR Z hZ hsep => ?_⟩
  have hR₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR₂ : R₂ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  obtain ⟨hT1, _, n, hn, hmn⟩ := h₁ R hR₁
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using Real.rpow_nonneg hlog _
  have hT0 : 0 ≤ (3 * scaleT A R) ^ d := pow_nonneg (by linarith) _
  have hbase : ∀ z ∈ Z, ∀ s : ℝ, 1 ≤ s → s ≤ scaleT A R →
      ballCount Z z s ≤ ⌊(3 * scaleT A R) ^ d⌋₊ := by
    intro z _ s hs hsT
    refine Nat.le_floor ?_
    calc (ballCount Z z s : ℝ)
        ≤ (3 * s) ^ d := hcard z s hs _ fun y hy => (Finset.mem_filter.mp hy).2
      _ ≤ (3 * scaleT A R) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hcount := hiter Z m ⌊(3 * scaleT A R) ^ d⌋₊ hm ε (scaleT A R) (4 * R) hε hε1 hsep
    hbase n (4 * R) (by linarith) le_rfl hn z₀ hz₀
  have hall : ballCount Z z₀ (4 * R) = Z.card := by
    unfold ballCount
    rw [Finset.filter_true_of_mem]
    intro y hy
    have h1 := hZ y hy
    have h2 := hZ z₀ hz₀
    unfold vdist at h1 h2 ⊢
    have h3 := dist_triangle_right (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding z₀)
      (latticeEuclideanEmbedding 0)
    linarith
  rw [hall] at hcount
  calc (Z.card : ℝ)
      ≤ (m : ℝ) ^ n * (⌊(3 * scaleT A R) ^ d⌋₊ : ℝ) := by exact_mod_cast hcount
    _ ≤ Real.log (2 + R) ^ B * (3 * scaleT A R) ^ d :=
        mul_le_mul hmn (Nat.floor_le hT0) (Nat.cast_nonneg _) (Real.rpow_nonneg hlog _)
    _ ≤ Real.log (2 + R) ^ (B + A * d + 1) := h₂ R hR₂

end RigidityDecay

#print axioms RigidityDecay.coverCount_of
