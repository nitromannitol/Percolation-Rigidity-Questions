# Check of small-values.tex

The report below was written by an AI model, Claude Opus 5.6. No person has checked the proof.

The report read an earlier source than the file in this folder. The question put to the reader named the checksum of that
source; the report says that it did not compute it again.

| source | SHA-256 |
|---|---|
| read by the report | `c25c8b8e6bdfaa06de5c6e3bd6c1d25fa7c8033bdc6c0102e1bdb0503dc41d76` |
| `small-values.tex` in this folder | `536ce8d0d3704477c306ffcf705e880c5961e3b085b5183cf2c5e251fc56e1d4` |

How they differ:

- For this release the label on each page, the notice, the section on provenance and the document data were added, and a
  closing note on the origin of the argument was replaced by that section. No statement and no proof changed.
- The report lists clarifications which it calls optional. None of them was added to the text.

Line numbers in the report refer to the source that it read, and those in step 10 marked as the paper's definition refer to
the source of the paper of Bou-Rabee, Cooperman and Dario. Left out of the report here: a plan for a proof in Lean, and two
remarks on files which are not in this repository.

## Report

TRUE

**Verdict in one line.** Given Dario–Gu Theorem 1 and Proposition A.1, the theorem of l.32-38 is correctly proved for all d ≥ 2 and p_c(d) < p < 1, and it refutes Problem 1.7 as printed.

### Answer

I rederived all ten steps and found no gap and no wrong power, sign or order of constants. No correction is needed; some optional clarifications are listed below.

- **Why it closes.** Write τ = R^{1/8} and s = R/τ = τ⁷. The continuum estimate gains s⁻²τ^{-1/2}, and every transfer error is at most C s⁻²τ⁻¹.
- **Exponential factors.** The weights differ by at most e^{Cτ}. This factor only meets a heat-flow decay e^{-cτ²}, over distance cR in time 2s².
- **What it does not refute.** A version asking for sufficiently high density is untouched. The balls here have a = ε/2 < 1/64, so the set has small density.

### The ten steps

W = e^Φ; V and F₀ are the norms of Wv and WΔv on A_4, as at l.196.

1. **CORRECT (l.59-75).**
   - v ↦ e^ΦΔv is injective by (1.3), so the functional is well defined. Testing with δ_z gives Δu = f.
   - f lives on L−1 ≤ |x| ≤ L+1: at most C L^{d−1} points, with r ≤ 2L. This gives l.69.
   - Then |u| < 1/2 on B_{L/4}, and |h| = |u| ≤ ½e^{−T^α} on the distant balls, so c = 1.
   - The constant in (1.3) must not depend on L, and it does not.
   - A dyadic T in [N/4, N/2] gives at least c4^{−d}N^d points in B_N.
2. **CORRECT (l.86-119).**
   - I recomputed S, A, the commutator and the rewriting with q = H(ν,ν) − m.
   - The trace bound is used only for pairs (ν, ξ) with ν = ∇ψ/|∇ψ|. It gives H + qI ≥ m on ν^⊥, hence ≥ −C|v·ν|² on all vectors.
   - The proof needs |∇ψ| ≥ m and derivatives of orders 1 to 4. It never needs a bound on ψ itself.
3. **CORRECT (l.121-156).**
   - The order is μ(d), then ε(d), then δ(d). The Hessian of F on 1/16 ≤ |y| ≤ 1/8 is bounded uniformly in ε.
   - Wells are disjoint, since 9/8 < 14/8, and r/T lies in [0.875, 1.127] on them.
   - b₀ = (5/4)^{1/16} < b₁ = (25/16)^{1/16}.
   - (2.4) holds because the two transverse positions differ by δr.
4. **CORRECT (l.158-170).**
   - On the cutoff support r/R ∈ [1/4, 8] and |(Y_i)_⊥| > δr/4. So the gradient, trace and derivative bounds depend on d only.
   - Only T/R ∈ {1/4, 1/2, 1, 2, 4, 8} can contribute, which gives uniformity in L and R.
   - Where φ_i = Φ the cutoff is 1. The maximum is never differentiated.
5. **CORRECT (l.176-188).**
   - Theorem 1 with δ = 1/4 gives t^{−d/2−1/4} ≤ s^{−d−1/2}. Its condition t ≥ |x−y| holds since |x−y| ≤ 200R ≤ s² = R^{7/4}.
   - Constants do not depend on the starting point, so the union bounds and the tail of L_* are fine.
   - b is odd, so the half-open cubes have the same lattice points as Dario–Gu's. κ = σ̄²/2 matches their normalization.
6. **CORRECT (l.190-221).**
   - (3.5) holds because r ≥ R/32 on short segments and |Φ| ≤ Cτ on A_4.
   - Completing the square costs a constant, and Schur gives (3.6) and (3.7), using b/s ≤ 3τ⁻³.
   - A_4 ⊂ B_{32R} ⊂ B_{100R}, so (3.1) applies.
7. **CORRECT (l.223-243).**
   - *Source near the edge.* On E all neighbours lie in A_4, so Δv_R = Δv there. The remaining source has norm at most 4d e^{Cτ}V.
   - *Distance.* That source sits where r ≤ R/16+1 or r ≥ 32R−1, while A_3 is R/8 ≤ r ≤ 16R. Since r is 1-Lipschitz, c₀ = 1/32 works for R ≥ 32.
   - *Constants.* The Davies constant is D = 1.1d for λ ≤ 1. Take c₁ = c₀/(4D) and λ = c₁τ⁻⁶. The exponent 2Dλ²s² − c₀Rλ equals −c₀²τ²/(8D), which beats e^{2Cτ} for large τ.
   - No kernel bound at short times is used.
8. **CORRECT (l.245-269).** All powers recomputed, uniformly in L, R and v:

| Error | Size | Allowed |
|---|---|---|
| Kernel error on values, (3.10) | τ^{-7/2} V | τ⁻¹ V |
| Edge source on values, (3.10) | s² e^{−cτ²} V | τ⁻¹ V |
| Unit cubes, l.261 | τ⁻⁷ V | τ⁻¹ V |
| Kernel error on Laplacians, (3.11) | s⁻² τ^{-7/2} V | s⁻² τ⁻¹ V |
| Edge source on Laplacians, (3.11) | e^{−cτ²} V | s⁻² τ⁻¹ V |
| Triadic cubes, l.269 | 3 s⁻² τ⁻³ V | s⁻² τ⁻¹ V |

9. **CORRECT (l.271-280).**
   - The only tight term is the gradient in the localization: (Rs)⁻¹V = s⁻²τ⁻¹V against the gain s⁻²τ^{-1/2}.
   - After squaring, the factor is at most C L^{-1/8}. Each point lies in at most 10 of the sets A_4. Finite support of v makes the absorbed quantity finite.
10. **CORRECT: it refutes the printed problem.** {|h| ≤ 1} contains the union of the balls intersected with the cluster. That set has positive lower density in balls centred at 0, which is the paper's definition (l.148-152).

### Extreme cases

- **d = 2:** the trace condition reads Δψ ≥ 2m. In a well core the trace is 2ε²/(ε²+|y|²)² ≥ 0. Nothing breaks.
- **Large d:** only constants change.
- **d = 1:** d ≥ 2 is really used.
  - The shift along e₂ (l.146) avoids the critical points of φ, which all lie on the x₁-axis.
  - Both Dario–Gu inputs need it; the exponent in A.1 is 0 at d = 1.
  - On ℤ harmonic functions are affine, so the conclusion is false there.
- **p near p_c:** C and L_* may blow up; a and c do not depend on p. **p near 1:** nothing happens.
- **L = L_\*:** allowed, since only scales R ≥ L are used.
- **R = L, near the origin:** r ≥ L, so there is no inner edge. At x = 0 the weight φ₁ is larger. At the critical point of φ₁, x = −δr e₂, φ₀ is larger.
- **v = 0:** trivial. **v = δ_z:** true with C = 1, since |Δδ_z(z)| = deg z ≥ 1 and r ≥ 1.
- **Dead ends:** harmless. Only degree ≤ 2d is used, never connectivity or a lower degree bound.
- **Ties:** both indices are admissible, and both transverse distances are at least δr/2.
- **x_⊥ = 0:** φ₁ > φ₀ and |(Y₁)_⊥| = δr.
- **Deep in a well:** derivatives are bounded by fixed powers of 1/ε(d), and φ₁ takes over on the axis.
- **Support across the edge of A_4:** handled by E in step 7. Values of v outside A_4 never enter.
- **First well T = 16L:** its support is 14L ≤ |x| ≤ 18L, away from the sphere |x| = L.

### Clarifications worth adding (none is a gap)

- **l.74:** χ = 0 on the distant balls because (1−a)16L > L; also ‖e^{−Φ}u‖₂ < 1/2.
- **l.170:** on the right-hand side use e^{φ_i} ≤ W.
- **l.246:** s²e^{−cτ²} ≤ Cτ⁻¹.
- **l.259:** (3.7) is an integral over ℝ^d but is used at lattice points. Pass through the unit cube; the radius 2√d·b leaves room for this.
- **Thresholds on R:** collect them in one place: R ≥ 32, √d·b ≤ R/8, s² ≥ 200R, C/s ≤ 1, τ ≥ C(d,p).

### Not checked

- The sha256 values (I have no hash tool).
- The proofs inside Dario–Gu. I checked only the statements, hypotheses and normalization of the two results.
- Existence and uniqueness of the infinite cluster (assumed), and whether the result is new.
- Numerical values of C, μ, ε, δ or L_*.
- Lean: nothing was run.
