# Check of rapid-decay.tex

The two reports below were written by an AI model, GPT-6.2 Sol. No person has checked the proof.

The reports read earlier sources than the file in this folder.

| source | SHA-256 |
|---|---|
| read in part 1 | `d69838b4bcac13a61ba21efc0bda065cb9896b6968f7d55279038f5293746ae1` |
| read in part 2 | `2079e51cb46e179c4d193bb91b19c324a8455b609bbc617dcb92fddd9af462f2` |
| after the changes made for part 2 | `c635498b331df8557d39c0ce69052cf73a23bf76dabfe7e770fd1454d0e3e548` |
| `rapid-decay.tex` in this folder | `bd9217570d59d8e737519286eebeb90f352fe2cddcb668d2a19672e85e45cd0f` |

How they differ:

- Between part 1 and part 2 the text was revised for the points of part 1.
- After part 2 three paragraphs were changed for its two points: step 2 of the outline, the opening of Section 3 and step 1 of the proof of Proposition 4.1. A later reading by an AI model of the three changed paragraphs found the change in step 1 of the proof of Proposition 4.1 correct and found the other two, both summaries of the proof, short of one clause; no proof, numbered statement or constant was affected. Both summaries were then replaced by the sentences which that reading proposed. The new wording was not read again.
- For this release the comment lines, the label on each page, the notice, the section on provenance and the document data were added, the reference list was written into the source, and one sentence on who takes responsibility was removed.

Line numbers and section numbers in the reports refer to the source that each report read. Links to files which are not in this repository are written as plain words.

## Part 1: reading of the whole text

The revision resolves eight of the ten prior issues, including the serious planar normalization defect. Two are partially resolved. The only remaining proof correction is in Step 1 of Proposition 4.1, where the lattice recentering needs a dimension-dependent radius allowance. I found no serious or fatal error in the higher-dimensional results.

I checked the revised TeX against the supplied PDF and reread the full paper. The sandbox prevented an independent SHA-256 check. TeX · PDF

## 1. Prior issues

| # | Prior issue | Status | Finding |
|---|---|---|---|
| 1 | Measurability of the harmonic coordinates | **RESOLVED** | Subtracting a constant gives an \(O(R^{1/2})\) outer error. Order-zero regularity reduces differences between fixed vertices to \(O(R^{-1/2})\), and the normalization at \(x_*\) gives the stated limit. The compact-feasibility argument for the counts and \(H_D\) is valid. |
| 2 | Radius range and boundary of the compact set in Proposition 4.1 | **PARTIALLY RESOLVED** | The neighborhood and the restriction \(\rho\leq\rho_0/4\) repair the original problems. The new radius \(\rho R+1\) can fail to cover \(RB\) for \(d\geq5\). See issue 1 below. |
| 3 | Planar normalization in BCD Propositions 5.7, 5.8 and 5.11 | **RESOLVED** | Remark 5.1 identifies the affected printed statements and gives the correct subtraction for zero cluster mass. The pendant dipole gives raw potential \(\mathbf1_a-1\) and zero-limit potential \(\mathbf1_a\). |
| 4 | Planar lower density and the flip argument | **RESOLVED** | The remark identifies the lower bound supplied by BCD’s good-site count for \(p=e_1\). It correctly distinguishes this bound from the printed \(\limsup\), identifies the corrected-plane drop as the relevant bridge test, and uses Lemmas 2.5 and 2.6 for the new proof. The rank-one identity has the correct sign. |
| 5 | Scope of the real-source counterexample | **RESOLVED** | The introduction and §5.1 now qualify the counterexample by allowing arbitrary real coefficients. The example leaves the simultaneous result for any prescribed countable coefficient class intact. |
| 6 | Fixed-set and fixed-source quantifiers and the counting rule | **PARTIALLY RESOLVED** | The outline fixes \(D\), Step 4 fixes \(f\) and \(p\), and §3 gives dimension at most \(n\). The summaries still differ from §3.3 on which edges enter the count and where the scale event is needed. See issue 2 below. |
| 7 | Boundary step in Lemma 3.2(ii) | **RESOLVED** | \(B_{T+2}(y_k)\) contains the first exit vertex, and \(T+1\) remains a valid displacement bound. |
| 8 | Dependence on \(j\) and the empty set \(D\) | **RESOLVED** | The Lemma 2.4 bound records its dependence on \(j\), and the proof of Theorem 1.2 disposes of \(D=\varnothing\) before interpolation. |
| 9 | Full-lattice Green function references | **RESOLVED** | The introduction specifies the planar potential kernel. The Uchiyama citation is appropriate without a locator. The centered second difference of the leading term is \(O(|x|^{-d})\), and each of the three shifted remainders has the same bound. Uchiyama · Schmidt–Verbitskiy, §2 |
| 10 | Attribution of finite-flip stability and translated estimates | **RESOLVED** | BCD Lemma 2.1 now supplies finite-flip stability. The text correctly translates Armstrong–Dario’s estimates from the origin and identifies Dario–Gu’s arbitrary-pole and arbitrary-center estimates. |

## 2. Result verdicts

The verdicts assign the compactness correction to Proposition 4.1, where it belongs. Its downstream applications require no additional proof changes.

| Result | Verdict |
|---|---|
| Theorem 1.1 | CORRECT |
| Theorem 1.2 | CORRECT |
| Theorem 1.3 | CORRECT |
| Theorem 1.4 | CORRECT |
| Proposition 4.1 | CORRECT WITH MINOR FIXES |
| Proposition 6.2 | CORRECT |
| Proposition 7.2 | CORRECT |
| Corollary 7.1 | CORRECT |
| Lemma 2.3 | CORRECT |
| Lemma 2.4 | CORRECT |
| Lemma 2.5 | CORRECT |
| Lemma 2.6 | CORRECT |
| Lemma 3.1 | CORRECT |
| Lemma 3.2 | CORRECT |

## 3. Remaining and new issues

1. **MINOR — Proposition 4.1, Step 1.** The nearest lattice point \(z_R\) to the center of \(RB\) can be \(\sqrt d/2\) away, so the claimed inclusion in the ball of radius \(\rho R+1\) fails in general. Apply Theorem 2.1 at \(z_R\) with inner radius \(\rho R+\sqrt d/2\) and outer radius \(\rho_0R\). For fixed \(\rho\leq\rho_0/4\) and large \(R\), the inner radius is at most half the outer radius, and \(RB\) contains \(B_{\rho R/2}(z_R)\), which supplies the density bound for restriction. For a general compact \(K\), use a dyadic scale comparable to \(R\) and large enough to cover \(RK\). The variance and polynomial approximation bounds then retain their stated orders. Step 1

2. **MINOR — Outline Step 2 and the opening of §3.** The outline’s outgoing marking rule now allows every eligible source, but its lower bound on counterexamples omits the condition \(\mathcal G_R\). The §3 opening still describes inverse openings as producing counterexamples, although §3.3 also counts edges witnessed by compact potentials. State the rule from §3.3 in both places. The outgoing count is zero off \(\mathcal G_R\), and its lower bound holds on \(H_D\cap\mathcal G_R\). An incoming edge is counted when opening it makes it eligible for the outgoing count. When summarizing interpolation, specify that \(s\) must exceed the stated power of \(T_R\). Outline · §3 opening · Counting rule

3. **MINOR — §1.1 and Remark 5.1.** The introduction can be read as attributing the zero-limit normalization to BCD’s printed statements. Call it the normalization required by the planar argument, and in the remark state the zero-mass hypothesis directly in the limit sentence and define \(\bar G\) as the homogenized planar Green function. If the remark gives the full corrected expansion for BCD Proposition 5.8, its leading term also needs the pole-derivative sign, \(-(\sum_y f(y)\Phi(y))\cdot\nabla\bar G(x)\), since \(\nabla_y\bar G(x-y)|_{y=0}=-\nabla\bar G(x)\). The remark’s decay-to-moment comparison is independent of that sign. Introduction · Remark 5.1 · BCD Proposition 5.8

## Part 2: last report

I verified that rapid-decay.tex matches SHA-256 prefix `2079e51cb46e` and checked all the listed passages against the compiled PDF.

1. **Radius allowance — PARTIALLY RESOLVED (minor wording).** The enlarged radius \(r_R=\rho R+\sqrt d/2\) covers \(RB\) in every dimension and is at most \(\rho_0R/2\) for fixed \(\rho\) and large \(R\). The inner inclusion \(B_{\rho R/2}(z_R)\subset RB\) justifies restriction of the normalized norms. The order-zero sentence still says to apply Theorem 2.1(iii) “down to radius \(\rho R\).” Change that to “down to radius \(r_R\), then restrict to \(RB\).” Since \(r_R\asymp\rho R\), the variance and polynomial approximation bounds retain their stated orders. The subsequent compactness, harmonicity, strong convergence, and nonvanishing steps check out. Proposition 4.1, Step 1

2. **Counting rule — PARTIALLY RESOLVED (minor exposition).** Outline Step 2 now qualifies the lower bound in its closing sentences and gives the interpolation scale. The §3 opening now allows any eligible witnessing source, including one whose potential has finite support. Both summaries still omit the scale condition from the **definition** of the count. As written, the unconditional upper bound for the closed-edge count lacks the hypothesis used by interpolation. In both summaries, set \(N_R^-=0\) off \(\mathcal G_R\) or when \(D\not\subset\mathcal C_\infty\), state the lower bound on \(H_D\cap\mathcal G_R\), and count a closed edge precisely when opening it makes that edge eligible for \(N_R^-\). The opened configuration’s membership in \(\mathcal G_R\) then supplies the scale bounds before opening. The path argument, rank-one identity, interpolation, and Bernoulli factor all check out under this rule. Section 3.3 already implements it correctly. Outline Step 2 · §3 opening · §3.3

3. **Planar normalization — RESOLVED.** The paragraph after Theorem 1.3 correctly presents the zero-limit normalization as a requirement of the planar argument. Remark 5.1 explicitly assumes zero mass, identifies \(\bar G\), and gives the correct constant subtraction. The pendant dipole has raw potential \(\mathbf1_a-1\) and normalized potential \(\mathbf1_a\). The dyadic lower-density statement for \(p=e_1\), the bridge test, and the decay-to-moment comparison also check out. That comparison is independent of the sign of the first-order term. After Theorem 1.3 · Remark 5.1

**Outline Step 4** checks out. For a fixed deterministic integer source and a fixed nonzero slope, closing an edge with both drops nonzero preserves the cluster vertex set and makes the corrected-plane moment nonzero. The positive lower density gives the flip-lemma conclusion, and the application to dipoles is valid. I found no additional errors in the listed passages. Outline Step 4

**PAPER: MINOR FIXES REMAIN.** Use the enlarged radius in the order-zero estimate in Proposition 4.1 and state the \(\mathcal G_R\) counting rule from §3.3 in both summaries.
