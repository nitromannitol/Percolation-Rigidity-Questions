# Check of zero-sets.tex

The report below was written by an AI model, GPT-6.2 Sol. No person has checked the proof.

The report read an earlier source than the file in this folder.

| source | SHA-256 |
|---|---|
| read by the report | `d1afd539caf2639e7c25353e459d89c7463c7d1c1c243881d457a791f64062f5` |
| after the changes made for the report | `506fac6389cc78f12e26d6da14a7a214afb364ea6f14c910edb320bdd44ead07` |
| `zero-sets.tex` in this folder | `68fef8822ee16572355ad312e127cb6ec46fa33aadc70d480e8e0de4229856df` |

How they differ:

- After the report seven lines were changed for its minor issues. A second AI reader read the changed places on 23 December. It found these seven lines correct and proposed one addition, the word "self-avoiding" in the definition of well-connected squares, which is now made. It did not read the rest of the text. The suggestions below for lines 36 and 229 are not among the changes; it found both lines true as they stand.
- For this release the comment lines, the label on each page, the notice, the section on provenance and the document data were added, the reference list was written into the source, and one sentence on who takes responsibility was removed.

Line numbers and section numbers in the report refer to the source that it read. Links to files which are not in this repository are written as plain words.

## Report

The planar results hold, including the prescribed zeros before \(J\) in Theorem 1.1. All remaining issues are minor. I checked all 17 changed TeX lines against the supplied baseline. The strengthened theorem and both steps of its proof were already present in that baseline, and I rechecked them directly. Revised TeX · Previous TeX

## Result verdicts

- **Theorem 1.1 — CORRECT.** One cutoff works for every assignment, including rational assignments, with the stated zeros on \(j_0\le j<J\).
- **Theorem 1.2 — CORRECT.** Both level sets have positive lower density, and the function can be rational-valued.
- **Theorem 1.3 — CORRECT.** The lower-density constant and the probability-one event are uniform over \(h\).
- **Remark 1.4 — CORRECT.** The all-open specialization works with deterministic \(\mathcal X_0\) and \(J\). The onset of the finite-radius estimate can depend on \(h\).
- **Proposition 3.1 — CORRECT WITH MINOR FIXES.** The proof uses a valid consequence of BCD Proposition 2.3. The standalone formulation of (2.3) should use the cited paper’s scale convention.
- **Lemma 4.1 — CORRECT.** The finite relations give exactly the stated test, and extending the functional gives harmonicity at every vertex over either field.

## Disposition of the nine prior issues

The numbering follows the nine remaining issues in the supplied audit. Prior audit

| # | Disposition |
|---|---|
| 1 | **Partly fixed.** The common cutoff, deterministic \(j_0\), and \(j\ge2\) qualification are explicit. The abstract still omits the early zeros and leaves the diameter and distance conventions implicit. |
| 2 | **Fixed correctly.** The BLMS summary gives centered axis-parallel squares, the absolute-value bound, and the density-one example in \(d\ge3\). The BCG summary gives sufficiently large \(n\) and the correct graph-metric balls. |
| 3 | **Partly fixed.** The source definition, largest source index, \(j\ge J\) restriction, early-zero pairing, and selected inside tiles are now explicit. The phrase about charge transfer still overstates the exact test, and the truncation summary should allow either sign. |
| 4 | **Fixed correctly.** The bad-scale definition, empty-set convention, uniform tail, and attribution of (2.4) are sound. |
| 5 | **Fixed correctly.** The explicit last-failing-size construction gives a measurable \(s_0\), hence measurable \(\mathcal X_0\) and \(J\). |
| 6 | **Fixed correctly.** The facial-walk typo is gone. The proof handles \(t=0\), subdivides the exterior connector, and suppresses the degree-two vertices on the retained arcs. |
| 7 | **Fixed correctly.** Every multiple of four \(K\ge4\) works in the all-open case with \(s_0=1\). The volume formula is exact, and the remark distinguishes the deterministic cutoffs from the onset for a given \(h\). |
| 8 | **Partly fixed.** Section 6 defines \(e_1\) and fixes \(a\). Its criterion is now correctly stated for interpolation on the tail at a fixed cutoff. It omits the finite-dimensional argument that recovers the earlier zeros after increasing the cutoff. |
| 9 | **Fixed correctly.** The obstruction concerns the selected zero paths, the boundary-size order is correct, and the higher-dimensional status is limited to what the present argument establishes. |

## Mathematical checks

**Theorem 1.1 and Lemma 4.1.** At a source of \(\Delta v_i\), some site of \(S_i\) is within one lattice step. If the largest source index is \(j\ge J\) and another boundary carries a source, the first-coordinate separation gives
\[
D\ge (1-a)2^j-(1+a)2^{j-1}-2\ge 2^j/3 .
\]
The last inequality holds for \(a\le1/32\) and \(2^j\ge48\). The source on \(A_j\) also gives \(\operatorname{dist}_\infty(0,S_i)\le (1+a)2^j+1\le10D\), and the choice of \(J\) gives \(D\ge\mathcal X_0\). The source count includes **all** boundaries from \(j_0\) through \(j\) and is at most \(16a2^j\). This contradicts \(16aC<1/3\). The disjoint Laplacian supports justify testing each restriction separately. A single-boundary restriction has zero total charge, and an early-only restriction pairs to zero with the prescribed data. This covers \(J=j_0\) as well. The finite linear relations respect the prescribed functional over \(\mathbb R\) and \(\mathbb Q\). Its extension kills every Laplacian row, including those at prescribed vertices. Each interior cluster vertex has an open path to the inner boundary, so the finite maximum principle fills every square from \(j_0\) onward. Lemma 4.1 and Theorem 1.1 proof

**Equation (2.4) and Theorem 1.2.** In \(d=2\), Dario–Gu (A.1) bounds the absolute density deviation by \(\mathcal O_{2/15}(C3^{-m})\). Their tail convention therefore bounds the bad-scale probability by \(2\exp(-c3^{2m/15})\), using \(\theta(p)>0\). The origin-centered triadic cube contains exactly \(3^{2m}\) sites, and stationarity transfers the bound to its translate at any lattice center \(z\). For \(3^m\le r<3^{m+1}\), \(\mathcal X(z)>r\) means some scale \(k\ge m\) is bad. Summing the tails gives the claimed bound in \(r\), uniformly in \(z\). When \(r\ge\mathcal X(z)\), the scale \(m\) is good and its cube fits in \(B_r(z)\), giving at least \(\theta(p)r^2/18\) sites. Countability gives the estimate simultaneously at all lattice centers almost surely. For Theorem 1.2, the failure probabilities at the centers \(2^je_1\) and radii \(\lfloor a2^j\rfloor\) are summable. The farthest Euclidean distance of a site in \(I_j\) increases with \(j\) and is at most \((1+2a)2^j\). Thus the largest included square and its predecessor give opposite parities with \(2^{j-1}\ge N/8\). The printed \(c4^{-4}N^2\) lower bound is valid for both. Dario–Gu tail convention · Proposition A.1 · Theorem 1.2 proof

**Proposition 3.1 and Remark 1.4.** The crossing definition agrees with BCD in requiring both directions. For the application, the parent and relevant subboxes have radii \(500K\), \(K/4\), and \(10K\). The subbox parameters fit in \([(500K)^{1/400}/2,50K]\) for large \(K\). Even if the subbox lengths are read geometrically as \(K/2\) and \(20K\), both fit in that interval. The largest relevant path-length threshold is \(20K/100=K/5\), supplied by the diameter assumption in (G2). Both tile tests use only bonds in \(B_i\), so the \(625\) residue classes give mutual independence within each class and the claimed summable \(O(s^2 2^{-s})\) bound. The exterior walk gives \(D\le Ks\) and meets the required search square. Greedy selection gives \(r\ge c_0s\) with the printed \(c_0=(8\cdot41^2)^{-1}\). The selected paths lie in the infinite cluster through their connection to \(w\). Each charged path supplies a distinct source, and each finite sign component supplies a source by the strict flux inequality. The last-contact construction and revised subdivisions give a simple bipartite planar graph with three distinct neighbors per retained branch. For \(t>0\), Euler’s bound gives \(t\le2n-2\le2m\), hence \(C=3K/c_0\) works. These contour tests give one event for every eligible \(v\). With all bonds open, (G1) and (G2) hold for every tile already at \(K=4\). The translated BLMS half-plane examples also show why the finite-radius estimate cannot have an onset uniform over all nonzero \(h\) on the lattice. BCD notation · BCD Proposition 2.3 · Proposition 3.1 proof

**Theorem 1.3.** Strict flux makes the sign component through the chosen nonzero site infinite. Its initial path to the inner shell gives \(D\ge m-|x_0|_\infty\). Each source of the truncation is across a cut edge from a nonzero endpoint, so \(4N_m\) bounds the source count, including after restriction to \(S_0\). This gives \(N_m\ge m/(8C)\) eventually. Summing with multiplicity at most two gives \(R^2/(80C)\) for large \(R\). The closed-ball inclusion and \(|B_N|\sim\pi N^2\) yield the stated \(c=(200\pi C)^{-1}\). The zero-set corollary uses the correct strict inequality and \(\limsup\). Theorem 1.3 proof

**Section 6.** The fixed-cutoff tail test is necessary by testing the assignment equal to one on a single cube and zero on the other tail cubes. It is sufficient by Lemma 4.1 and the maximum principle. The \(K_{3,n}\) obstruction can occur with selected branches: in the all-open lattice, put opposite signs on two finite parallel lines at \((x,\pm1,0)\), take widely spaced midpoint zeros \((x,0,0)\), and use disjoint vertical zero paths to a common exterior connector above the padded support. The contractions give one exterior vertex, two sign vertices, and \(n\) branch vertices. The ambient inner shell has \((2r_j+1)^d-(2r_j-1)^d\) sites for \(r_j=\lfloor a2^j\rfloor\ge1\), of order \(2^{j(d-1)}\). A linear source lower bound at the guaranteed diameter scale \(2^j\) is therefore insufficient for the planar counting argument. Section 6

## Remaining issues

1. **MINOR — Abstract and introduction, lines 36 and 59.** State that one almost surely finite \(J\) works for every assignment from \(J\) onward, with zeros on the squares \(j_0\le j<J\). Describe the support estimate using steps of \(\ell^\infty\)-length at most two, \(D=\operatorname{diam}_\infty S\) above an almost surely finite threshold, and \(\operatorname{dist}_\infty(0,S)\le10D\). At line 59, write “The squares and \(j_0\) are deterministic. The cutoff \(J\) may depend on the environment and works for every assignment.” Abstract · Introduction

2. **MINOR — Strategy, lines 84–92.** Specify \(A=\bigcup_{j\ge j_0}A_j\). Define net charge on \(A_j\) as \(\sum_{y\in A_j}\Delta v(y)\). For arbitrary tail data and fixed earlier zeros, the exact test is that this sum vanish for every \(j\ge J\) and every eligible \(v\). Say explicitly that Proposition 3.1 excludes a restriction with sources on two boundaries when its largest source index is at least \(J\). In the truncation sentence, refer to the open sign component through a fixed nonzero site, or explicitly replace \(h\) by \(-h\) when needed. Strategy

3. **MINOR — Well-connectedness, lines 123–125 and 152.** Use BCD’s index convention consistently in the definition and (2.3), with parent \(Q_R\), subboxes \(Q_M\), and thresholds \(R^{1/400}/2\), \(R/10\), and \(M/100\) in those indices. Then use \(R=500K\) and \(M=K/4,10K\) in the tile proof. BCD calls its radius index the “side length.” A literal conversion of the full event with \(R=N/2\) covers subboxes of geometric side at least \((N/2)^{1/400}\), whereas the printed definition asks for all sides down to \(N^{1/400}/2\). The particular tile subboxes satisfy either bound, so this normalization issue leaves the proof intact. Well-connectedness definition · Tile comparison

4. **MINOR — Higher-dimensional reduction, lines 98 and 229.** Define \(j_0\) as in Theorem 1.1 and take \(J\ge j_0\). For the strengthened assertion at fixed \(J\), allow sources on all \(A_j\) from \(j_0\) onward and require zero charge on each \(A_j\) with \(j\ge J\). To recover that assertion from the printed tail hypothesis, observe that the vector of tail charges factors through the finitely many early source values. Two tests with the same early source values differ by a tail-only test, whose tail charges vanish by hypothesis. The image is finite-dimensional and consists of finitely supported sequences. A basis has support below some common \(J'\ge J\), so all tests have zero charge from \(J'\) onward. Lemma 4.1 and the maximum principle then give interpolation with zeros on \(j_0\le j<J'\). In the introduction, name both obstructions from Section 6, the loss of the planar branch count and the faster growth of the cube boundaries. Introduction · Higher-dimensional reduction

AUDIT: ISSUES
