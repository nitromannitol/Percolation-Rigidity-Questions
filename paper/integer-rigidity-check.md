# Check of integer-rigidity.tex

The text was written by AI models. No person has checked the proof. The merged text as a whole was **not** checked again as a proof, and it was not refereed. This file was put together by an AI reader, which also did the merge. For the paper and for the note from which the text was merged alike: AI agents run by Ahmed Bou-Rabee; the records at hand do not name the model. Neither of the two is posted.

| source | SHA-256 |
|---|---|
| read by the second reading | `fa8da91d13173dff34a29235c72c09302eba9980625c26fbefa8c6a1d25e5d7f` |
| after the repairs made for that reading | `3fc6af2c4d255cffacf3f48017e9982b392515de97a9855a42b2af869bcd020a` |
| `integer-rigidity.tex` in this folder | `810fb9314f4551fb7d539475d0994c3e16a08bf526cd0ea572fe22561e6b034f` |
| the paper, one source of the merge | `adea8edfb04382ffcaed94bce6ee41e69598c481fef09cb7ed5ae8eb979a9664` |
| the elementary note, the other source | `8081fa0c41264bf6ad59be548b2a729ba4e20e96ad4aa5a8e458bcde427d5656` |

How the first three differ:

- After the second reading a lower bound on K was repaired in the proof of Theorem 1.1 and in the summary of Proposition 3.1, and the words on who wrote the sources were changed. Then only the changed lines were read, and the text was compared with its sources by script. **This file was not read again.**
- For this release the line on how to cite the text, the sentence on the formal proof and the BibTeX entry were changed. No statement and no proof changed.

Theorem 1.1 of the text has a Lean statement and proof in this repository. The Lean code does not check the text, and it does not cover the other claims made in it. The statements below that nothing was compiled, or that no Lean proof is claimed, describe the time of the report in which they stand.

Line numbers ("l.") in the reports refer to the sources that they read. The reports call Problem 1.4 also "Problem C". Links and names of files which are not in this repository are written as plain words.

## Second reading of the merged text

A second AI reader, who did not make the merge, read the version with SHA-256 prefix `fa8da91d1317`, 24 December 2026. It applied the listed changes to the two sources and compared the result with the text, and read the abstract, the strategy items, the summary in Section 2, the proof of Theorem 1.1, the opening of Section 3, Lemma 3.2, Proposition 3.1 and Proposition 5.1 with their proofs, the cross-references and the bibliography. **Section 4 was not re-read.** It found no step that looks wrong. Its one remark was the missing lower bound K_0'(d) in the proof of Theorem 1.1.

## Which part comes from which source

| Part of the text | Source |
|---|---|
| Abstract (one clause changed), Section 1 (one item of the strategy changed, the diagram as a list), Section 2 (one lower bound on K added in the summary of Proposition 3.1 and one in the proof of Theorem 1.1) | paper |
| Section 3 up to Lemma 3.1 and its proof (one sentence of the opening changed) | paper |
| Theorem 3.A, Lemma 3.B and their proofs | note, section 1 (heads renamed, one linking sentence added, one sentence dropped) |
| Lemma 3.2 | statement put together from the paper's Lemma 3.2 and the definitions of the note's section 2; proof is the note's section 2 (three small changes) |
| Proposition 3.1 and its proof | paper (the set of primes renamed, four places) |
| Sections 4 and 5 | paper |
| References | paper, two entries removed |
| Notice, label, "Provenance of this text" | new |

Every changed place, old and new words, is in a list of changes which is not in this repository.

## Objections of the old reports that stay open for a part that is kept

From the final audit, word for word.

10. Notation. MINOR. K_m denotes both the scales of Section 2 and the cones of Lemma 5.3. M denotes M_K, ⌊K/4⌋ and the terminals M_1 and M_2. C denotes C_K, cubes and constants. Fix: rename the cones and the side length.

11. Citations. MINOR. I could not check Huang (2015, Theorem 1.1) or Grimmett (1999, Theorem 8.18) against a local copy, and the folder of references holds neither. Lemma 5.4 is introduced with "we recall" but has no source. Fix: check the locators, and credit Lemma 5.4 or state that it is new.

3. Lemma 5.2 overview, line 256. MINOR. The Green's functions are BCD (2.7) and (2.8) in the local source. Equation (2.10) there is a tail bound, and (2.11) lies inside a proof. Fix: correct the locators against the published version.

State in this text. Issue 10: the cones of Lemma 5.3 are defined with another letter, but two places in Section 5 still write K_(m*) for the cone; M and C still carry several meanings. Issue 11: the citation of Huang is gone; the locator in Grimmett has not been checked against a copy; Lemma 5.4 is no longer introduced by "we recall", but has neither a source nor a statement that it is new. Issue 3: the locators (2.7) and (2.8) are in the text; no record says that they were compared with the published version.

The other issues of the three reports are repaired in the text or concern the arithmetic that was replaced. This is the merging reader's own comparison.

New with the merge: in Theorem 3.A, Lemma 3.B and their proofs, K(.) is the continuant and not the side length (the text says so), and the letters p, r, D, C, A, B are local to those proofs.

## First part: the reading of the elementary note

By an AI reader that did not write the note, 24 December 2026. Nothing was compiled. Line numbers ("l.") are those of the paper. Section 3 of the note is not part of the text.

**Verdict: every step is RIGHT. I found no gap and no step to repair.**

#### Section 1
| Step | Verdict and reason |
|---|---|
| Theorem, range k >= 3, 2 <= N <= 2^floor((k-2)/2) | RIGHT. For k = 3 the range is empty, so nothing is claimed there; from k = 4 on N = 2 is allowed. |
| [0; w] = K(w_+)/K(w), K(rev w) = K(w), lowest terms | RIGHT. Product of T(a) is ((K(w), K(w^-)), (K(w_+), K(w_+^-))); determinant (-1)^t gives coprimality; each T(a) is symmetric, so transposing reverses the list. |
| K(U,0,V) = K(U)K(V_+) + K(U^-)K(V), U and V nonempty | RIGHT. Upper row of T(U)T(0) is (K(U^-), K(U)); first column of T(V) is (K(V), K(V_+)). |
| T(a)T(0)T(b) = T(a+b) | RIGHT. T(a)T(0) = ((1,a),(0,1)). So a single zero is removed by adding its two neighbours, and the length drops by 2 (three entries become one). |
| Common prefix: cross-determinant unchanged up to sign | RIGHT. Prepending c maps (numerator, denominator) by ((0,1),(1,c)), determinant -1; the absolute value does not depend on the parity of the prefix length, and the new pairs stay reduced. |
| Residual lists have equal length j >= 2 and first entries 1 and 2 | RIGHT. a and b differ, have equal length and the same last entry, so the first difference is before the last place. Swapping them only changes the sign. |
| Equal lists, or one a prefix of the other | RIGHT (excluded). a != b and equal length, so neither is a prefix of the other. A and B are nonempty. |
| D = (p - p') r + p r' > 0 | RIGHT. Values p/(p+p') and r/(2r+r'); 0 < p' < p because [0; A] is in (0,1) when A ends in 2. No sign case is left. |
| C for 1 - [0; A], first entry 2 | RIGHT. 1 - 1/(2+x) = 1/(1 + 1/(1+x)), C = (1,1,A'); also for A' empty (C = (1,1), value 1/2). |
| C for 1 - [0; A], first entry 1 | RIGHT. A = (1) is impossible (A ends in 2), so A = (1,e,A''); C = (e+1,A''), also for A'' empty (C = (3)). |
| K(C) = p, K(C_+) = p - p' | RIGHT. Both (p - p')/p and K(C_+)/K(C) are reduced with positive terms. |
| U = rev C: K(U) = p, K(U^-) = p - p', K(U,0,B) = D | RIGHT. Reversal turns "delete the first of C" into "delete the last of U"; holds when \|C\| = 1 or \|B\| = 1 (K of the empty list is 1). |
| Every entry of the merged list is in 1..5 | RIGHT. Only one zero is introduced. The joint is (first of C, in {1,2,3}) + (first of B, in {1,2}), between 2 and 5. Elsewhere U has entries 1,2,3 and B has 1,2, both ends included; no zero remains. |
| Length at most 2k, nonempty | RIGHT. \|U\| + \|B\| - 1 <= j + (j-1) - 1 = 2j - 2 <= 2k - 2. |
| 2^(k-1) lists give distinct fractions | RIGHT. Equal length and every nonfinal tail in (0,1), so the entries are read off one by one. |
| Pigeonhole modulo N | RIGHT. At most N^2 <= 2^(2 floor((k-2)/2)) <= 2^(k-2) < 2^(k-1) pairs, so two distinct lists agree; then PS - QR = 0 mod N and it is not 0. |
| The multiple n = \|PS - QR\| is itself the reduced denominator; n <= 6^(2k) | RIGHT. n = K(w), so [0; w] = K(w_+)/n is reduced, with no cancellation. q_i <= (a_i + 1) q_(i-1) <= 6 q_(i-1). |
| n in D_5 | RIGHT. n >= N >= 2, so w is not (1), 1 <= K(w_+) < n. A last entry 1 is allowed by the Lean definition. |

#### Section 2
| Step | Verdict and reason |
|---|---|
| k = floor(c5 K^d / (4 log 6)), Y_K, B_K, primes B_K < q <= Y_K | RIGHT. For large K, k >= 3, and every such q is in the range of N. |
| n with q \| n, 1000 < n <= 6^(2k) <= exp(c5 K^d/2) <= X_K | RIGHT. n >= q > B_K >= 1000; 2k log 6 <= c5 K^d/2. |
| q > 12 d K + 480 (= q > R_0) | RIGHT. B_K is at least this. |
| binom(2j,j) divides lcm(1..Y), j = floor(Y/2) | RIGHT. Legendre: each term is 0 or 1 and vanishes for q^a > 2j, and 2j <= Y. |
| log lcm >= 2j log 2 - log(2j+1) | RIGHT. 4^j <= (2j+1) binom(2j,j). |
| theta(Y) >= (Y-1) log 2 - log(Y+1) - sqrt(Y) log Y | RIGHT. Only primes q <= sqrt Y have exponent >= 2, at most sqrt Y of them, each with excess at most log Y; 2j >= Y - 1. |
| Removing primes <= B_K costs at most B_K log B_K | RIGHT. At most B_K primes, each log at most log B_K. |
| log Y_K = (c5 log 2 / (8 log 6)) K^d + O(1) | RIGHT. floor((k-2)/2) = k/2 + O(1). |
| log M_K >= Y_K/4 >= exp(c* K^d), c* = c5 log 2/(16 log 6), for large K | RIGHT. log 2 > 1/4 and the error terms are o(Y_K) (B_K log B_K is only about K log K); c* is half the exponent of Y_K, so the factor 1/4 is absorbed. |

"For all large K" is used only through: k >= 3, the error terms, and K >= K_0 of Lemma 3.1. Each is compatible with the rest.

#### Section 3 (the rest of the old proof), checked against the refereed text
| Step | Verdict and reason |
|---|---|
| Lemma 3.1 unchanged | RIGHT. It does not mention primes; it serves every n in D_5 with 1000 <= n <= X_K. |
| Proposition 3.1 unchanged with the new set | RIGHT. Its proof (lines 173 to 192 of the paper) uses of q only: prime, finitely many, q divides an admissible n, q > R_0. |
| Section 2 with c* (l.69-90) | RIGHT. (4L+1)^d is at most 5^d exp(c* K^d/2), and M_K >= exp(exp(c* K^d)) still beats it. |
| Section 5 with c* (l.336-365) | RIGHT. c* enters through L_K; the last bound is exp(130 d C5 K^(d-1) - (c*/(2d)) K^d), which tends to 0 for every c* > 0 since d >= 2. In Lean this is proved: RadiusPiece is stated and proved for every c > 0. |

#### Own tests
All 2,794,155 pairs of lists for k = 2..12: the list built as in the proof has continuant \|PS - QR\| > 0, entries 1..5, length <= 2j-2. The theorem for every N from 2 to 1024 with the smallest allowed k. binom(2j,j) \| lcm and the theta bound for 4 <= Y <= 5000. The exponent comparison of the last row of Section 2 at c5 K^d = 10^3, 10^5, 10^7.

## Second part: the old reports on the paper

They were written against earlier versions of the paper (SHA-256 prefixes `6f88deec518a8a28` for the two full audits and `b2cd868786069f05` for the final audit; the source here is `adea8edfb04382ff`). Those versions used Huang's theorem and Mertens' theorem: what the reports say about Lemma 3.2, about these two theorems and about c_* = c_5/2 concerns the arithmetic that was replaced. Line numbers in the reports refer to the versions they checked. Words and objections are unchanged; names of files that are not posted are replaced by plain words.

### Final audit of the paper solving Problem C

Audited file: the paper, sha256 prefix b2cd868786069f05, unchanged during the audit. Auditor: a fresh Claude subagent, 2026-11-27; the audit file was saved at 10:35. The report follows as returned. Scripts are in the session scratchpad, a scratch folder that is not posted.

#### Verdicts

- Section 2, deduction of Theorem 1.1 from Propositions 3.1, 4.1 and 5.1: CORRECT.
- Lemma 3.1: CORRECT WITH MINOR FIXES (issues 1, 4, 6, 9).
- Lemma 3.2: CORRECT.
- Proposition 3.1: CORRECT WITH MINOR FIXES (issues 6, 8).
- Lemma 4.1: CORRECT WITH MINOR FIXES (issue 7).
- Proposition 4.1: CORRECT.
- Lemma 5.1: CORRECT.
- Lemma 5.2: CORRECT WITH MINOR FIXES (issues 3, 7).
- Lemma 5.3, Lemma 5.4 and Proposition 5.1: CORRECT.
- Theorem 1.1, parts 1 and 2: CORRECT WITH MINOR FIXES.

#### Computer checks

1. Bridges (a script). I tested 35 values of n in D_5 between 1000 and 60000, with random rail splits, stem lengths and ladder orientations. Exact arithmetic gives R_eff(A_K, C_K) = s_1 + 480 + s_2 and phi(M_1) = m_1/n, and the admissible integer stem currents are exactly nZ. This is stronger than n | 480 I.
2. Embedding (a script). For all 25 digit pairs, the eleven paths of the central embedding are simple and have the stated lengths. They meet only at the four terminals, each terminal has degree 4, and the ports (−41,0), (41,0) and the corridor stay free. The straight move, the in-plane turn and the orthogonal turn (in three dimensions) work for all 25 digit pairs, with no vertex on a non-port face.
3. Routing (a script). For d = 2 and K = 60, all 191904 pairs (A_K, C_K) give vertex-disjoint simple paths of length at most 458 ≤ 6dK inside the collar and corridor. For d = 3 and K = 60, 154 pairs pass, including the reflected and antipodal cases.

#### The logic, checked independently

The event E_1(Q_K) constrains 2d(2K−1)^{d−1} + O(dK) edges, so it costs exp(−C K^{d−1}) for every d ≥ 2. Given F_J and {I_R = J}, the cube types are i.i.d. Bernoulli(θ). Both types are two-terminal networks of resistance R_0, so the lattice of integer harmonic functions on the reduced graph, taken mod q, has F_q-dimension at most |∂Q_R|. Each bridge cube whose constraint is not yet implied lowers this dimension by one. The predictable exponential martingale with λ = log 2 bounds the number of such cubes by 2|∂Q_R|/θ, except with probability exp(−|∂Q_R|/4). A cavity with a mod-q witness is such a cube, so these cavities have density zero. In Proposition 5.1, the edge toggle, the space W_L of dimension at most |∂Q_L|, and Lemma 5.4 give the error C r_0^d t / L_K ≤ exp(123 d C_5 K^{d−1} − c_* K^d/(2d)). Finally, log D ≤ 5^d log(2d+1) exp(c_* K^d/2) and log M_K ≥ exp(c_* K^d), so q_m → ∞. The dipole normalization is right: U_a = −a·∇Ḡ = c_d a·x/|x|^d with c_d = Γ(d/2)/(2π^{d/2} ā) in all d ≥ 2.

#### Issues

1. Lemma 3.1, Step 2, final cube (line 151). MINOR. If step r is a series step, the closure must have length 480β_r, because the entry stubs of that cube belong to step r − 2. The text says 480β_r − 4. With that value my computation gives R_eff ≠ R_0, the identity r_1 r_2 = R_5^2 fails, and the stem modulus is about 10^8 instead of n. Fix: replace 476, 2396 and 480β_r − 4 by 480, 2400 and 480β_r. Base 296 and the detour room exceeding 3500 still suffice, as the script checks. The slip was in the source.
2. Introduction, line 15. MINOR. BCD did not prove the result for polynomial growth. Their Theorem 1.2 assumes u(x) = O(|x|), and for quadratic growth they prove only a weaker statement. Fix: write "of linear growth". This error was also in the source, and both earlier audits missed it.
3. Lemma 5.2 overview, line 256. MINOR. The Green's functions are BCD (2.7) and (2.8) in the local source. Equation (2.10) there is a tail bound, and (2.11) lies inside a proof. Fix: correct the locators against the published version.
4. Lemma 3.1, Step 2, lines 138–151. MINOR, introduced by the rewrite. The source defined a "folded path" with teeth spaced 3 apart. The rewrite deleted that definition and uses "vertical comb", "comb detours", "loops" and "comb rung" without definition. Fix: define a comb once, as a path along a segment with teeth of chosen depths in a stated rectangle, of length equal to the base plus twice the sum of the depths.
5. Introduction, item 4, line 41. MINOR, introduced by the rewrite. "Non-bridge edge" means an edge that is not a cut-edge. In this paper "bridge" names W_n. Fix: write "an edge whose removal leaves C_∞ connected".
6. Lemma 3.1 part 1 and Proposition 3.1. MINOR. The symbol Λ_{Q_K} is never defined. Fix: say that in both configurations the open edges of Q_K that meet ∂Q_K form a two-terminal network at A_K and C_K of resistance R_0.
7. Sections 4 and 5, d = 2. MINOR. The paper asserts without proof that limits of differences of Dirichlet Green's functions exist and equal the gradients of the BCD Green's function normalized by G(y,y) = 0. Fix: one sentence. The bound 0 ≤ G_R(y,y) − G_R(x,y) ≤ R_eff(x,y) gives subsequential limits, and the Liouville theorem for sublinear harmonic functions identifies them.
8. Proposition 3.1, line 177. MINOR. The set U(ω) uses h(z + C_K) − h(z + A_K), which is undefined when these vertices are off C_∞. Fix: add the condition z + A_K, z + C_K ∈ C_∞ to the definition.
9. Lemma 3.1 routing, line 155. MINOR. The case split omits the case where A_K and C_K lie on opposite faces, which is trivial. Fix: state it.
10. Notation. MINOR. K_m denotes both the scales of Section 2 and the cones of Lemma 5.3. M denotes M_K, ⌊K/4⌋ and the terminals M_1 and M_2. C denotes C_K, cubes and constants. Fix: rename the cones and the side length.
11. Citations. MINOR. I could not check Huang (2015, Theorem 1.1) or Grimmett (1999, Theorem 8.18) against a local copy, and the folder of references holds neither. Lemma 5.4 is introduced with "we recall" but has no source. Fix: check the locators, and credit Lemma 5.4 or state that it is new.

#### Earlier issues

Fixed: the d ≥ 3 dipole expansion is now derived from BCD Proposition 2.6, with correct sign and normalization in all d ≥ 2. The d = 2 layout is explicit and verified, apart from issue 1. Proposition 4.1 covers the annulus with well-connected subcubes avoiding Q_K°, and cites Proposition 2.3. The martingale has predictable weights, the conditioning is on F_J and {I_R = J}, and every translate of Γ_K with configuration η or W_n is marked, with all cosets handled. The constants are fixed: X_0 ≥ 10^{10}, θ_0 = (32d)^{−1} and c_6 = c_d/(4(2√d)^d). The statement of Huang (2015) is now exact, and the alternative with bound 50 is gone. The uncountable union and the centered radius L_* are fixed. The overloaded symbols b_1, R_0, c_1, Φ and M_0 are renamed. The bound |Q_{⌊L/2⌋}| ≥ L^d was already correct.

Remaining: Λ is still undefined (audit 1, issue 4).

#### Consistency

At p = 1, E_1(Q_K) and W_n have probability zero, so S_K is empty. Then Proposition 4.1 and Lemma 5.3 fail, L_* = ∞, Proposition 5.1 fails, θ is undefined and the toggle factor p/(1 − p) is infinite. When every e_1-edge is open, x_1 is integer harmonic. The edges of ∂_in Q_K across the two faces normal to e_1 cannot be closed, so the argument fails at the same places. Finite energy (BCD Lemma 2.1), used for ω_out and ω^e, also fails there.

#### What is proved

Let d ≥ 2 and p ∈ (p_c(d), 1), with i.i.d. Bernoulli bond percolation and unit conductances. Then almost surely every integer-valued harmonic function on C_∞ is constant, with no growth assumption. This solves BCD Problem 1.4. Moreover, almost surely, for every r, if Q_r contains an open edge of C_∞ with D_eΦ ≠ 0, then |T(Q_r, Q_R)| → ∞. The proof relies on BCD Lemma 2.1, Propositions 2.3, 2.6 and 2.8 and Theorem 2.5, on Huang (2015), and on the exponential decay of the radius of finite clusters. The issues above are all MINOR.

AUDIT: CLEAN

### Audit of the claimed solution of Problem C: arithmetic part

Audited file: frozen copy of an earlier version of the paper, sha256 prefix 6f88deec518a8a28. Auditor: a fresh Claude subagent with emphasis on Sections 2 and 3, 2026-11-27; the audit file was saved at 09:36. The report follows as returned. Scripts are in the session scratchpad, a scratch folder that is not posted.

Verdicts

- Deduction of Theorem 1.1 from Propositions 3.1, 4.1 and 5.1 (Section 2): CORRECT.
- Lemma 3.1: CORRECT WITH MINOR FIXES.
- Lemma 3.2: CORRECT WITH MINOR FIXES.
- Proposition 3.1: CORRECT WITH MINOR FIXES.
- Lemma 4.1 and Proposition 4.1: CORRECT WITH MINOR FIXES.
- Lemmas 5.1 to 5.3 and Proposition 5.1: CORRECT WITH MINOR FIXES. Lemma 5.4 is CORRECT.
- Theorem 1.1, parts 1 and 2: CORRECT WITH MINOR FIXES.

Section 2: order of choices

The choices come in this order: e0, then N0 and epsilon, then K, then the deterministic pair (A_K, C_K) and the path P_0, then omega, then S_*, D and R_fin. Proposition 3.1 holds almost surely for each K, and the union over K is countable. Because L_* is monotone in L, the bound L_* <= 2L_K gives spanning on Q_{2L_K}. Cramer's rule on an invertible minor gives an exact integer identity on V. Hadamard's inequality gives log D <= 5^d log(2d+1) exp(c_* K^d/2). Pairing the identity with h removes the Laplacian rows, so q_K = M_K/gcd(M_K, D) divides D_{e0}h. Up to a null set, the bad event lies inside {L_* > 2L_K} for every K. Hence D_{e0}h = 0 for every integer harmonic h and every edge, almost surely.

Lemma 3.1: computer check

I used exact rational arithmetic (two scripts).
1. With R_5 = 480 and stems of lengths 7 and 11, I tested 39 values of n in D_5 between 1000 and 65537. In each case R_eff = s_1 + 480 + s_2 exactly and phi(M_1) = a_1/n.
2. The admissible integer stem currents are exactly nZ, which is stronger than the claimed n | 480 I.
3. Five fully expanded unit-resistor graphs (R_5 = 120, up to 4105 vertices) give the same results.
4. Every n in [2, 30000] lies in D_5.

Lemma 3.2: the citation

Huang (arXiv:1310.3772; GAFA 25 (2015)) proved that a density-one set of integers are denominators of reduced fractions with all partial quotients at most 5. This is exactly what Lemma 3.2 uses. The primes q in (X^{3/4}, X] need not lie in D_5; they need only divide some element of D_5 ∩ [1, X]. Mertens's theorem then gives at least 0.24 X^{3/4} such primes. The condition n >= 1000 holds automatically, since n >= q. Bourgain and Kontorovich (2014) proved density one with bound 50. I did not check the theorem numbers.

Proposition 3.1: how the double exponential arises

1. Swapped pairs. Fix eta in E_1(Q_K), a prime q, and one W_n with q | n. The pair (eta, W_n) is swapped on the cubes of (2K+1)Z^d and of each coset. Conditional on the configuration outside the I_R-cubes, the cube types are i.i.d. Bernoulli(theta).
2. Why equal resistance suffices. Both cubes are sealed two-ports that meet the outside only at A_K and C_K. The response of each is the single conductance 1/R_0, so both become the same virtual edge.
3. The count. The space M_0 has dimension at most |∂Q_R|. Each W_n-cube whose constraint is not yet implied lowers this dimension by one. An adapted Chernoff bound then limits the number of times A_t = 1 to O(|∂Q_R|/theta). A cavity with a mod-q witness forces A_t = 1, so such cavities have density zero.
4. Toy check (a script). On a grid box with a fraction 0.1 to 0.3 of W-edges, every eta-edge at depth 4 or more is forced mod q.
5. The double exponential. A cube in configuration eta forces nothing by itself. Divisibility by q at z is imposed by W_n-cubes elsewhere, which have density P(W_n) > 0. M_K is a product of about X_K^{3/4} primes, one gadget each. Divisibility holds for all these primes at once because the intersection of almost sure events over q, eta and the cosets is finite; R_* is the maximum over q. Hadamard's inequality forces R_* >= c(log M_K)^{1/d}, which is about exp(c_* K^d/d) and exceeds 2L_K. D comes from Q_{2L_K}, while divisibility holds only beyond R_fin, so there is no conflict.

Consistency with known models

On Z^d (p = 1), and on the model with every e_1-edge open, E_1(Q_K) has probability zero, because sealing must close all of ∂_in Q_K. Hence S_K is empty and Proposition 4.1 fails. Then L_* is infinite and Proposition 5.1 fails. Proposition 3.1 holds vacuously.

Issues

1. Lemma 3.1, Step 1. MINOR. The symbol b_1 is both a digit and the denominator in a_1/b_1. Fix: rename.
2. Lemma 3.1, Step 2. MINOR. For d = 2, the hub coordinates and the routing of arms and stems are not shown to be planar-consistent. Fix: give an explicit d = 2 layout with the cyclic order A'', M_1, C'', M_2 around the hub and both stems on the outer face. This is fixable, since K_4 minus an edge is planar.
3. Lemma 3.2. MINOR. The theorem numbers for Huang and for Bourgain–Kontorovich are unverified. The alternative with alphabet bound 50 changes R_5 and the macro-cube geometry. Fix: verify the numbers, and drop or redo the alternative.
4. Proposition 3.1. MINOR. The conditioning sigma-field should be defined through the events {I_R = J}. The adapted Chernoff bound needs a stopping-time (Freedman) form; its constants check out. The symbols M_0 and Lambda each carry two meanings.
5. Theorem 1.1, part 1. MINOR. The event that some h has 1 <= |D_{e0}h| <= N0 is an uncountable union. Fix: bound it by its inclusion in {L_* > 2L_K}.
6. Theorem 1.1, part 2. MINOR. Proposition 5.1 is proved only for e0 = {0, e_1}. Fix: use the containment Q_L(x) ⊂ Q_{L+r} for the other edges of Q_r. The "sharp" remark is supported by one example only and should be weakened.
7. Proposition 4.1. MINOR. Well-connectedness of Q_{4K} in omega does not give omega_out-paths that avoid Q_K°, so the bound R_eff^{omega_out} <= (8K+1)^d needs an annulus version of Pisztora's estimates. The BCD locator is Proposition 2.3, not 2.2.
8. Lemma 5.2. MINOR. BCD proved Proposition 5.8 only for d = 2; the case d >= 3 is asserted in their Remark 5.10, which the report cites as "Remark 2". Fix: derive the case d >= 3 from BCD Proposition 2.6, which holds for all d >= 2. The constant offset between the two d = 2 normalizations of the Green function does not affect gradients.
9. Throughout. MINOR. Several symbols are reused: R_0 for both the length of P_0 and the sublinearity radius, c_1 in two meanings, and Φ(y) for both the Cramer coefficients and the corrected plane.

What is proved

Sections 2 and 3 prove two things.
1. For each large K, almost surely, M_K divides D_{z+e_*}h at every active cavity z, for every integer harmonic h on a large enough box. Here log M_K >= exp(c_* K^d).
2. If L_* <= 2L_K, then D_{e0}h is divisible by an integer of size at least exp(exp(c_* K^d) - C exp(c_* K^d/2)).

Proposition 5.1 is proved by a sound edge toggle and truncated-trace count. Together with these two results and the fixes above, it gives Theorem 1.1: almost surely every integer-valued harmonic function on the supercritical cluster is constant, for d >= 2 and p in (p_c, 1). I found no fatal or serious gap. My confidence is high for Sections 2 and 3 and moderately high for Sections 4 and 5. Lemmas 5.1 to 5.3 still deserve an independent line-by-line check.

AUDIT: ISSUES

### Audit of the claimed solution of Problem C: quantitative part

Audited file: frozen copy of an earlier version of the paper, sha256 prefix 6f88deec518a8a28. Auditor: a fresh Claude subagent with emphasis on Sections 2, 4 and 5, 2026-11-27; the audit file was saved at 09:34. The report follows as returned.

Summary. I found no fatal or serious error in Sections 2, 4 and 5. The quantitative part closes for every d ≥ 2 and p in (p_c, 1), with no hidden condition on the constants. The issues below are minor: citation locators and normalizations, two constants, and notation. The verdict on Theorem 1.1 depends on Section 3. I checked its logic but did not verify the geometric embedding in Step 2 of Lemma 3.1 line by line.

Verdicts

- Lemma 4.1: CORRECT. The summation by parts over E_del, the identity giving the energy of ψ, and the count of 2d(2K−1)^{d−1} sealed edges all check.
- Proposition 4.1: CORRECT WITH MINOR FIXES. The cavity event constrains 2d(2K−1)^{d−1} boundary edges and at most (2d+1)R_0 = O(dK) edges at P_0, so it costs exp(−C K^{d−1}) for every d ≥ 2; for d = 2 the path and the surface are both of order K. The Sherman–Morrison step gives D_{e*}Φ = I_0 exactly, and the exterior event is independent of the cavity event.
- Lemma 5.1: CORRECT.
- Lemma 5.2: CORRECT WITH MINOR FIXES (issues 1 and 2).
- Lemma 5.3: CORRECT WITH MINOR FIXES (issue 3). The good cavities in the chosen cone number at least exp(−C_5 K^{d−1}) r_0^d / 4, and the edges where the two-scale bound fails number at most exp(−2C_5 K^{d−1}) r_0^d, so a good cavity carries dipole current at least M(K)^{−1}.
- Lemma 5.4: CORRECT.
- Proposition 5.1: CORRECT WITH MINOR FIXES (issue 6). The toggle gives P(Ω_0) ≤ |E(Q_{R_0})| p(1−p)^{−1} max_j P(F̂_j(0)). The vectors built from u_x + w_{x,e_j} all lie in one space W_L of dimension at most |∂Q_L|, so Lemma 5.4 bounds the density of sites where F̂_j and G_dip both hold by C r_0^d t / L_K. The spanning statement is exactly the dual of what Section 2 needs.
- Section 2, deduction of Theorem 1.1: CORRECT.
- Proposition 3.1 and Lemma 3.2: CORRECT as to logic. Step 1 of Lemma 3.1: CORRECT; I verified the ladder resistances, the potential a_1/n at M_1 and the bridge resistance 480 in exact arithmetic for random digit strings. Step 2 of Lemma 3.1: not verified line by line. I found no obstruction, since unused edges are closed and only vertex-disjoint lattice paths of prescribed lengths are needed.
- Theorem 1.1: CORRECT WITH MINOR FIXES, conditional on Step 2 of Lemma 3.1.

The final comparison

By Proposition 3.1, every cavity in S_K forces all primes of P_X at once, so the deduction needs no count of cavities per prime. Proposition 3.1 is a random dimension count. Conditionally on the exterior, each cavity site of Λ_K carries either the path or a bridge, independently, with probability θ of a bridge. Both give the same virtual network. Each active bridge lowers by one the F_q-dimension of the lattice of integer harmonic functions on the virtual graph, which is at most |∂Q_R|. Hence the active sites have density zero. I found this argument correct.

Recomputed exponents, with X = exp(c_5 K^d) and c_5 = 200^{−d}/4:
- The set P_X has at least 0.24 X^{3/4} primes. The prime count used, at least 0.25X, is 0.260X at X = 10^7 and tends to (log 4/3)X.
- The modulus satisfies log M_K ≥ 0.18 X^{3/4} log X ≥ exp(c_* K^d), with c_* = c_5/2.
- Hadamard gives log D ≤ (4L_K+1)^d log(2d+1) ≤ 5^d log(2d+1) exp(c_* K^d / 2).
- Hence q_K ≥ M_K/D ≥ exp(exp(c_* K^d) − C_0 exp(c_* K^d / 2)), which tends to infinity.
- The cavity density enters only Proposition 5.1, whose error is at most C_d exp(123 d C_5 K^{d−1} − c_* K^d / (2d)) with C_5 = 5dC_2. It tends to zero once K is large in terms of (d, p).

The homogenization inputs are used at scale R_1 = exp(4C_2 K^{d−1}) with stretched-exponential failure probability, or through random scales that are almost surely finite and independent of K. No estimate is needed conditionally on a rare cavity event: Lemma 5.1 makes the approximation error K^{2d} R_1^{−3/2} smaller than the cavity probability exp(−C_2 K^{d−1}).

Consistency

At p = 1 the cavity event and the bridges need closed edges. So S_K is empty, θ is undefined, Proposition 4.1 fails, and the factor p/(1−p) in Proposition 5.1 is infinite. If every e_1-edge is open, then x_1 is integer harmonic. The two faces of Q_K normal to e_1 cannot be sealed, so the cavity event has probability zero and Propositions 3.1 and 4.1 fail. The proof uses p < 1 in exactly these three places, which agrees with the audited fact.

Issues

1. Lemma 5.2, citation of BCD Proposition 5.8. MINOR. BCD state it for d = 2 with the Dario–Gu normalization g(y, y) = 0. Under that normalization the dipole tends to K(e_j) − K(0), not to 0. For d ≥ 3 BCD give only Remark 5.10, without proof; the report calls it "Remark 2 of Section 5". Under L G = δ the leading term also has the opposite sign: the dipole is close to −a·∇Ḡ. Fix: state the adapted expansion for the dipole that tends to zero, with leading term −U_a. Assessment: harmless. Lemmas 5.2 and 5.3 use only gradients and absolute values, and any error rate |x|^{1−d−γ} with γ > 0 suffices.
2. Lemma 5.2, random scale. MINOR. The condition X_0 ≥ 100 does not place B_{2ρr_0}(y_m) inside Q_{3r_0} \ Q_{r_0/2}; this needs r_0^{1/10} > 4. Fix: require X_0 ≥ 4^{11}. Assessment: immediate.
3. Lemma 5.3, angular constant. MINOR. Points of a cap of radius θ_0 lie within 2θ_0 of the maximizer, so the margin is c_d/8, not c_d/4. Fix: c_6 := c_d / (8(2√d)^d). Assessment: immediate.
4. Proposition 4.1, connectivity. MINOR. The well-connectedness proposition (BCD Proposition 2.3, cited as 2.2) concerns cubes. It does not directly give connections inside the annulus Q_{4K} \ Q_K°, nor that ∂_mid Q_K meets V(G_1). Fix: cover the annulus by well-connected subcubes of side at most 0.4K. Assessment: standard. Downstream, any bound R_eff ≤ exp(C K^{d−1}) would suffice.
5. Notation. MINOR. The symbol R_0 denotes both the length of P_0 and the sublinearity radius in Proposition 5.1; c_1, M_0 and η also each carry two meanings. Fix: rename.
6. Section 2, Theorem 1.1 part 2 and Proposition 5.1. MINOR. The union over all edges e_0 needs the spanning radius with boxes centered at e_0. This follows from stationarity but is not stated. In Proposition 5.1 the bound |Q_{L/2}| ≥ L^d should read (L − 1)^d. Fix: state both. Assessment: immediate.

What is proved

Granting the geometric embedding in Step 2 of Lemma 3.1, the report proves Theorem 1.1 as stated. Let d ≥ 2 and p in (p_c(d), 1), with unit conductances. Then almost surely every integer-valued harmonic function on C_∞ is constant, with no growth assumption. Moreover, the fixed-radius torsion diverges whenever Q_r contains a cluster edge e with D_eΦ ≠ 0. This resolves Problem 1.4 of Bou-Rabee, Cooperman and Dario (2025). Before anyone relies on the claim, Step 2 of Lemma 3.1 should get an independent line-by-line audit.

AUDIT: ISSUES

## Third part: two later audits, the passages on this theorem only

Both are of 2 December 2026 and cover many other results; only what concerns this theorem is copied.

From the audit of results: “Reviewed” refers to the identified AI referee or supervisor and the indicated version. The historical reports do not constitute a human referee assessment.

#### Integer rigidity

**Problem 1.4.** Fix $d\ge2$ and $p_c(d)<p<1$. On one probability-one event every integer-valued harmonic function on the unit-conductance infinite cluster is constant, without a growth assumption. The additional finite-box result concerns a fixed inner box containing an open edge where the vector of harmonic coordinates $\Phi$ has a nonzero drop. The index of the integer trace group in its saturation tends to infinity with the outer radius. An edge in a pocket attached at one vertex can instead have zero drop for every harmonic function. At $p=1$, $h(x)=x_1$ explains the strict upper endpoint. Theorem 1.1 and §2

| Proof step checked | Finding |
|---|---|
| Transfer the current constraint | A prescribed network has the same two-terminal response as a unit path and forces $n\mid480I$ for its port current. The matching straight-path event costs $\exp(-O(K^{d-1}))$ because the unused interior is free. For a fixed large prime $q\mid n$, the rank and martingale argument transfers divisibility to translates of the path. Stationarity removes exceptional translates, then a finite intersection over primes works for each $K$. Manuscript, §3 |
| Count the primes | Huang's result gives density one for **integer denominators** with partial quotients at most five. An integer up to $X$ has at most one prime factor above $X^{3/4}$. The reciprocal-prime sum yields at least $0.25X$ multiples before removing at most $0.01X$ inadmissible denominators. Each surviving prime accounts for at most $X^{1/4}$ integers, giving a lower bound of $0.24X^{3/4}$ distinct primes. A denominator may be composite. In the arXiv version the locator is Theorem 1.6 and Remark 1.7. [Huang, pp. 2–3](https://arxiv.org/pdf/1310.3772#page=3) |
| Bound the finite-cluster error | The manuscript cites Grimmett 8.18. Equation (8.20) there gives a polynomial prefactor times an exponential with rate $\sigma(p)$. Theorem **8.21** supplies strict positivity for $p>p_c$. Both together give the exponential bound used in §4. Grimmett, 2nd ed., p. 205 |
| Recover one edge drop | BCD Proposition 2.6 controls the Green gradient in every $d\ge2$ with error exponent $1-d-\tfrac12+\delta$. Taking $\delta=1/8$ gives $5/8-d$, sufficient for the weaker power used in the manuscript. Telescoping along the source-variable path uses differences and avoids the two-dimensional additive constant. With the resulting finite linear system, $M_K\mid D\,D_eh$ implies $M_K/\gcd(M_K,D)\mid D_eh$. The lower bound on $\log M_K$ grows faster than the upper bound on $\log\lvert D\rvert$, forcing the fixed integer drop to vanish. [BCD, Prop. 2.6](https://arxiv.org/pdf/2303.04736) · Manuscript, §§4–5 |

**Which version was checked.** The two original reviews concern the snapshot with SHA-256 prefix `6f88deec518a8a28`. The final review concerns the rewrite `b2cd868786069f05`. The reading copy hashes to `adea8edfb04382ff`, the corrected version identified in the supervisor's record. Its final series closure has length $480\beta_r$. The exact replay below distinguishes it from the older length $480\beta_r-4$. First review · Second review · Final review · Supervisor’s reconciliation

From the proof audit: The original unrestricted integer-rigidity theorem uses stationarity in a setting where it does apply.

| Result | Verdict and check |
|---|---|
| 1.1, unrestricted integer rigidity and growth of the trace index | **Supported by the current proof and earlier reviews.** For fixed $K$ and prime, the two network patterns induce a common exterior operator. Its integer kernel has rank at most the size of the outer boundary. The adaptively chosen independent switches can consume at most that many dimensions modulo the prime. Stationarity converts this bound to an individual-edge conclusion. In the dipole step the two-scale mean-square error costs $O(K^{2d+2}r_0^{-1/10})$ of the annulus. With $r_0\asymp e^{30C_5K^{d-1}}$ this is smaller than the available fraction $\tfrac14e^{-C_5K^{d-1}}$ of paths in the selected cone. The final determinant loss is smaller than the product of forced primes. This check uses the paper's network-embedding and homogenization inputs. Current proof, §§3–5 · Earlier checks and finite network replays |
