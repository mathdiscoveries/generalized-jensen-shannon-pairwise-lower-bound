# Sharp pairwise lower bound for generalized JSD

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/generalized-jensen-shannon-pairwise-lower-bound
- **Toolchain:** `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`)
- **Coverage:** **4 of 4 (100%)** compared theorems (**4 of 4** main results, **4 of 4** abstract claims), `12` axiom-audited declarations (`7` specification definitions, `4` compared theorems, and the core coordinatewise inequality `coord_ineq_all`) in `GeneralizedJSDLowerBound/Verify.lean`, `18` public kernel-checked tests and hypothesis-satisfiability witnesses in `GeneralizedJSDLowerBound/Sanity.lean`, `0` `sorry` outside `Challenge.lean`, `0` `native_decide`; the `12` declarations queried in `GeneralizedJSDLowerBound/Verify.lean` and every declaration their proof terms reference use only the standard Lean axioms `{propext, Classical.choice, Quot.sound}` (the four `sorry` placeholders in the statement-only `Challenge.lean` introduce `sorryAx` there and are not covered by this guarantee).
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Structure

- `Challenge.lean`: Standalone Palomar Comparator specification exposing `7` tactic-free public definitions (`xlogx`, `gjsCoord`, `avgPairJSCoord`, `gjsDist`, `avgPairJSDist`, `it01Const`, `IsProbChannel`) and `4` compared theorems (`gjs_ge_const_mul_avg_pairwise_js`, `it01_m2_identity`, `it01_coord_sharp_universal`, `it01_dist_sharp_universal`).
- `Solution.lean`: Re-exports `GeneralizedJSDLowerBound` with complete pure-kernel proofs matching `Challenge.lean` (`comparator.json`).
- `GeneralizedJSDLowerBound/Defs.lean`: Tactic-free public definitions matching `Challenge.lean` verbatim.
- `GeneralizedJSDLowerBound/Sharpness.lean`: Pure-kernel proofs of the `m = 2` identity (`it01_m2_identity`), universal coordinate sharpness at `(0, 1, ..., 1)` (`it01_coord_sharp_universal`), and universal distribution-level sharpness on binary channels (`it01_dist_sharp_universal`).
- `GeneralizedJSDLowerBound/LeaveOneOut.lean`: Pure-kernel leave-one-out induction proof of `coord_ineq_all` and the main theorem `gjs_ge_const_mul_avg_pairwise_js` (via leave-one-out pairwise averaging, 1-homogeneity separation, the half-convex-function principle on `[1, n + 1]`, an exact rational second-derivative single-sign-change identity on `(0, 1)`, and endpoint continuity closing the concave-then-convex split on `[0, 1]`).
- `GeneralizedJSDLowerBound/Sanity.lean`: Affirmative and negative tests for the seven specification definitions (`14` tests) plus `4` hypothesis-satisfiability witnesses covering all `4` compared theorems (`18` public sanity theorems total).
- `GeneralizedJSDLowerBound/Verify.lean`: `#print axioms` audit on the `12` explicitly queried declarations (`7` specification definitions, `4` compared theorems, and `coord_ineq_all`), verifying axioms for those declarations and every helper declaration referenced in their proof terms.

`GeneralizedJSDLowerBound/receipt.json` counts `12` declarations in the comparison of the specification with the library: the `4` compared theorems and `8` definitions, one more than the `7` public definitions. The eighth is `GeneralizedJSDLowerBound.avgPairJSCoord._proof_1`, a proof of `(1 + 1).AtLeastTwo` that Lean writes itself for a numeral `2` in the definition of `avgPairJSCoord`. The `12` axiom queries are a separate count: the `7` definitions, the `4` compared theorems and `coord_ineq_all`, which `Challenge.lean` does not state.

## Building Locally

```bash
lake build
lake env lean GeneralizedJSDLowerBound/Verify.lean
```

## Prior Work

Adapted work (full text read):

- **Vasile Cîrtoaje and Alina Simona Baiesu (2011),** *An extension of Jensen's discrete inequality to half convex functions*, J. Inequal. Appl. 2011, 101, DOI `10.1186/1029-242X-2011-101` — Adapted (`relationship: adapts` in `formalization.yaml`): `half_convex_sum` in `GeneralizedJSDLowerBound/LeaveOneOut.lean` (used via `loo_univariate_normalized` and `gjs_loo_step` in `coord_ineq_all` and `gjs_ge_const_mul_avg_pairwise_js`) adapts the sufficiency direction of the right-convex / half-convex discrete Jensen reduction — specifically the equal-weight, equality-mean specialization (`n + 1` variables on `[0, M]` with `n ≥ 1`, `s = 1`, and `M ≥ (n + 1) / n`) of the WRCF-Theorem (Section 2, eqs. (16)–(18); proof method in Section 4) and the right-convex case of the HCF-Theorem (Section 1, eqs. (5)–(6)) and WHCF-Theorem (Section 2, eqs. (22)–(24)) — proved in Lean by a self-contained argument (full text read; cited places recorded in `sources/references-checked.md`).
- **Jop Briët and Peter Harremoës (2009),** *Properties of Classical and Quantum Jensen–Shannon Divergence*, Phys. Rev. A 79, 052311, DOI `10.1103/PhysRevA.79.052311` (`arXiv:0806.4472`) — Isometric Hilbert-space embedding of $\sqrt{\mathrm{JS}}$ (Theorem 4; full text read in the arXiv version). Adapted (`relationship: adapts` in `formalization.yaml`): the companion preprint uses Theorem 4 to compare the average pairwise divergence with the mean Jensen–Shannon divergence to the mixture. The resulting edge ceiling, taken at `(0, 1, ..., 1)`, is the benchmark `r_edge_m*` that its computation script evaluates for `m = 3, 4, 5, 8, 16, 40, 100`. No Lean theorem here states or uses the embedding or the ceiling.
- **Artemy Kolchinsky and Brendan D. Tracey (2017),** *Estimating Mixture Entropy with Pairwise Distances*, Entropy 19(7), 361 (`arXiv:1706.02419`) — Bounds mixture entropy using log-sum-exp pairwise Chernoff alpha-divergence and KL divergence. Adapted (`relationship: adapts` in `formalization.yaml`): note C5 below specializes their Bhattacharyya lower bound, equation (12), to one family of binary channels and compares its slope with two others. No Lean theorem here states or uses equation (12), its specialization or these slopes.

Related background works (each entry says whether its text was read):

- **Jianhua Lin (1991),** *Divergence Measures Based on the Shannon Entropy*, IEEE Trans. Inform. Theory 37(1), 145–151, DOI `10.1109/18.61115` — Defines the weighted generalized Jensen–Shannon divergence (Section V, eq. (5.1)) and bounds the $m$-class Bayes error through it (Theorems 6 and 7) (full text read from a library copy).
- **Robin Sibson (1969),** *Information Radius*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 14, 149–160, DOI `10.1007/BF00537520` — Defines the information radius (Definition 2.1); at equal weights and order 1 its unique center is the mixture (Theorem 2.2) and $I_{\mathrm{unif}}(P)$ is $\ln 2$ times the radius $K_1$, with range bounds in Lemma 2.5 and Theorems 2.8 and 2.9 (full text read from a library copy; no pairwise comparison).
- **Darío García-García and Robert C. Williamson (2012),** *Divergences and Risks for Multiclass Experiments*, Proc. 25th COLT, JMLR W&CP 23, 28.1–28.20 (https://proceedings.mlr.press/v23/garcia12.html) — Multidistribution $f$-divergences linked to multiclass Bayes risks, with data processing and range bounds (Theorems 4 and 13; full text read; no constant comparison with average pairwise Jensen–Shannon divergence).
- **Frank Nielsen (2021),** *On a Variational Definition for the Jensen–Shannon Symmetrization of Distances Based on the Information Radius*, Entropy 23(4), 464, DOI `10.3390/e23040464` (`arXiv:2102.09728`) — Restates the information-radius variational form of Jensen–Shannon divergence (Section 2, Theorem 1 and Proposition 1; checked).
- **Frank Nielsen (2019),** *On the Jensen–Shannon Symmetrization of Distances Relying on Abstract Means*, Entropy 21(5), 485 (`arXiv:1904.04017`) — Contextual background on abstract-mean Jensen–Shannon symmetrizations (checked; unrelated to the sharp uniform pairwise lower bound).
- **Frank Nielsen (2020),** *On a Generalization of the Jensen–Shannon Divergence and the Jensen–Shannon Centroid*, Entropy 22(2), 221 (`arXiv:1912.00610`) — Contextual background on skew Jensen–Shannon centroids (checked; unrelated to the sharp uniform pairwise lower bound).
- **Zachary Robertson (2026),** *A Global Characterization of f-Divergences Yielding PSD Mutual-Information Matrices* (`arXiv:2601.08929`) — Contextual background on PSD mutual-information Gram matrices of f-divergences (checked).
- **David H. Wolpert (2004),** *Metrics for More Than Two Points at Once* (`arXiv:nlin/0404032`) — Multi-distribution Jensen–Shannon divergence (Section III, Example 11; checked).
- **Igal Sason and Sergio Verdú (2016),** *f-Divergence Inequalities*, IEEE Trans. Inform. Theory 62(11), 5973–6006, DOI `10.1109/TIT.2016.2603151` (`arXiv:1508.00335`) — Inequalities between $f$-divergences of one pair of distributions (checked).
- **James Melbourne, Saurav Talukdar, Shreyas Bhaban, Mokshay Madiman, and Murti V. Salapaka (2022),** *The Differential Entropy of Mixtures: New Bounds and Applications*, IEEE Trans. Inform. Theory, DOI `10.1109/TIT.2022.3140661` (`arXiv:1805.11257`) — Upper bound on entropy concavity deficit via total variation (Theorem I.1; checked).
- **Tomohiro Nishiyama and Igal Sason (2020),** *On Relations Between the Relative Entropy and $\chi^2$-Divergence, Generalizations and Applications*, Entropy 22(5), 563, DOI `10.3390/e22050563` (`arXiv:2004.11197`) — Upper bound on $m$-distribution entropy concavity deficit via pairwise relative entropies (Corollary 4; checked).
- Darij Grinberg, "Generalizations of Popoviciu's inequality" ([arXiv:0803.2958](https://arxiv.org/abs/0803.2958)) (full text read).
- Wojciech Roga, Mark Fannes, Karol Życzkowski, "Universal bounds for the Holevo quantity, coherent information and the Jensen-Shannon divergence" ([arXiv:1004.4782](https://arxiv.org/abs/1004.4782)) (full text read).
- Saad Ihsan Butt, Tahir Rasheed, Đilda Pečarić, Josip Pečarić, "Combinatorial extensions of Popoviciu’s inequality via Abel-Gontscharoff polynomial with applications in information theory" ([doi:10.21857/mzvkptqwg9](https://doi.org/10.21857/mzvkptqwg9)) (full text read).

## Corrections to the December 26, 2026 literature search

These notes correct five rows of the original search log of that date. The log itself is not part of this package.

- **C2.** The December 26 search used Nielsen (2021, C9, §2) for Sibson's information radius because the searchers could not open Sibson (1969). The full reading of Sibson came separately from the library copy recorded under PR-0058.
- **C3.** For $0<\alpha\le 2$, the proof of [Briët and Harremoës, Theorem 4](https://arxiv.org/pdf/0806.4472v4) gives an isometric embedding of $\sqrt{\mathrm{JD}_\alpha}$ in a real Hilbert space for classical laws on a finite alphabet. For $\sqrt{\mathrm{QJD}_\alpha}$ they cover qubits (Theorem 5) and pure states (Theorem 7). Mutually commuting states reduce to Theorem 4 by simultaneous diagonalization. These results do not cover arbitrary mixed states in all dimensions.
- **C5.** Give equal weights to $P_1=(1,0)$ and $P_i=(1-\varepsilon,\varepsilon)$ for $2\le i\le m$, with $m\ge 3$ and $0\le\varepsilon\le1$. Put $b=\sqrt{1-\varepsilon}$. Subtracting the conditional entropy in [Kolchinsky and Tracey, equation (12)](https://arxiv.org/pdf/1706.02419v4) gives the Bhattacharyya lower bound on mutual information in nats

  $$B(\varepsilon)=-\frac1m\left[\ln\frac{1+(m-1)b}{m}+(m-1)\ln\frac{m-1+b}{m}\right].$$

  Its right derivative $B'(0+)=(m-1)/m^2$ lies below the slope $(\ln 2)/m$ of the average pairwise JS at $m=3$ and above it for every $m\ge4$, since $2/3<\ln 2<3/4$. It stays strictly below the slope of $c_m$ times that average, $\frac{m-1}{m}\ln\frac{m}{m-1}$, since $\ln\frac{m}{m-1}>1/m$.
- **C11.** [Robertson, Theorem II.1](https://arxiv.org/pdf/2601.08929v3) assumes a finite convex $f:(0,\infty)\to\mathbb R$ with $f(1)=0$ and finite $f(0+)$. The matrix $(I_f(X_i;X_j))_{i,j}$ is positive semidefinite for every finite family of finite-alphabet random variables with finite matrix entries if and only if there exist $c\in\mathbb R$ and $a_k\ge0$ such that $f(t)+c(t-1)=\sum_{k=2}^{\infty}a_k(t-1)^k$ for every $t>0$. Adding the linear term leaves the divergence unchanged.
- **C12.** In [Sason and Verdú](https://arxiv.org/pdf/1508.00335v7), equation (146) belongs to §III. Equations (183)–(184) belong to §IV.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
