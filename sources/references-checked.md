# Cited places

| Key | Work consulted | URL / DOI | Read depth | Use |
|---|---|---|---|---|
| `cirtoaje2011` | Vasile Cîrtoaje and Alina Simona Baiesu (published as Vasile Cirtoaje and Alina Baiesu), *An extension of Jensen's discrete inequality to half convex functions*, *Journal of Inequalities and Applications* **2011**, article 101 (13 pp.). | https://doi.org/10.1186/1029-242X-2011-101 | full text (publisher Open Access PDF, pp. 1–13) | `half_convex_sum` in `GeneralizedJSDLowerBound/LeaveOneOut.lean` (used via `loo_univariate_normalized` and `gjs_loo_step` in `coord_ineq_all` and `gjs_ge_const_mul_avg_pairwise_js`) adapts the sufficiency direction of the right-convex / half-convex discrete Jensen reduction — specifically the equal-weight, equality-mean specialization (`n + 1` variables on `[0, M]` with `n ≥ 1`, `s = 1`, and `M ≥ (n + 1) / n`) of the WRCF-Theorem (Section 2, eqs. (16)–(18); proof method in Section 4 via Lemma 2.1) and the right-convex case of the HCF-Theorem (Section 1, eqs. (5)–(6)) and WHCF-Theorem (Section 2, eqs. (22)–(24)) — proved in Lean by a self-contained argument. |
| `kolchinsky2017` | Artemy Kolchinsky and Brendan D. Tracey, *Estimating Mixture Entropy with Pairwise Distances*, *Entropy* **19**(7) (2017), 361. | https://arxiv.org/abs/1706.02419v4 | full text (arXiv version 4) | Note C5 in `README.md` specializes the Bhattacharyya lower bound, equation (12), to one family of binary channels. No Lean theorem here states or uses it. |

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "cirtoaje2011",
      "place": "Section 1, HCF-Theorem, eqs. (5)–(6)",
      "opened": "https://doi.org/10.1186/1029-242X-2011-101",
      "edition": "Journal of Inequalities and Applications 2011, 2011:101, p. 2",
      "words": "HCF-Theorem. Let f(u) be a function defined on a real interval I and convex for u ≤ s or u ≥ s, where s ∈ I. The inequality f(x1) + f(x2) + · · · + f(xn) ≥ nf((x1 + x2 + · · · + xn)/n) (5) holds for all x1, x2, . . . , xn ∈ I satisfying x1 + x2 + ... + xn = ns if and only if f(x) + (n − 1)f(y) ≥ nf(s) (6) for all x, y ∈ I which satisfy x + (n - 1)y = ns."
    },
    {
      "key": "cirtoaje2011",
      "place": "Section 2, WRCF-Theorem, eqs. (16)–(18)",
      "opened": "https://doi.org/10.1186/1029-242X-2011-101",
      "edition": "Journal of Inequalities and Applications 2011, 2011:101, p. 3",
      "words": "WRCF-Theorem. Let f(u) be a function defined on a real interval I and convex for u ≥ s ∈ I, and let p1, p2, ..., pn be positive real numbers such that p = min{p1, p2, . . . , pn}, p1 + p2 + · · · + pn = 1. (16) The inequality p1 f(x1) + p2 f(x2) + · · · + pn f(xn) ≥ f(p1 x1 + p2 x2 + · · · + pn xn) (17) holds for all x1, x2, . . . , xn ∈ I satisfying p1x1 + p2x2 + ... + pnxn ≥ s if and only if pf(x) + (1 − p)f(y) ≥ f(s) (18) for all x, y ∈ I such that x ≤ s ≤ y and px + (1 - p)y = s."
    },
    {
      "key": "cirtoaje2011",
      "place": "Section 2, WHCF-Theorem, eqs. (22)–(24)",
      "opened": "https://doi.org/10.1186/1029-242X-2011-101",
      "edition": "Journal of Inequalities and Applications 2011, 2011:101, p. 3",
      "words": "WHCF-Theorem. Let f(u) be a function defined on a real interval I and convex for u ≤ s or u ≥ s, where s ∈ I, and let p1, p2, ..., pn be positive real numbers such that p = min{p1, p2, . . . , pn}, p1 + p2 + · · · + pn = 1. (22) The inequality p1 f(x1) + p2 f(x2) + · · · + pn f(xn) ≥ f(p1 x1 + p2 x2 + · · · + pn xn) (23) holds for all x1, x2, . . . , xn ∈ I satisfying p1x1 + p2x2 + ... + pnxn = s if and only if pf(x) + (1 − p)f(y) ≥ f(s) (24) for all x, y ∈ I such that px + (1 - p)y = s."
    },
    {
      "key": "cirtoaje2011",
      "place": "Section 4, Proof of WRCF-Theorem (using Lemma 2.1, eqs. (13)–(15))",
      "opened": "https://doi.org/10.1186/1029-242X-2011-101",
      "edition": "Journal of Inequalities and Applications 2011, 2011:101, pp. 2–3 and 5–7",
      "words": "4 Proof of WRCF-Theorem ... By Jensen’s inequality, we have ∑_{i=k+1}^n pi f(xi) ≥ (pk+1 + · · · + pn)f(z) = (1 − q)f(z) ... Let yi, i = 1, 2, ..., k, defined by pxi + (1 − p)yi = s. ... Summing all these inequalities multiplied by pi/p, respectively, we get ∑_{i=1}^k pi f(xi) + ((1−p)/p) ∑_{i=1}^k pi f(yi) ≥ (q/p)f(s). Therefore, to prove (36), it suffices to show that (q/p)f(s) + (1 − q)f(z) ≥ ((1−p)/p) ∑_{i=1}^k pi f(yi) + f(S). (37) ... (37) is a consequence of Lemma 2.1"
    },
    {
      "key": "kolchinsky2017",
      "place": "Section III.B, equation (12)",
      "opened": "https://arxiv.org/abs/1706.02419v4",
      "edition": "arXiv version 4 of 22 August 2018, pp. 4–5",
      "words": "Since any Chernoff α-divergence is a lower bound for the entropy, we write the particular case of Bhattacharyya-distance lower bound as H(X) ≥ ĤBD(X) := H(X|C) − ∑_i ci ln ∑_j cj e^{−BD(pi‖pj)}. (12)"
    }
  ]
}
```
