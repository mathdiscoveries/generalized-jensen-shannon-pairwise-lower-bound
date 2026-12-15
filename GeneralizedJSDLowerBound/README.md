# `GeneralizedJSDLowerBound`: Pure-Kernel Lean 4 Formalization (Sharp Lower Bound Comparing Generalized and Average Pairwise Jensen–Shannon Divergence)

This library is a standalone, pure-kernel Lean 4 (`v4.35.0`) formalization for `generalized-jensen-shannon-pairwise-lower-bound`, packaged with a standalone Palomar Comparator specification (`Challenge.lean`, `Solution.lean`, `comparator.json`) and kernel-checked definition and hypothesis-satisfiability tests (`GeneralizedJSDLowerBound/Sanity.lean`). `Challenge.lean` intentionally holds the `4` Palomar Comparator specification `sorry` placeholders (`4/4` total compared claims, `8` `.lean` files total), while `Solution.lean` and all audited implementation modules compile under default kernel limits, depend solely on Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option maxHeartbeats`, `set_option maxRecDepth`, or `native_decide`.

**Coverage Summary:** **`4` of `4` (`100%`)** main results and **`4` of `4` (`100%`)** abstract claims (**`4` of `4` [`100%`] total compared claims**) are proved `exact` unconditionally in pure Lean 4 kernel:
- Main sharp lower bound `it01Const m * avgPairJSDist P ≤ gjsDist P` for every integer `m ≥ 3`, finite alphabet `Fin k`, and row-stochastic channel `P : Fin m → Fin k → ℝ` (`gjs_ge_const_mul_avg_pairwise_js`).
- Exact `m = 2` identity `gjsDist P = avgPairJSDist P` for every `k` and `P : Fin 2 → Fin k → ℝ` (`it01_m2_identity`).
- Universal coordinate sharpness at `(0, 1, ..., 1)` for every `m ≥ 3` (`it01_coord_sharp_universal`).
- Universal distribution-level sharpness on binary probability channels for every `m ≥ 3` and every `C > it01Const m` (`it01_dist_sharp_universal`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
