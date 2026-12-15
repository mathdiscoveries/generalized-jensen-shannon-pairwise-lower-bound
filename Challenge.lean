/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace GeneralizedJSDLowerBound

open scoped BigOperators

/-- Entropy kernel `φ(u) = u log u`, with `φ(0) = 0` automatically since `Real.log 0 = 0`. -/
noncomputable def xlogx (u : ℝ) : ℝ := u * Real.log u

/-- Coordinate contribution to Lin's generalized Jensen–Shannon divergence
(uniform-input mutual information) for `m` distributions. -/
noncomputable def gjsCoord (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  (∑ i, xlogx (x i)) / (m : ℝ) - xlogx ((∑ i, x i) / (m : ℝ))

/-- Coordinate contribution to the average pairwise Jensen–Shannon divergence across
all unordered pairs `{i, j}` (`m ≥ 2`). Diagonal `i = j` terms vanish identically. -/
noncomputable def avgPairJSCoord (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  (∑ i, ∑ j, ((xlogx (x i) + xlogx (x j)) / 2 - xlogx ((x i + x j) / 2))) /
    ((m : ℝ) * ((m : ℝ) - 1))

/-- Generalized Jensen–Shannon divergence `I_unif(P) = (1/m) ∑_i D_KL(P_i ‖ P̄)`
of `m` probability distributions on `Fin k`. -/
noncomputable def gjsDist {m k : ℕ} (P : Fin m → Fin k → ℝ) : ℝ :=
  ∑ y : Fin k, gjsCoord m (fun i => P i y)

/-- Average pairwise Jensen–Shannon divergence `(1 / C(m, 2)) ∑_{i < j} JS(P_i, P_j)`
of `m` probability distributions on `Fin k`. -/
noncomputable def avgPairJSDist {m k : ℕ} (P : Fin m → Fin k → ℝ) : ℝ :=
  ∑ y : Fin k, avgPairJSCoord m (fun i => P i y)

/-- Sharp constant `c_m = (m - 1) * log₂(m / (m - 1))`. -/
noncomputable def it01Const (m : ℕ) : ℝ :=
  ((m : ℝ) - 1) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) / Real.log 2

/-- Row-stochastic predicate: `m` probability distributions on `Fin k`. -/
def IsProbChannel {m k : ℕ} (P : Fin m → Fin k → ℝ) : Prop :=
  (∀ i y, 0 ≤ P i y) ∧ (∀ i, (∑ y, P i y) = 1)

/-- Sharp lower bound relating generalized and average pairwise Jensen–Shannon divergence:
for every `m ≥ 3`, finite alphabet `Fin k`, and row-stochastic channel `P : Fin m → Fin k → ℝ`,
`gjsDist P ≥ (m - 1) * log₂(m / (m - 1)) * avgPairJSDist P`. -/
theorem gjs_ge_const_mul_avg_pairwise_js (m k : ℕ) (hm : 3 ≤ m)
    (P : Fin m → Fin k → ℝ) (hP : IsProbChannel P) :
    it01Const m * avgPairJSDist P ≤ gjsDist P := by
  sorry

/-- Normalization identity: at `m = 2`, generalized JSD equals pairwise JSD identically. -/
theorem it01_m2_identity (k : ℕ) (P : Fin 2 → Fin k → ℝ) :
    gjsDist P = avgPairJSDist P := by
  sorry

/-- Exact coordinate boundary sharpness on `x = (0, 1, ..., 1)` for every `m ≥ 3`. -/
theorem it01_coord_sharp_universal (m : ℕ) (hm : 3 ≤ m) :
    let x : Fin m → ℝ := fun i => if i.val = 0 then 0 else 1
    gjsCoord m x = it01Const m * avgPairJSCoord m x ∧
      avgPairJSCoord m x = Real.log 2 / (m : ℝ) := by
  sorry

/-- Universal distribution-level sharpness: for every `m ≥ 3` and every `C > it01Const m`,
there exists a binary probability channel `P : Fin m → Fin 2 → ℝ` with
`gjsDist P < C * avgPairJSDist P`. -/
theorem it01_dist_sharp_universal (m : ℕ) (hm : 3 ≤ m) (C : ℝ) (hC : it01Const m < C) :
    ∃ P : Fin m → Fin 2 → ℝ, IsProbChannel P ∧ gjsDist P < C * avgPairJSDist P := by
  sorry

end GeneralizedJSDLowerBound
