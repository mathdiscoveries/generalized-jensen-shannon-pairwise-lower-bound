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

end GeneralizedJSDLowerBound
