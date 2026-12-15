/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedJSDLowerBound.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralizedJSDLowerBound

open scoped BigOperators

/-- Normalization identity: at `m = 2`, generalized JSD equals pairwise JSD identically. -/
theorem it01_m2_identity (k : ℕ) (P : Fin 2 → Fin k → ℝ) :
    gjsDist P = avgPairJSDist P := by
  unfold gjsDist avgPairJSDist
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold gjsCoord avgPairJSCoord
  simp only [Fin.sum_univ_two, Nat.cast_ofNat]
  have h00 : (xlogx (P 0 y) + xlogx (P 0 y)) / 2 - xlogx ((P 0 y + P 0 y) / 2) = 0 := by
    have : (P 0 y + P 0 y) / 2 = P 0 y := by ring
    rw [this]; ring
  have h11 : (xlogx (P 1 y) + xlogx (P 1 y)) / 2 - xlogx ((P 1 y + P 1 y) / 2) = 0 := by
    have : (P 1 y + P 1 y) / 2 = P 1 y := by ring
    rw [this]; ring
  have h10 : P 1 y + P 0 y = P 0 y + P 1 y := add_comm _ _
  rw [h00, h11, h10]
  ring

private lemma xlogx_zero : xlogx 0 = 0 := by simp [xlogx]
private lemma xlogx_one : xlogx 1 = 0 := by simp [xlogx]

private lemma card_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.val ≠ 0).card = m - 1 := by
  have h0 : (Finset.univ.filter fun i : Fin m => i.val = 0) = {⟨0, by omega⟩} := by
    ext i
    simp [Fin.ext_iff]
  have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun i : Fin m => i.val = 0) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hadd
  rw [h0, Finset.card_singleton] at hadd
  have hrew : (Finset.univ.filter fun i : Fin m => ¬ i.val = 0) =
      Finset.univ.filter fun i : Fin m => i.val ≠ 0 := rfl
  rw [hrew] at hadd
  omega

/-- Exact coordinate boundary sharpness on `x = (0, 1, ..., 1)` for every `m ≥ 3`. -/
theorem it01_coord_sharp_universal (m : ℕ) (hm : 3 ≤ m) :
    let x : Fin m → ℝ := fun i => if i.val = 0 then 0 else 1
    gjsCoord m x = it01Const m * avgPairJSCoord m x ∧
      avgPairJSCoord m x = Real.log 2 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have hm1ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
  let x : Fin m → ℝ := fun i => if i.val = 0 then 0 else 1
  have hsum_x : (∑ i : Fin m, x i) = (m : ℝ) - 1 := by
    change (∑ i : Fin m, if i.val = 0 then (0 : ℝ) else 1) = (m : ℝ) - 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m => i.val = 0) (fun i => if i.val = 0 then (0 : ℝ) else 1)).symm
    rw [hsplit]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val = 0),
        if i.val = 0 then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0),
        if i.val = 0 then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0),
          (if i.val = 0 then (0 : ℝ) else 1) = 1 := fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_ne_zero m (by omega), nsmul_eq_mul,
        mul_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [h1, h2, zero_add]
  have hsum_xlogx : (∑ i : Fin m, xlogx (x i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [x]
    split_ifs
    · exact xlogx_zero
    · exact xlogx_one
  have hgjs : gjsCoord m x = ((m : ℝ) - 1) / (m : ℝ) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
    unfold gjsCoord
    rw [hsum_xlogx, hsum_x, zero_div, zero_sub]
    unfold xlogx
    rw [Real.log_div hm1ne hmne, Real.log_div hmne hm1ne]
    ring
  have hpair_term : ∀ i j : Fin m,
      ((xlogx (x i) + xlogx (x j)) / 2 - xlogx ((x i + x j) / 2)) =
        if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0) then Real.log 2 / 2 else 0 := by
    intro i j
    dsimp only [x]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj, xlogx_zero]
    · simp only [hi, hj, ↓reduceIte, ne_eq, not_false_eq_true, and_self, true_or,
        xlogx_zero, xlogx_one, zero_add, zero_div, zero_sub]
      unfold xlogx
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    · simp only [hi, hj, ↓reduceIte, ne_eq, not_false_eq_true, and_self, or_true,
        xlogx_zero, xlogx_one, add_zero, zero_div, zero_sub]
      unfold xlogx
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    · simp only [hi, hj, ↓reduceIte, xlogx_one, false_and, and_false, or_self]
      have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      rw [h1, xlogx_one]
      ring
  have hpair_sum : (∑ i : Fin m, ∑ j : Fin m,
      ((xlogx (x i) + xlogx (x j)) / 2 - xlogx ((x i + x j) / 2))) =
      ((m : ℝ) - 1) * Real.log 2 := by
    simp_rw [hpair_term]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m => i.val = 0)
      (fun i => ∑ j : Fin m, if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0)
        then Real.log 2 / 2 else 0)).symm
    rw [hsplit]
    have h0 : (Finset.univ.filter fun i : Fin m => i.val = 0) = {⟨0, by omega⟩} := by
      ext i; simp [Fin.ext_iff]
    have hA : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val = 0),
        ∑ j : Fin m, if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0)
          then Real.log 2 / 2 else 0) = ((m : ℝ) - 1) * (Real.log 2 / 2) := by
      rw [h0, Finset.sum_singleton]
      have hcon : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          (if (0 = 0 ∧ j.val ≠ 0) ∨ (0 ≠ 0 ∧ j.val = 0)
            then Real.log 2 / 2 else 0) = if j.val ≠ 0 then Real.log 2 / 2 else 0 := by
        intro j _; simp
      rw [Finset.sum_congr rfl hcon]
      rw [← Finset.sum_filter, Finset.sum_const, card_ne_zero m (by omega), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hB : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0),
        ∑ j : Fin m, if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0)
          then Real.log 2 / 2 else 0) = ((m : ℝ) - 1) * (Real.log 2 / 2) := by
      have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0),
          (∑ j : Fin m, if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0)
            then Real.log 2 / 2 else 0) = Real.log 2 / 2 := by
        intro i hi
        have hine : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
        have hcon : ∀ j : Fin m,
            (if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0)
              then Real.log 2 / 2 else 0) = if j.val = 0 then Real.log 2 / 2 else 0 := by
          intro j; simp [hine]
        simp_rw [hcon]
        rw [← Finset.sum_filter, h0, Finset.sum_singleton]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_ne_zero m (by omega), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hA, hB]
    ring
  have havg : avgPairJSCoord m x = Real.log 2 / (m : ℝ) := by
    unfold avgPairJSCoord
    rw [hpair_sum]
    field_simp
  refine ⟨?_, havg⟩
  rw [hgjs, havg]
  unfold it01Const
  field_simp

/-- Positive homogeneity of `gjsCoord` for positive scale factor `c > 0`. -/
private lemma gjsCoord_scale (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) (x : Fin m → ℝ) :
    gjsCoord m (fun i => c * x i) = c * gjsCoord m x := by
  unfold gjsCoord xlogx
  have hsum_scale : (∑ i : Fin m, c * x i) / (m : ℝ) = c * ((∑ i : Fin m, x i) / (m : ℝ)) := by
    rw [← Finset.mul_sum]; ring
  rw [hsum_scale]
  have hterm : ∀ i : Fin m, c * x i * Real.log (c * x i) =
      c * (x i * Real.log (x i)) + (c * Real.log c) * x i := by
    intro i
    by_cases hx : x i = 0
    · simp [hx]
    · rw [Real.log_mul (ne_of_gt hc) hx]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hbar : (∑ i : Fin m, x i) / (m : ℝ) = 0
  · have hbar0 : (∑ i : Fin m, x i) = 0 := by
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      exact (div_eq_zero_iff.mp hbar).resolve_right hmne
    simp only [hbar0, mul_zero, add_zero, zero_div, zero_mul, sub_zero]
    ring
  · rw [Real.log_mul (ne_of_gt hc) hbar]
    ring

/-- Positive homogeneity of `avgPairJSCoord` for positive scale factor `c > 0`. -/
private lemma avgPairJSCoord_scale (m : ℕ) (c : ℝ) (hc : 0 < c) (x : Fin m → ℝ) :
    avgPairJSCoord m (fun i => c * x i) = c * avgPairJSCoord m x := by
  unfold avgPairJSCoord
  have hpair : ∀ i j : Fin m,
      ((xlogx (c * x i) + xlogx (c * x j)) / 2 - xlogx ((c * x i + c * x j) / 2)) =
        c * ((xlogx (x i) + xlogx (x j)) / 2 - xlogx ((x i + x j) / 2)) := by
    intro i j
    unfold xlogx
    have hlin : (c * x i + c * x j) / 2 = c * ((x i + x j) / 2) := by ring
    rw [hlin]
    have hmul : ∀ u : ℝ, c * u * Real.log (c * u) = c * (u * Real.log u) + (c * Real.log c) * u := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_mul (ne_of_gt hc) hu]; ring
    rw [hmul (x i), hmul (x j), hmul ((x i + x j) / 2)]
    ring
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-- Elementary nonnegativity of pairwise `x log x` Jensen gap for `a, b > 0`. -/
private lemma pair_js_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (xlogx a + xlogx b) / 2 - xlogx ((a + b) / 2) := by
  unfold xlogx
  have hab : 0 < (a + b) / 2 := by linarith
  have h1 : Real.log ((a + b) / 2 / a) ≤ (a + b) / 2 / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hab ha)
  have h2 : Real.log ((a + b) / 2 / b) ≤ (a + b) / 2 / b - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hab hb)
  rw [Real.log_div (ne_of_gt hab) (ne_of_gt ha)] at h1
  rw [Real.log_div (ne_of_gt hab) (ne_of_gt hb)] at h2
  have ha1 : a * (Real.log ((a + b) / 2) - Real.log a) ≤ (b - a) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
    have hsimp : a * ((a + b) / 2 / a - 1) = (b - a) / 2 := by field_simp; ring
    linarith
  have hb1 : b * (Real.log ((a + b) / 2) - Real.log b) ≤ (a - b) / 2 := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hb)
    have hsimp : b * ((a + b) / 2 / b - 1) = (a - b) / 2 := by field_simp; ring
    linarith
  linarith

/-- Quadratic upper bound `gjsCoord m (1, 1 - ε, ..., 1 - ε) ≤ ε²` for `0 < ε ≤ 1/2`. -/
private lemma gjsCoord_near_one_le (m : ℕ) (hm : 3 ≤ m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    gjsCoord m (fun i : Fin m => if i.val = 0 then (1 : ℝ) else 1 - ε) ≤ ε ^ 2 := by
  let x : Fin m → ℝ := fun i => if i.val = 0 then (1 : ℝ) else 1 - ε
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hxpos : ∀ i : Fin m, 0 < x i := by
    intro i; dsimp only [x]; split_ifs <;> linarith
  have hsum_x : (∑ i : Fin m, x i) = (m : ℝ) - ((m : ℝ) - 1) * ε := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m => i.val = 0) x).symm
    rw [hsplit]
    have h0 : (Finset.univ.filter fun i : Fin m => i.val = 0) = {⟨0, by omega⟩} := by
      ext i; simp [Fin.ext_iff]
    have hA : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val = 0), x i) = 1 := by
      rw [h0, Finset.sum_singleton]; simp [x]
    have hB : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0), x i) =
        ((m : ℝ) - 1) * (1 - ε) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0), x i = 1 - ε :=
        fun i hi => by simp [x, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_ne_zero m (by omega), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hA, hB]; ring
  let xbar : ℝ := (∑ i : Fin m, x i) / (m : ℝ)
  have hxbar_ge : (1 : ℝ) / 2 ≤ xbar := by
    dsimp only [xbar]
    rw [hsum_x, le_div_iff₀ hm0]
    nlinarith
  have hxbar_pos : 0 < xbar := by linarith
  have hdiff : gjsCoord m x = (∑ i : Fin m, x i * Real.log (x i / xbar)) / (m : ℝ) := by
    unfold gjsCoord xlogx
    have hterm : ∀ i : Fin m, x i * Real.log (x i / xbar) =
        x i * Real.log (x i) - x i * Real.log xbar := by
      intro i
      rw [Real.log_div (ne_of_gt (hxpos i)) (ne_of_gt hxbar_pos)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [xbar]
    ring
  rw [hdiff]
  have hlog_ub : ∀ i : Fin m, x i * Real.log (x i / xbar) ≤ x i * (x i / xbar - 1) := by
    intro i
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hxpos i) hxbar_pos))
      (le_of_lt (hxpos i))
  have hsum_ub : (∑ i : Fin m, x i * Real.log (x i / xbar)) ≤
      ∑ i : Fin m, x i * (x i / xbar - 1) :=
    Finset.sum_le_sum fun i _ => hlog_ub i
  have hsum_x2 : (∑ i : Fin m, x i ^ 2) = 1 + ((m : ℝ) - 1) * (1 - ε) ^ 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m => i.val = 0) (fun i => x i ^ 2)).symm
    rw [hsplit]
    have h0 : (Finset.univ.filter fun i : Fin m => i.val = 0) = {⟨0, by omega⟩} := by
      ext i; simp [Fin.ext_iff]
    have hA : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val = 0), x i ^ 2) = 1 := by
      rw [h0, Finset.sum_singleton]; simp [x]
    have hB : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0), x i ^ 2) =
        ((m : ℝ) - 1) * (1 - ε) ^ 2 := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≠ 0), x i ^ 2 = (1 - ε) ^ 2 :=
        fun i hi => by simp [x, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_ne_zero m (by omega), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hA, hB]
  have hquad : (∑ i : Fin m, x i * (x i / xbar - 1)) / (m : ℝ) ≤ ε ^ 2 := by
    have hrew : (∑ i : Fin m, x i * (x i / xbar - 1)) =
        (∑ i : Fin m, x i ^ 2) / xbar - ∑ i : Fin m, x i := by
      have ht : ∀ i : Fin m, x i * (x i / xbar - 1) = x i ^ 2 / xbar - x i := fun i => by ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hrew, div_le_iff₀ hm0]
    have h1 : (∑ i : Fin m, x i ^ 2) / xbar - ∑ i : Fin m, x i =
        ((∑ i : Fin m, x i ^ 2) - (∑ i : Fin m, x i) * xbar) / xbar := by
      field_simp [ne_of_gt hxbar_pos]
    rw [h1, div_le_iff₀ hxbar_pos]
    have hvar : (∑ i : Fin m, x i ^ 2) - (∑ i : Fin m, x i) * xbar =
        ((m : ℝ) - 1) / (m : ℝ) * ε ^ 2 := by
      dsimp only [xbar]
      rw [hsum_x2, hsum_x]
      field_simp [ne_of_gt hm0]
      ring
    rw [hvar]
    have hcoeff : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm0]; linarith
    have hm_xbar : 1 ≤ (m : ℝ) * xbar := by nlinarith
    nlinarith [sq_nonneg ε]
  exact le_trans (div_le_div_of_nonneg_right hsum_ub (le_of_lt hm0)) hquad

/-- Universal distribution-level sharpness: for every `m ≥ 3` and every `C > it01Const m`,
there exists a binary probability channel `P : Fin m → Fin 2 → ℝ` with
`gjsDist P < C * avgPairJSDist P`. -/
theorem it01_dist_sharp_universal (m : ℕ) (hm : 3 ≤ m) (C : ℝ) (hC : it01Const m < C) :
    ∃ P : Fin m → Fin 2 → ℝ, IsProbChannel P ∧ gjsDist P < C * avgPairJSDist P := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < (C - it01Const m) * (Real.log 2 / (2 * (m : ℝ))) := by
    have h1 : 0 < C - it01Const m := by linarith
    have h2 : 0 < Real.log 2 / (2 * (m : ℝ)) := div_pos hlog2pos (by linarith)
    exact mul_pos h1 h2
  let ε : ℝ := min (1 / 2) ((C - it01Const m) * (Real.log 2 / (2 * (m : ℝ))))
  have hε0 : 0 < ε := lt_min (by norm_num) hgap
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεlt : ε < (C - it01Const m) * (Real.log 2 / (m : ℝ)) := by
    have hle : ε ≤ (C - it01Const m) * (Real.log 2 / (2 * (m : ℝ))) := min_le_right _ _
    have hlt : (C - it01Const m) * (Real.log 2 / (2 * (m : ℝ))) <
        (C - it01Const m) * (Real.log 2 / (m : ℝ)) := by
      have hC1 : 0 < C - it01Const m := by linarith
      have hdiv : Real.log 2 / (2 * (m : ℝ)) < Real.log 2 / (m : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith) hm0]; nlinarith
      exact mul_lt_mul_of_pos_left hdiv hC1
    linarith
  let P : Fin m → Fin 2 → ℝ := fun i y =>
    if y.val = 0 then (if i.val = 0 then 1 else 1 - ε)
    else (if i.val = 0 then 0 else ε)
  refine ⟨P, ?_, ?_⟩
  · constructor
    · intro i y
      dsimp only [P]
      split_ifs <;> linarith
    · intro i
      simp only [Fin.sum_univ_two, P, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      split_ifs <;> ring
  · have hcoord := it01_coord_sharp_universal m hm
    have hgjs_eq : gjsDist P =
        gjsCoord m (fun i : Fin m => if i.val = 0 then (1 : ℝ) else 1 - ε) +
          gjsCoord m (fun i : Fin m => ε * (if i.val = 0 then (0 : ℝ) else 1)) := by
      unfold gjsDist
      simp only [Fin.sum_univ_two, P, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      congr 1
      refine congrArg (gjsCoord m) (funext fun i => ?_)
      split_ifs <;> ring
    have havg_eq : avgPairJSDist P =
        avgPairJSCoord m (fun i : Fin m => if i.val = 0 then (1 : ℝ) else 1 - ε) +
          avgPairJSCoord m (fun i : Fin m => ε * (if i.val = 0 then (0 : ℝ) else 1)) := by
      unfold avgPairJSDist
      simp only [Fin.sum_univ_two, P, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      congr 1
      refine congrArg (avgPairJSCoord m) (funext fun i => ?_)
      split_ifs <;> ring
    rw [hgjs_eq, havg_eq, gjsCoord_scale m (by omega) ε hε0, avgPairJSCoord_scale m ε hε0]
    have h0_gjs : gjsCoord m (fun i : Fin m => if i.val = 0 then (1 : ℝ) else 1 - ε) ≤ ε ^ 2 :=
      gjsCoord_near_one_le m hm ε hε0 hεhalf
    have h0_avg : 0 ≤ avgPairJSCoord m (fun i : Fin m => if i.val = 0 then (1 : ℝ) else 1 - ε) := by
      unfold avgPairJSCoord
      apply div_nonneg
      · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        apply pair_js_nonneg <;> (dsimp only; split_ifs <;> linarith)
      · have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
    have hCpos : 0 < C := by
      have hcpos : 0 < it01Const m := by
        unfold it01Const
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
          have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hgt1 : (1 : ℝ) < (m : ℝ) / ((m : ℝ) - 1) := by
          rw [one_lt_div hm1]; linarith
        exact div_pos (mul_pos hm1 (Real.log_pos hgt1)) hlog2pos
      linarith
    rw [hcoord.1, hcoord.2]
    have hstrict : ε ^ 2 < (C - it01Const m) * (ε * (Real.log 2 / (m : ℝ))) := by
      have := mul_lt_mul_of_pos_left hεlt hε0
      nlinarith
    nlinarith [mul_nonneg (le_of_lt hCpos) h0_avg]

end GeneralizedJSDLowerBound
