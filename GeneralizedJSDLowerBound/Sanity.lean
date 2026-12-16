/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedJSDLowerBound
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralizedJSDLowerBound.Sanity

open GeneralizedJSDLowerBound

/-! ### Affirmative and negative definition tests (seven specification definitions) -/

theorem xlogx_pos : xlogx 2 = 2 * Real.log 2 := rfl

theorem xlogx_neg : xlogx 2 ≠ 0 :=
  mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos (by norm_num)))

theorem it01Const_pos : it01Const 2 = 1 := by
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold it01Const
  norm_num [hl]

theorem it01Const_neg : it01Const 2 ≠ 0 := by
  rw [it01Const_pos]
  norm_num

theorem avgPairJSCoord_pos :
    avgPairJSCoord 3 (fun i : Fin 3 => if i.val = 0 then (0 : ℝ) else 1) = Real.log 2 / 3 := by
  simpa using (it01_coord_sharp_universal 3 (by decide)).2

theorem avgPairJSCoord_neg :
    avgPairJSCoord 3 (fun i : Fin 3 => if i.val = 0 then (0 : ℝ) else 1) ≠ 0 := by
  rw [avgPairJSCoord_pos]
  exact div_ne_zero (ne_of_gt (Real.log_pos (by norm_num))) (by norm_num)

theorem gjsCoord_pos :
    gjsCoord 3 (fun i : Fin 3 => if i.val = 0 then (0 : ℝ) else 1) =
      it01Const 3 * (Real.log 2 / 3) := by
  have h := it01_coord_sharp_universal 3 (by decide)
  rw [h.1, h.2]
  norm_num

theorem gjsCoord_neg :
    gjsCoord 3 (fun i : Fin 3 => if i.val = 0 then (0 : ℝ) else 1) ≠ 0 := by
  rw [gjsCoord_pos]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc3 : 0 < it01Const 3 := by
    unfold it01Const
    have hgt : (1 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 1) := by norm_num
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hgt)) hl2
  exact mul_ne_zero (ne_of_gt hc3) (div_ne_zero (ne_of_gt hl2) (by norm_num))

def diagChannel2 : Fin 2 → Fin 2 → ℝ := fun i y => if i = y then 1 else 0

theorem isProbChannel_pos : IsProbChannel diagChannel2 := by
  constructor
  · intro i y; dsimp only [diagChannel2]; split_ifs <;> norm_num
  · intro i
    fin_cases i <;> simp [diagChannel2]

theorem isProbChannel_neg : ¬ IsProbChannel (fun (_ _ : Fin 2) => (0 : ℝ)) := by
  intro h
  have h0 := h.2 0
  simp at h0

theorem gjsDist_pos : gjsDist diagChannel2 = Real.log 2 := by
  unfold gjsDist gjsCoord xlogx diagChannel2
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, one_mul, Real.log_one, zero_mul, add_zero, zero_add, Nat.cast_ofNat]
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

theorem gjsDist_neg : gjsDist diagChannel2 ≠ 0 := by
  rw [gjsDist_pos]
  exact ne_of_gt (Real.log_pos (by norm_num))

theorem avgPairJSDist_pos : avgPairJSDist diagChannel2 = Real.log 2 := by
  rw [← it01_m2_identity 2 diagChannel2, gjsDist_pos]

theorem avgPairJSDist_neg : avgPairJSDist diagChannel2 ≠ 0 := by
  rw [avgPairJSDist_pos]
  exact ne_of_gt (Real.log_pos (by norm_num))

/-! ### Hypothesis-satisfiability witnesses for all 4 binder-bearing compared theorems -/

theorem gjs_ge_const_mul_avg_pairwise_js_nonvacuous :
    ∃ (m k : ℕ) (_ : 3 ≤ m) (P : Fin m → Fin k → ℝ) (_ : IsProbChannel P), True := by
  refine ⟨3, 1, by decide, fun _ _ => 1, ?_, trivial⟩
  exact ⟨fun _ _ => by norm_num, fun _ => by simp⟩

theorem it01_m2_identity_nonvacuous :
    ∃ (k : ℕ) (_ : Fin 2 → Fin k → ℝ), True :=
  ⟨2, diagChannel2, trivial⟩

theorem it01_coord_sharp_universal_nonvacuous :
    ∃ (m : ℕ) (_ : 3 ≤ m), True :=
  ⟨3, by decide, trivial⟩

theorem it01_dist_sharp_universal_nonvacuous :
    ∃ (m : ℕ) (_ : 3 ≤ m) (C : ℝ) (_ : it01Const m < C), True :=
  ⟨3, by decide, it01Const 3 + 1, by linarith, trivial⟩

end GeneralizedJSDLowerBound.Sanity
