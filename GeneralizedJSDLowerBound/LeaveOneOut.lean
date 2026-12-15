/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedJSDLowerBound.Defs
public import GeneralizedJSDLowerBound.Sharpness
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralizedJSDLowerBound

open scoped BigOperators

/-!
# Leave-One-Out Induction for the Sharp Generalized JSD Lower Bound

Proves `gjs_ge_const_mul_avg_pairwise_js`: for all `m ≥ 3` and every finite probability
channel `P : Fin m → Fin k → ℝ`,
`it01Const m * avgPairJSDist P ≤ gjsDist P`,
where `it01Const m = (m - 1) * log₂(m / (m - 1))`.
-/

private lemma it01_target_of_coord (m k : ℕ)
    (hcoord : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
      it01Const m * avgPairJSCoord m x ≤ gjsCoord m x)
    (P : Fin m → Fin k → ℝ) (hP : IsProbChannel P) :
    it01Const m * avgPairJSDist P ≤ gjsDist P := by
  unfold avgPairJSDist gjsDist
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hcoord (fun i => P i y) fun i => hP.1 i y

private lemma sum_succAbove_eq_sub' {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ i : Fin n, f (k.succAbove i) = (∑ i, f i) - f k := by
  rw [Fin.sum_univ_succAbove f k]; ring

private lemma gjs_loo_sum (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), gjsCoord n (fun i => x (k.succAbove i)) =
      ∑ i, xlogx (x i) - ∑ k, xlogx ((∑ i, x i - x k) / (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : ∀ k : Fin (n + 1),
      ∑ i : Fin n, xlogx (x (k.succAbove i)) = (∑ i, xlogx (x i)) - xlogx (x k) :=
    fun k => sum_succAbove_eq_sub' (fun i => xlogx (x i)) k
  have h2 : ∀ k : Fin (n + 1), ∑ i : Fin n, x (k.succAbove i) = (∑ i, x i) - x k :=
    fun k => sum_succAbove_eq_sub' x k
  unfold gjsCoord
  simp_rw [h1, h2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

private lemma avgPair_loo (n : ℕ) (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) :
    avgPairJSCoord (n + 1) x =
      (∑ k : Fin (n + 1), avgPairJSCoord n (fun i => x (k.succAbove i))) / ((n : ℝ) + 1) := by
  let F : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    (xlogx (x i) + xlogx (x j)) / 2 - xlogx ((x i + x j) / 2)
  have hdiag : ∀ i : Fin (n + 1), F i i = 0 := by
    intro i
    dsimp only [F]
    have h : (x i + x i) / 2 = x i := by ring
    rw [h]; ring
  have hinner : ∀ k : Fin (n + 1),
      (∑ a : Fin n, ∑ b : Fin n, F (k.succAbove a) (k.succAbove b)) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), F i j) -
          (∑ j : Fin (n + 1), F k j) - (∑ i : Fin (n + 1), F i k) := by
    intro k
    have hb : ∀ a : Fin n,
        (∑ b : Fin n, F (k.succAbove a) (k.succAbove b)) =
          (∑ j : Fin (n + 1), F (k.succAbove a) j) - F (k.succAbove a) k := by
      intro a
      have := Fin.sum_univ_succAbove (fun j => F (k.succAbove a) j) k
      linarith
    simp_rw [hb, Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succAbove (fun i => ∑ j : Fin (n + 1), F i j) k
    have h2 := Fin.sum_univ_succAbove (fun i => F i k) k
    have hkk := hdiag k
    linarith
  have hsum : (∑ k : Fin (n + 1), ∑ a : Fin n, ∑ b : Fin n,
      F (k.succAbove a) (k.succAbove b)) =
      ((n : ℝ) - 1) * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), F i j) := by
    simp_rw [hinner, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hswap : (∑ k : Fin (n + 1), ∑ i : Fin (n + 1), F i k) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), F i j := Finset.sum_comm
    rw [hswap]
    push_cast
    ring
  unfold avgPairJSCoord
  simp_rw [← Finset.sum_div]
  change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), F i j) /
      ((((n + 1 : ℕ) : ℝ)) * ((((n + 1 : ℕ) : ℝ)) - 1)) =
    ((∑ k : Fin (n + 1), ∑ a : Fin n, ∑ b : Fin n,
      F (k.succAbove a) (k.succAbove b)) / ((n : ℝ) * ((n : ℝ) - 1))) / ((n : ℝ) + 1)
  rw [hsum]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
  push_cast
  field_simp [h0, h1, h2]
  ring

private lemma it01Const_pos (n : ℕ) (hn : 2 ≤ n) : 0 < it01Const n := by
  unfold it01Const
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hgt1 : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [one_lt_div hn1]; linarith
  exact div_pos (mul_pos hn1 (Real.log_pos hgt1)) (Real.log_pos (by norm_num))

private lemma it01Const_succ_eq (n : ℕ) :
    it01Const (n + 1) = (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) / Real.log 2 := by
  unfold it01Const
  push_cast
  rw [show (n : ℝ) + 1 - 1 = n by ring]

private lemma log_concave_one (w y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) (hw0 : 0 < w) (hw1 : w < 1) :
    (1 - w) * Real.log y < Real.log (w + (1 - w) * y) := by
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1))
    (Set.mem_Ioi.2 hy) (Ne.symm hy1) hw0 (by linarith : (0 : ℝ) < 1 - w) (by ring)
  simpa [smul_eq_mul, Real.log_one] using h

private lemma loo_log_mono (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) <
      (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hy : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn0 hn1
  have hy1 : (n : ℝ) / ((n : ℝ) - 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (ne_of_gt hn1)]; linarith
  have h := log_concave_one (1 / (n : ℝ)) _ hy hy1 (by positivity)
    (by rw [div_lt_one hn0]; linarith)
  have harg : 1 / (n : ℝ) + (1 - 1 / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) =
      ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp; ring
  rw [harg] at h
  have hw : (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
  rw [hw] at h
  have h2 := mul_lt_mul_of_pos_left h hn0
  have e : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1))) =
      ((n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by field_simp
  linarith

private lemma it01Const_lt_succ (n : ℕ) (hn : 2 ≤ n) : it01Const n < it01Const (n + 1) := by
  rw [it01Const_succ_eq]
  unfold it01Const
  exact div_lt_div_of_pos_right (loo_log_mono n hn) (Real.log_pos (by norm_num))

private lemma loo_log_curv (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) / (n : ℝ)) <
      (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hy : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos hn1 hn0
  have hy1 : ((n : ℝ) - 1) / (n : ℝ) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (ne_of_gt hn0)]; linarith
  have h := log_concave_one (1 / ((n : ℝ) + 1)) _ hy hy1 (by positivity)
    (by rw [div_lt_one hp]; linarith)
  have harg : 1 / ((n : ℝ) + 1) + (1 - 1 / ((n : ℝ) + 1)) * (((n : ℝ) - 1) / (n : ℝ)) =
      (n : ℝ) / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [harg] at h
  have hw : (1 - 1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
  rw [hw] at h
  have hl0 : Real.log (((n : ℝ) - 1) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [← Real.log_inv, inv_div]
  have hl1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) = -Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hl0, hl1] at h
  have h2 := mul_lt_mul_of_pos_left h hp
  have e : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) *
      -Real.log ((n : ℝ) / ((n : ℝ) - 1))) = -((n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
    field_simp
  linarith

private lemma it01Const_succ_curv (n : ℕ) (hn : 2 ≤ n) :
    it01Const (n + 1) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) < it01Const n * (n : ℝ) ^ 2 := by
  rw [it01Const_succ_eq]
  unfold it01Const
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key := loo_log_curv n hn
  have hpos : 0 < ((n : ℝ) - 1) * (n : ℝ) / Real.log 2 := by
    apply div_pos _ hl2; nlinarith
  have e : (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) / Real.log 2 *
        (((n : ℝ) + 1) * ((n : ℝ) - 1)) -
      ((n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) / Real.log 2 * (n : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) / Real.log 2 *
        (((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
          (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
    ring
  have := mul_neg_of_pos_of_neg hpos (by linarith : ((n : ℝ) + 1) *
      Real.log (((n : ℝ) + 1) / (n : ℝ)) - (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) < 0)
  linarith

private lemma hasDerivAt_xlogx {u : ℝ} (hu : u ≠ 0) : HasDerivAt xlogx (Real.log u + 1) u := by
  have h := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu)
  have e : (id * Real.log) = xlogx := by funext y; rfl
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [id_eq, one_mul, mul_inv_cancel₀ hu]

private lemma loo_pair_zero (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (it01Const n - it01Const (n + 1)) * xlogx u +
      it01Const (n + 1) * xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) :
    f 0 + (n : ℝ) * f (((n : ℝ) + 1 - 0) / (n : ℝ)) = 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  set L0 := Real.log ((n : ℝ) / ((n : ℝ) - 1)) with hL0
  set L1 := Real.log (((n : ℝ) + 1) / (n : ℝ)) with hL1
  have hA : it01Const n = ((n : ℝ) - 1) * L0 / Real.log 2 := rfl
  have hB : it01Const (n + 1) = (n : ℝ) * L1 / Real.log 2 := it01Const_succ_eq n
  have harg : ((n : ℝ) + 1 - ((n : ℝ) + 1 - 0) / (n : ℝ)) / (n : ℝ) =
      (((n : ℝ) + 1) / (n : ℝ)) / ((n : ℝ) / ((n : ℝ) - 1)) := by
    field_simp; ring
  have hlog : Real.log ((((n : ℝ) + 1) / (n : ℝ)) / ((n : ℝ) / ((n : ℝ) - 1))) = L1 - L0 :=
    Real.log_div (by positivity) (by positivity)
  have hx1 : xlogx (((n : ℝ) + 1 - ((n : ℝ) + 1 - 0) / (n : ℝ)) / (n : ℝ)) =
      (((n : ℝ) + 1) / (n : ℝ)) / ((n : ℝ) / ((n : ℝ) - 1)) * (L1 - L0) := by
    unfold xlogx; rw [harg, hlog]
  have hxz : xlogx 0 = 0 := by simp [xlogx]
  rw [hf 0, hf (((n : ℝ) + 1 - 0) / (n : ℝ)), hxz, hx1]
  rw [show ((n : ℝ) + 1 - 0) / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) by rw [sub_zero]]
  have hx0' : xlogx (((n : ℝ) + 1) / (n : ℝ)) = ((n : ℝ) + 1) / (n : ℝ) * L1 := rfl
  rw [hx0', hA, hB]
  field_simp
  ring

private lemma loo_pair_deriv_one (n : ℕ) (hn : 1 ≤ n) (A B : ℝ) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) :
    HasDerivAt (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ))) 0 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hfe : f = fun u => (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ)) :=
    funext hf
  have hone : ((n : ℝ) + 1 - 1) / (n : ℝ) = 1 := by field_simp; ring
  have hr : ∀ a : ℝ, HasDerivAt (fun a : ℝ => ((n : ℝ) + 1 - a) / (n : ℝ)) (-1 / (n : ℝ)) a := by
    intro a
    have := ((hasDerivAt_const a ((n : ℝ) + 1)).sub (hasDerivAt_id a)).div_const (n : ℝ)
    simpa using this
  have hx1 : HasDerivAt xlogx 1 1 := by
    have := hasDerivAt_xlogx (u := 1) one_ne_zero
    simpa using this
  set D : ℝ := (A - B) * 1 + B * (1 * (-1 / (n : ℝ))) with hD
  have hf1 : HasDerivAt f D 1 := by
    rw [hfe]
    have hc : HasDerivAt (fun u => xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) (1 * (-1 / (n : ℝ))) 1 := by
      have h2 : HasDerivAt xlogx 1 (((n : ℝ) + 1 - 1) / (n : ℝ)) := by rw [hone]; exact hx1
      exact h2.comp 1 (hr 1)
    exact (hx1.const_mul (A - B)).add (hc.const_mul B)
  have hf1' : HasDerivAt f D (((n : ℝ) + 1 - 1) / (n : ℝ)) := by rw [hone]; exact hf1
  have hg := hf1.add ((hf1'.comp 1 (hr 1)).const_mul (n : ℝ))
  have hval : D + (n : ℝ) * (D * (-1 / (n : ℝ))) = 0 := by
    field_simp
    ring
  exact hg.congr_deriv hval

private lemma nonneg_of_concave_convex_split (g : ℝ → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcc : ConcaveOn ℝ (Set.Icc 0 t) g) (hcv : ConvexOn ℝ (Set.Icc t 1) g)
    (h0 : 0 ≤ g 0) (h1 : g 1 = 0) (hd : HasDerivAt g 0 1) :
    ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g a := by
  obtain ⟨ht0, ht1⟩ := ht
  have hright : ∀ a ∈ Set.Icc t 1, 0 ≤ g a := by
    intro a ha
    rcases eq_or_lt_of_le ha.2 with hEq | hlt
    · rw [hEq, h1]
    · have hs := hcv.slope_le_of_hasDerivWithinAt_Iio ha ⟨ht1, le_refl 1⟩ hlt
        hd.hasDerivWithinAt
      rw [slope_def_field, h1] at hs
      have hpos : 0 < 1 - a := by linarith
      rw [div_le_iff₀ hpos] at hs
      linarith
  intro a ha
  by_cases hat : t ≤ a
  · exact hright a ⟨hat, ha.2⟩
  · push Not at hat
    have hgt : 0 ≤ g t := hright t ⟨le_refl t, ht1⟩
    have hseg : a ∈ segment ℝ 0 t := by
      rw [segment_eq_Icc ht0]; exact ⟨ha.1, hat.le⟩
    have hm := hcc.min_le_of_mem_segment ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ hseg
    exact le_trans (le_min h0 hgt) hm

private lemma convexOn_Icc_one_chord {f : ℝ → ℝ} {M z y : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (1 : ℝ) M) f) (hz1 : 1 < z) (hzM : z ≤ M)
    (hy1 : 1 ≤ y) (hyz : y ≤ z) :
    f y ≤ f 1 + (y - 1) / (z - 1) * (f z - f 1) := by
  have hz : 0 < z - 1 := by linarith
  have ha : 0 ≤ (z - y) / (z - 1) := div_nonneg (by linarith) hz.le
  have hb : 0 ≤ (y - 1) / (z - 1) := div_nonneg (by linarith) hz.le
  have hab : (z - y) / (z - 1) + (y - 1) / (z - 1) = 1 := by
    field_simp; ring
  have h1M : (1 : ℝ) ∈ Set.Icc 1 M := ⟨le_refl _, by linarith⟩
  have hzM' : z ∈ Set.Icc 1 M := ⟨hz1.le, hzM⟩
  have h := hconv.2 h1M hzM' ha hb hab
  simp only [smul_eq_mul] at h
  have hy : (z - y) / (z - 1) * (1 : ℝ) + (y - 1) / (z - 1) * z = y := by
    field_simp; ring
  rw [hy] at h
  have e : (z - y) / (z - 1) = 1 - (y - 1) / (z - 1) := by linarith
  rw [e] at h
  calc f y ≤ (1 - (y - 1) / (z - 1)) * f 1 + (y - 1) / (z - 1) * f z := h
    _ = _ := by ring

private lemma half_convex_sum (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ) (M : ℝ)
    (hM : ((n : ℝ) + 1) / (n : ℝ) ≤ M)
    (hconv : ConvexOn ℝ (Set.Icc (1 : ℝ) M) f)
    (hpair : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ((n : ℝ) + 1) * f 1 ≤ f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ)))
    (u : Fin (n + 1) → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) M)
    (hs : ∑ i, u i = (n : ℝ) + 1) :
    ((n : ℝ) + 1) * f 1 ≤ ∑ i, f (u i) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set U := Finset.univ.filter (fun i : Fin (n + 1) => 1 ≤ u i) with hU
  set L := Finset.univ.filter (fun i : Fin (n + 1) => ¬ 1 ≤ u i) with hL
  have hsplit : ∀ g : Fin (n + 1) → ℝ, ∑ i, g i = ∑ i ∈ U, g i + ∑ i ∈ L, g i :=
    fun g => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcard : (U.card : ℝ) + (L.card : ℝ) = (n : ℝ) + 1 := by
    have := hsplit (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    push_cast at this
    linarith
  have hUmem : ∀ i ∈ U, u i ∈ Set.Icc (1 : ℝ) M :=
    fun i hi => ⟨(Finset.mem_filter.mp hi).2, (hu i).2⟩
  have hLlt : ∀ i ∈ L, u i < 1 := fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2
  set p : ℝ := (U.card : ℝ) with hp_def
  set SU : ℝ := ∑ i ∈ U, u i with hSU_def
  set SL : ℝ := ∑ i ∈ L, u i with hSL_def
  have hSUL : SU + SL = (n : ℝ) + 1 := by rw [← hs, hsplit u]
  have hSUge : p ≤ SU := by
    have : ∑ i ∈ U, (1 : ℝ) ≤ ∑ i ∈ U, u i := Finset.sum_le_sum fun i hi => (hUmem i hi).1
    simpa [p] using this
  have hSUle : SU ≤ p * M := by
    have : ∑ i ∈ U, u i ≤ ∑ i ∈ U, M := Finset.sum_le_sum fun i hi => (hUmem i hi).2
    simpa [p] using this
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos U.card with h | h
    · exfalso
      have hU0 : U = ∅ := Finset.card_eq_zero.mp h
      have hSU0 : SU = 0 := by simp [SU, hU0]
      have hp0 : p = 0 := by simp [p, h]
      have hLne : L.Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < (L.card : ℝ) := by
          have := hcard; rw [hp0] at this; linarith
        exact_mod_cast this
      have hlt : ∑ i ∈ L, u i < ∑ i ∈ L, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hLne fun i hi => hLlt i hi
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
      have := hcard; rw [hp0] at this
      linarith
    · simp only [p]; exact_mod_cast h
  set z : ℝ := SU / p with hz_def
  have hz1 : 1 ≤ z := by rw [hz_def, le_div_iff₀ hp]; linarith
  have hzM : z ≤ M := by rw [hz_def, div_le_iff₀ hp]; linarith
  have hjensen : p * f z ≤ ∑ i ∈ U, f (u i) := by
    have h := hconv.map_sum_le (t := U) (w := fun _ => 1 / p)
      (fun i _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, ← hp_def]; field_simp) hUmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    have e : 1 / p * SU = z := by rw [hz_def]; ring
    rw [e] at h
    calc p * f z ≤ p * (1 / p * ∑ i ∈ U, f (u i)) := by gcongr
      _ = ∑ i ∈ U, f (u i) := by field_simp
  rw [hsplit (fun i => f (u i))]
  by_cases hLne : L.Nonempty
  · set D : ℝ := (L.card : ℝ) - SL with hD_def
    have hDsum : ∑ i ∈ L, (1 - u i) = D := by
      rw [Finset.sum_sub_distrib]; simp [D, SL]
    have hDeq : D = SU - p := by rw [hD_def]; linarith
    have hDi : ∀ i ∈ L, 1 - u i ≤ D := by
      intro i hi
      rw [← hDsum]
      exact Finset.single_le_sum (f := fun j => 1 - u j)
        (fun j hj => by have := hLlt j hj; linarith) hi
    obtain ⟨i0, hi0⟩ := hLne
    have hDpos : 0 < D := lt_of_lt_of_le (by have := hLlt i0 hi0; linarith) (hDi i0 hi0)
    have hpn : p ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (L.card : ℝ) := by
        have := Finset.card_pos.mpr ⟨i0, hi0⟩; exact_mod_cast this
      linarith
    have hz1' : 1 < z := by rw [hz_def, lt_div_iff₀ hp]; linarith
    have hzD : z - 1 = D / p := by rw [hz_def, hDeq]; field_simp
    have hlow : ∀ i ∈ L, f 1 - (1 - u i) * (p / D) * (f z - f 1) ≤ f (u i) := by
      intro i hi
      have hui1 := hLlt i hi
      have hui0 := (hu i).1
      set y : ℝ := ((n : ℝ) + 1 - u i) / (n : ℝ) with hy_def
      have hy1' : y - 1 = (1 - u i) / (n : ℝ) := by rw [hy_def]; field_simp; ring
      have hy1 : 1 ≤ y := by
        have : 0 ≤ (1 - u i) / (n : ℝ) := div_nonneg (by linarith) hnpos.le
        linarith
      have hyz : y ≤ z := by
        have hd := hDi i hi
        rw [hy_def, hz_def, div_le_div_iff₀ hnpos hp]
        nlinarith
      have hch := convexOn_Icc_one_chord hconv hz1' hzM hy1 hyz
      have hpr := hpair (u i) ⟨hui0, hui1.le⟩
      have hcoef : (n : ℝ) * ((y - 1) / (z - 1)) = (1 - u i) * (p / D) := by
        rw [hy1', hzD]; field_simp
      have hn_fy := mul_le_mul_of_nonneg_left hch hnpos.le
      have key : (n : ℝ) * (f 1 + (y - 1) / (z - 1) * (f z - f 1)) =
          (n : ℝ) * f 1 + (1 - u i) * (p / D) * (f z - f 1) := by
        rw [← hcoef]; ring
      linarith
    have hLsum : (L.card : ℝ) * f 1 - p * (f z - f 1) ≤ ∑ i ∈ L, f (u i) := by
      have h := Finset.sum_le_sum hlow
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.sum_mul, hDsum] at h
      have e : D * (p / D) * (f z - f 1) = p * (f z - f 1) := by field_simp
      rw [e] at h
      exact h
    have e2 : ((n : ℝ) + 1) * f 1 = p * f 1 + (L.card : ℝ) * f 1 := by
      rw [← hcard]; ring
    linarith
  · have hL0 : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hLc : (L.card : ℝ) = 0 := by simp [hL0]
    have hSL0 : SL = 0 := by simp [SL, hL0]
    have hpn : p = (n : ℝ) + 1 := by linarith
    have hz : z = 1 := by rw [hz_def, hpn]; field_simp; linarith
    rw [hL0, Finset.sum_empty, add_zero]
    rw [hz, hpn] at hjensen
    exact hjensen

private lemma xlogx_mul_of_pos {t : ℝ} (ht : 0 < t) (v : ℝ) :
    xlogx (t * v) = t * xlogx v + v * xlogx t := by
  unfold xlogx
  by_cases hv : v = 0
  · simp [hv]
  · rw [Real.log_mul (ne_of_gt ht) hv]
    ring

private lemma loo_univariate_scale (n : ℕ) (hn : 2 ≤ n)
    (hnorm : ∀ u : Fin (n + 1) → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = (n : ℝ) + 1 →
      0 ≤ ∑ i, ((it01Const n - it01Const (n + 1)) * xlogx (u i) +
        it01Const (n + 1) * xlogx (((n : ℝ) + 1 - u i) / (n : ℝ))))
    (x : Fin (n + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ (it01Const n - it01Const (n + 1)) * ∑ i, xlogx (x i) +
      it01Const (n + 1) * ∑ k, xlogx ((∑ i, x i - x k) / (n : ℝ)) -
      it01Const n * ((n : ℝ) + 1) * xlogx ((∑ i, x i) / ((n : ℝ) + 1)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set S : ℝ := ∑ i, x i with hS_def
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have hx0 : ∀ i : Fin (n + 1), x i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hS0.symm
      exact fun i => h i (Finset.mem_univ i)
    simp [hx0, ← hS0, xlogx]
  · set t : ℝ := S / ((n : ℝ) + 1) with ht_def
    have ht : 0 < t := div_pos hSpos hmpos
    set u : Fin (n + 1) → ℝ := fun i => x i / t with hu_def
    have hu_nonneg : ∀ i, 0 ≤ u i := fun i => div_nonneg (hx i) ht.le
    have hu_sum : ∑ i, u i = (n : ℝ) + 1 := by
      simp only [hu_def, ← Finset.sum_div, ← hS_def, ht_def]
      field_simp [ne_of_gt hSpos, ne_of_gt hmpos]
    have hx_eq : ∀ i, x i = t * u i := fun i => by
      simp only [hu_def]
      field_simp [ne_of_gt ht]
    have hS_eq : S = t * ((n : ℝ) + 1) := by
      rw [ht_def]
      field_simp [ne_of_gt hmpos]
    have hsum1 : ∑ i, xlogx (x i) =
        t * (∑ i, xlogx (u i)) + ((n : ℝ) + 1) * xlogx t := by
      calc ∑ i, xlogx (x i)
          = ∑ i, (t * xlogx (u i) + u i * xlogx t) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hx_eq i, xlogx_mul_of_pos ht]
        _ = t * (∑ i, xlogx (u i)) + (∑ i, u i) * xlogx t := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = t * (∑ i, xlogx (u i)) + ((n : ℝ) + 1) * xlogx t := by rw [hu_sum]
    have hsum_loo_u : ∑ k : Fin (n + 1), (((n : ℝ) + 1 - u k) / (n : ℝ)) = (n : ℝ) + 1 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hu_sum]
      push_cast
      field_simp [ne_of_gt hnpos]
      ring
    have hsum2 : ∑ k, xlogx ((S - x k) / (n : ℝ)) =
        t * (∑ k, xlogx (((n : ℝ) + 1 - u k) / (n : ℝ))) + ((n : ℝ) + 1) * xlogx t := by
      calc ∑ k, xlogx ((S - x k) / (n : ℝ))
          = ∑ k, (t * xlogx (((n : ℝ) + 1 - u k) / (n : ℝ)) +
              (((n : ℝ) + 1 - u k) / (n : ℝ)) * xlogx t) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have harg : (S - x k) / (n : ℝ) = t * (((n : ℝ) + 1 - u k) / (n : ℝ)) := by
                rw [hS_eq, hx_eq k]
                ring
              rw [harg, xlogx_mul_of_pos ht]
        _ = t * (∑ k, xlogx (((n : ℝ) + 1 - u k) / (n : ℝ))) +
              (∑ k, (((n : ℝ) + 1 - u k) / (n : ℝ))) * xlogx t := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = t * (∑ k, xlogx (((n : ℝ) + 1 - u k) / (n : ℝ))) + ((n : ℝ) + 1) * xlogx t := by
              rw [hsum_loo_u]
    have hnorm_u := hnorm u hu_nonneg hu_sum
    have hsum_combine :
        (it01Const n - it01Const (n + 1)) * ∑ i, xlogx (x i) +
          it01Const (n + 1) * ∑ k, xlogx ((S - x k) / (n : ℝ)) -
          it01Const n * ((n : ℝ) + 1) * xlogx t =
        t * ∑ i, ((it01Const n - it01Const (n + 1)) * xlogx (u i) +
          it01Const (n + 1) * xlogx (((n : ℝ) + 1 - u i) / (n : ℝ))) := by
      rw [hsum1, hsum2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsum_combine]
    exact mul_nonneg ht.le hnorm_u

private noncomputable def looF1 (n : ℕ) (A B : ℝ) (u : ℝ) : ℝ :=
  (A - B) * (Real.log u + 1) - B / (n : ℝ) * (Real.log (((n : ℝ) + 1 - u) / (n : ℝ)) + 1)

private noncomputable def looF2 (n : ℕ) (A B : ℝ) (u : ℝ) : ℝ :=
  (A - B) / u + B / ((n : ℝ) * ((n : ℝ) + 1 - u))

private lemma loo_lin_hasDerivAt (n : ℕ) (a : ℝ) :
    HasDerivAt (fun u : ℝ => ((n : ℝ) + 1 - u) / (n : ℝ)) (-1 / (n : ℝ)) a := by
  simpa using ((hasDerivAt_id a).const_sub ((n : ℝ) + 1)).div_const (n : ℝ)

private lemma looF_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (A B : ℝ) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ)))
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < (n : ℝ) + 1) :
    HasDerivAt f (looF1 n A B u) u := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfeq : f = fun u => (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ)) :=
    funext hf
  have hy : ((n : ℝ) + 1 - u) / (n : ℝ) ≠ 0 := (div_pos (by linarith) hnpos).ne'
  have h1 := (hasDerivAt_xlogx hu0.ne').const_mul (A - B)
  have h2 := ((hasDerivAt_xlogx hy).comp u (loo_lin_hasDerivAt n u)).const_mul B
  rw [hfeq]
  refine (h1.add h2).congr_deriv ?_
  unfold looF1
  ring

private lemma looF1_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (A B : ℝ)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < (n : ℝ) + 1) :
    HasDerivAt (looF1 n A B) (looF2 n A B u) u := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy : ((n : ℝ) + 1 - u) / (n : ℝ) ≠ 0 := (div_pos (by linarith) hnpos).ne'
  have h1 := ((Real.hasDerivAt_log hu0.ne').add_const 1).const_mul (A - B)
  have h2 := (((Real.hasDerivAt_log hy).comp u (loo_lin_hasDerivAt n u)).add_const 1).const_mul
    (B / (n : ℝ))
  have hfeq : looF1 n A B = fun u => (A - B) * (Real.log u + 1) -
      B / (n : ℝ) * (Real.log (((n : ℝ) + 1 - u) / (n : ℝ)) + 1) := by
    funext v; rfl
  rw [hfeq]
  refine (h1.sub h2).congr_deriv ?_
  have hne : (n : ℝ) + 1 - u ≠ 0 := by linarith
  have hu : u ≠ 0 := hu0.ne'
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  unfold looF2
  field_simp
  ring

private lemma looF2_nonneg (n : ℕ) (hn : 2 ≤ n) (A B : ℝ) (hA : 0 < A) (hAB : A < B)
    (hcurv : B * (((n : ℝ) + 1) * ((n : ℝ) - 1)) ≤ A * (n : ℝ) ^ 2)
    (u : ℝ) (hu0 : 1 < u) (hu1 : u < (n : ℝ) + 1) :
    0 ≤ looF2 n A B u := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 < (n : ℝ) + 1 - u := by linarith
  have hu : u ≠ 0 := by positivity
  have hwne : (n : ℝ) + 1 - u ≠ 0 := hw.ne'
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have heq : looF2 n A B u =
      (B * u - (B - A) * (n : ℝ) * ((n : ℝ) + 1 - u)) / (u * ((n : ℝ) * ((n : ℝ) + 1 - u))) := by
    unfold looF2
    field_simp
    ring
  rw [heq]
  apply div_nonneg _ (by positivity)
  have hlin : B * u - (B - A) * (n : ℝ) * ((n : ℝ) + 1 - u) =
      (A * (n : ℝ) ^ 2 - B * (((n : ℝ) + 1) * ((n : ℝ) - 1))) +
        (u - 1) * (B + (B - A) * (n : ℝ)) := by ring
  rw [hlin]
  have : 0 ≤ (u - 1) * (B + (B - A) * (n : ℝ)) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

private lemma looF_continuous (n : ℕ) (A B : ℝ) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) :
    Continuous f := by
  have hfeq : f = fun u => (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ)) :=
    funext hf
  rw [hfeq]
  unfold xlogx
  exact (continuous_const.mul Real.continuous_mul_log).add
    (continuous_const.mul (Real.continuous_mul_log.comp
      (by fun_prop : Continuous fun u : ℝ => ((n : ℝ) + 1 - u) / (n : ℝ))))

private lemma looH_convexOn (n : ℕ) (hn : 2 ≤ n) (A B : ℝ) (hA : 0 < A) (hAB : A < B)
    (hcurv : B * (((n : ℝ) + 1) * ((n : ℝ) - 1)) ≤ A * (n : ℝ) ^ 2) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) :
    ConvexOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) + 1)) f := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (looF_continuous n A B f hf).continuousOn (f' := looF1 n A B) (f'' := looF2 n A B)
  · intro x hx
    rw [interior_Icc] at hx
    exact (looF_hasDerivAt n (by omega) A B f hf x (by linarith [hx.1]) hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (looF1_hasDerivAt n (by omega) A B x (by linarith [hx.1]) hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact looF2_nonneg n hn A B hA hAB hcurv x hx.1 hx.2

private lemma loo_pair_g2_eq (n : ℕ) (hn : 2 ≤ n) (A B a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    looF2 n A B a + looF2 n A B (((n : ℝ) + 1 - a) / (n : ℝ)) / (n : ℝ) =
      ((n : ℝ) + 1) * ((A - B) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) + a * A) /
        (a * ((n : ℝ) + 1 - a) * (((n : ℝ) + 1) * ((n : ℝ) - 1) + a)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ha0, ha1⟩ := ha
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have ha : a ≠ 0 := ha0.ne'
  have h1 : (n : ℝ) + 1 - a ≠ 0 := by linarith
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) - 1) + a ≠ 0 := by nlinarith
  have e1 : (n : ℝ) + 1 - ((n : ℝ) + 1 - a) / (n : ℝ) =
      (((n : ℝ) + 1) * ((n : ℝ) - 1) + a) / (n : ℝ) := by
    field_simp; ring
  have h2' : -1 + (n : ℝ) ^ 2 + a ≠ 0 := by nlinarith
  have h2'' : (n : ℝ) ^ 2 - 1 + a ≠ 0 := by nlinarith
  have h2n : ((n : ℝ) + 1) * ((n : ℝ) - 1) + a = (n : ℝ) ^ 2 - 1 + a := by ring
  unfold looF2
  rw [e1, h2n]
  field_simp
  ring

private lemma loo_pair_shape (n : ℕ) (hn : 2 ≤ n) (A B : ℝ) (hA : 0 < A) (hAB : A < B)
    (hcurv : B * (((n : ℝ) + 1) * ((n : ℝ) - 1)) < A * (n : ℝ) ^ 2) (f : ℝ → ℝ)
    (hf : ∀ u, f u = (A - B) * xlogx u + B * xlogx (((n : ℝ) + 1 - u) / (n : ℝ))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ConcaveOn ℝ (Set.Icc 0 t) (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ))) ∧
      ConvexOn ℝ (Set.Icc t 1) (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hyrange : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      0 < ((n : ℝ) + 1 - a) / (n : ℝ) ∧ ((n : ℝ) + 1 - a) / (n : ℝ) < (n : ℝ) + 1 := by
    intro a ha
    refine ⟨div_pos (by linarith [ha.2]) hnpos, ?_⟩
    rw [div_lt_iff₀ hnpos]
    nlinarith [ha.1]
  have hgd : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ)))
        (looF1 n A B a - looF1 n A B (((n : ℝ) + 1 - a) / (n : ℝ))) a := by
    intro a ha
    obtain ⟨hy0, hy1⟩ := hyrange a ha
    have h1 := looF_hasDerivAt n (by omega) A B f hf a ha.1 (by linarith [ha.2])
    have h2 := ((looF_hasDerivAt n (by omega) A B f hf _ hy0 hy1).comp a
      (loo_lin_hasDerivAt n a)).const_mul (n : ℝ)
    refine (h1.add h2).congr_deriv ?_
    field_simp
    ring
  have hgd2 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun a => looF1 n A B a - looF1 n A B (((n : ℝ) + 1 - a) / (n : ℝ)))
        (looF2 n A B a + looF2 n A B (((n : ℝ) + 1 - a) / (n : ℝ)) / (n : ℝ)) a := by
    intro a ha
    obtain ⟨hy0, hy1⟩ := hyrange a ha
    have h1 := looF1_hasDerivAt n (by omega) A B a ha.1 (by linarith [ha.2])
    have h2 := (looF1_hasDerivAt n (by omega) A B _ hy0 hy1).comp a (loo_lin_hasDerivAt n a)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  have hden : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      0 < a * ((n : ℝ) + 1 - a) * (((n : ℝ) + 1) * ((n : ℝ) - 1) + a) := by
    intro a ha
    have := ha.1; have := ha.2
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
  have hP : 0 < ((n : ℝ) + 1) * ((n : ℝ) - 1) := by nlinarith
  have ht0 : 0 ≤ (B - A) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / A :=
    div_nonneg (mul_nonneg (by linarith) hP.le) hA.le
  have ht1 : (B - A) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / A ≤ 1 := by
    rw [div_le_one hA]; nlinarith
  have hgcont : Continuous (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ))) := by
    have hc := looF_continuous n A B f hf
    exact hc.add (continuous_const.mul (hc.comp (by fun_prop)))
  refine ⟨(B - A) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / A, ⟨ht0, ht1⟩, ?_, ?_⟩
  · apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hgcont.continuousOn
      (f' := fun a => looF1 n A B a - looF1 n A B (((n : ℝ) + 1 - a) / (n : ℝ)))
      (f'' := fun a => looF2 n A B a + looF2 n A B (((n : ℝ) + 1 - a) / (n : ℝ)) / (n : ℝ))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd2 x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      show looF2 n A B x + looF2 n A B (((n : ℝ) + 1 - x) / (n : ℝ)) / (n : ℝ) ≤ 0
      rw [loo_pair_g2_eq n hn A B x hx']
      apply div_nonpos_of_nonpos_of_nonneg _ (hden x hx').le
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      have hxt : x * A < (B - A) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) := by
        have := hx.2; rw [lt_div_iff₀ hA] at this; linarith
      linarith
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hgcont.continuousOn
      (f' := fun a => looF1 n A B a - looF1 n A B (((n : ℝ) + 1 - a) / (n : ℝ)))
      (f'' := fun a => looF2 n A B a + looF2 n A B (((n : ℝ) + 1 - a) / (n : ℝ)) / (n : ℝ))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd2 x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      show 0 ≤ looF2 n A B x + looF2 n A B (((n : ℝ) + 1 - x) / (n : ℝ)) / (n : ℝ)
      rw [loo_pair_g2_eq n hn A B x hx']
      apply div_nonneg _ (hden x hx').le
      apply mul_nonneg (by linarith)
      have hxt : (B - A) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) < x * A := by
        have := hx.1; rw [div_lt_iff₀ hA] at this; linarith
      linarith

private lemma loo_univariate_normalized (n : ℕ) (hn : 2 ≤ n) (u : Fin (n + 1) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = (n : ℝ) + 1) :
    0 ≤ ∑ i, ((it01Const n - it01Const (n + 1)) * xlogx (u i) +
      it01Const (n + 1) * xlogx (((n : ℝ) + 1 - u i) / (n : ℝ))) := by
  have hA := it01Const_pos n hn
  have hAB := it01Const_lt_succ n hn
  have hcurv := it01Const_succ_curv n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let f : ℝ → ℝ := fun v => (it01Const n - it01Const (n + 1)) * xlogx v +
    it01Const (n + 1) * xlogx (((n : ℝ) + 1 - v) / (n : ℝ))
  have hf : ∀ v, f v = (it01Const n - it01Const (n + 1)) * xlogx v +
      it01Const (n + 1) * xlogx (((n : ℝ) + 1 - v) / (n : ℝ)) := fun v => rfl
  have hone : ((n : ℝ) + 1 - 1) / (n : ℝ) = 1 := by field_simp; ring
  have hf1 : f 1 = 0 := by
    rw [hf, hone]; simp [xlogx]
  have hconv := looH_convexOn n hn _ _ hA hAB hcurv.le f hf
  have hpair : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ((n : ℝ) + 1) * f 1 ≤ f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ)) := by
    obtain ⟨t, ht, hcc, hcv⟩ := loo_pair_shape n hn _ _ hA hAB hcurv f hf
    have h0 := loo_pair_zero n hn f hf
    have hd := loo_pair_deriv_one n (by omega) _ _ f hf
    have hg1 : f 1 + (n : ℝ) * f (((n : ℝ) + 1 - 1) / (n : ℝ)) = 0 := by
      rw [hone, hf1]; ring
    intro a ha
    have hg := nonneg_of_concave_convex_split
      (fun a => f a + (n : ℝ) * f (((n : ℝ) + 1 - a) / (n : ℝ))) t ht hcc hcv
      (le_of_eq h0.symm) hg1 hd a ha
    rw [hf1, mul_zero]
    exact hg
  have hu' : ∀ i, u i ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) := fun i =>
    ⟨hu i, hs ▸ Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)⟩
  have hM : ((n : ℝ) + 1) / (n : ℝ) ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ hnpos]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hfin := half_convex_sum n (by omega) f ((n : ℝ) + 1) hM hconv hpair u hu' hs
  rw [hf1, mul_zero] at hfin
  exact hfin

private lemma gjs_loo_step (n : ℕ) (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    it01Const (n + 1) * (∑ k : Fin (n + 1), gjsCoord n (fun i => x (k.succAbove i))) /
        ((n : ℝ) + 1) ≤ it01Const n * gjsCoord (n + 1) x := by
  have h := loo_univariate_scale n hn (loo_univariate_normalized n hn) x hx
  rw [gjs_loo_sum n (by omega) x]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  unfold gjsCoord
  push_cast
  have e : it01Const n * ((∑ i, xlogx (x i)) / ((n : ℝ) + 1) -
      xlogx ((∑ i, x i) / ((n : ℝ) + 1))) * ((n : ℝ) + 1) =
      it01Const n * ∑ i, xlogx (x i) -
        it01Const n * ((n : ℝ) + 1) * xlogx ((∑ i, x i) / ((n : ℝ) + 1)) := by
    field_simp
  rw [e]
  linear_combination h

private lemma coord_ineq_two (x : Fin 2 → ℝ) :
    it01Const 2 * avgPairJSCoord 2 x ≤ gjsCoord 2 x := by
  have h : gjsCoord 2 x = avgPairJSCoord 2 x := by
    have := it01_m2_identity 1 (fun i _ => x i)
    simpa [gjsDist, avgPairJSDist] using this
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hc : it01Const 2 = 1 := by
    unfold it01Const
    norm_num [hl]
  rw [hc, one_mul, h]

/-- Coordinatewise inequality for every `m ≥ 2` and every nonnegative vector `x : Fin m → ℝ`,
proved by leave-one-out induction. -/
theorem coord_ineq_all (m : ℕ) (hm : 2 ≤ m) :
    ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → it01Const m * avgPairJSCoord m x ≤ gjsCoord m x := by
  induction m, hm using Nat.le_induction with
  | base => exact fun x _ => coord_ineq_two x
  | succ n hn ih =>
    intro x hx
    have hc := it01Const_pos n hn
    have hc1 := it01Const_pos (n + 1) (by omega)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [avgPair_loo n hn x]
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        it01Const n * (it01Const (n + 1) * avgPairJSCoord n (fun i => x (k.succAbove i))) ≤
          it01Const (n + 1) * gjsCoord n (fun i => x (k.succAbove i)) := by
      intro k _
      have := ih (fun i => x (k.succAbove i)) (fun i => hx _)
      nlinarith
    have hsum := Finset.sum_le_sum hk
    simp only [← Finset.mul_sum] at hsum
    have h1 : it01Const n * (it01Const (n + 1) *
        ((∑ k : Fin (n + 1), avgPairJSCoord n (fun i => x (k.succAbove i))) / ((n : ℝ) + 1)))
          ≤ it01Const n * gjsCoord (n + 1) x := by
      calc _ = it01Const n * (it01Const (n + 1) *
            ∑ k : Fin (n + 1), avgPairJSCoord n (fun i => x (k.succAbove i))) /
              ((n : ℝ) + 1) := by ring
        _ ≤ it01Const (n + 1) *
            (∑ k : Fin (n + 1), gjsCoord n (fun i => x (k.succAbove i))) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hsum hpos.le
        _ ≤ _ := gjs_loo_step n hn x hx
    exact le_of_mul_le_mul_left h1 hc

/-- Sharp lower bound relating generalized and average pairwise Jensen–Shannon divergence:
for every `m ≥ 3`, finite alphabet `Fin k`, and row-stochastic channel `P : Fin m → Fin k → ℝ`,
`gjsDist P ≥ (m - 1) * log₂(m / (m - 1)) * avgPairJSDist P`. -/
theorem gjs_ge_const_mul_avg_pairwise_js (m k : ℕ) (hm : 3 ≤ m)
    (P : Fin m → Fin k → ℝ) (hP : IsProbChannel P) :
    it01Const m * avgPairJSDist P ≤ gjsDist P :=
  it01_target_of_coord m k (coord_ineq_all m (by omega)) P hP

end GeneralizedJSDLowerBound
