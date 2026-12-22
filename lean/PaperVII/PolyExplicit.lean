/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.PolyMain

/-!
# Theorem 1.1(2): the explicit bounds `2r − (3/4) r^{1/4}` and `2r − (4/5) r^{1/5}`

* `thr_mono`: if the thresholds hold at `u₀`, they hold at every `0 ≤ u ≤ u₀`.
* `thr_quarter : Thr (1/4) (3/256)` and `thr_fifth : Thr (1/5) (1/20)`. These are numeric checks: each root is
  compared through its 4th or 5th power.
* Base cases:
  - `(1/4, 3/4)`, `R₀ = 256`: the doubling bound `H58` with base cases `M(4) ≤ 6` (proved), `M(5) ≤ 7` (`Base5`),
    `M(8) ≤ 13` (`Base8`) and `M(12) ≤ 21` (proved from `Base5`).
  - `(1/5, 4/5)`, `R₀ = 32`: the doubling bound `H4` with the single base case `M(4) ≤ 6` (proved), so no named
    hypothesis is needed.
* `quarterBound : DefectBound K (3/4) (1/4)` from `Base5 K` and `Base8 K`, and `fifthBound : DefectBound K (4/5) (1/5)`
  with no named hypothesis. `Base5 K` and `Base8 K` are proved over every infinite field in `PaperIIIBase.lean`;
  `quarterBound_final` (`Final.lean`) is the form with no named hypothesis.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

lemma root_le_of_le_pow {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ n) :
    x ^ ((n : ℝ)⁻¹) ≤ y :=
  calc x ^ ((n : ℝ)⁻¹) ≤ (y ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow hx h (by positivity)
    _ = y := Real.pow_rpow_inv_natCast hy hn

lemma le_root_of_pow_le {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hy : 0 ≤ y) (h : y ^ n ≤ x) :
    y ≤ x ^ ((n : ℝ)⁻¹) :=
  calc y = (y ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hn).symm
    _ ≤ x ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

/-- The thresholds are monotone in `u`. -/
theorem thr_mono {α u₀ u : ℝ} (hα0 : 0 < α) (h : Thr α u₀) (hu0 : 0 ≤ u) (hu : u ≤ u₀) : Thr α u := by
  obtain ⟨T1, T2, T3, T4⟩ := h
  have hb0 : 0 ≤ (1 - u₀) / 2 := by linarith
  have hA : ((1 - u₀) / 2) ^ α ≤ ((1 - u) / 2) ^ α := Real.rpow_le_rpow hb0 (by linarith) hα0.le
  have hA1 : ((1 - u) / 2) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hα0.le
  have hγ0 : 0 ≤ 1 - ((1 - u) / 2) ^ α := by linarith
  have hη : (1 - ((1 - u) / 2) ^ α) ^ (1 / α) ≤ (1 - ((1 - u₀) / 2) ^ α) ^ (1 / α) :=
    Real.rpow_le_rpow hγ0 (by linarith) (by positivity)
  have hη0 : 0 ≤ (1 - ((1 - u₀) / 2) ^ α) ^ (1 / α) := Real.rpow_nonneg (by linarith) _
  have hη0' : 0 ≤ (1 - ((1 - u) / 2) ^ α) ^ (1 / α) := Real.rpow_nonneg hγ0 _
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hbase : 0 ≤ (1 / 4 - 3 / 4 * u₀) - (1 - ((1 - u₀) / 2) ^ α) ^ (1 / α) / 2 := by linarith
    have := Real.rpow_le_rpow hbase (show (1 / 4 - 3 / 4 * u₀) - (1 - ((1 - u₀) / 2) ^ α) ^ (1 / α) / 2 ≤
      (1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2 by linarith) hα0.le
    linarith
  · have h1 := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 / 4 - 3 / 4 * u₀ by linarith)
      (show 1 / 4 - 3 / 4 * u₀ ≤ 1 / 4 - 3 / 4 * u by linarith) hα0.le
    have h2 := Real.rpow_le_rpow (show (0 : ℝ) ≤ (1 / 4 - 3 / 4 * u₀) - u₀ by linarith)
      (show (1 / 4 - 3 / 4 * u₀) - u₀ ≤ (1 / 4 - 3 / 4 * u) - u by linarith) hα0.le
    linarith

lemma inv4 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
lemma inv5 : (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ := by norm_num

/-- Numeric check of the thresholds at `α = 1/4`, `u₀ = 3/256` (the value of `u` at `r = 256` for `c = 3/4`). -/
theorem thr_quarter : Thr (1 / 4) (3 / 256) := by
  unfold Thr
  have hA : (8384 / 10000 : ℝ) ≤ ((1 - 3 / 256) / 2) ^ (1 / 4 : ℝ) := by
    rw [inv4]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hA1 : ((1 - 3 / 256 : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  set γ := 1 - ((1 - 3 / 256 : ℝ) / 2) ^ (1 / 4 : ℝ) with hγ
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1616 / 10000 := by linarith
  have hη : γ ^ (1 / (1 / 4 : ℝ)) = γ ^ 4 := by
    rw [show (1 : ℝ) / (1 / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hη1 : γ ^ 4 ≤ (1616 / 10000) ^ 4 := pow_le_pow_left₀ hγ0 hγ1 4
  have hb : (7008 / 10000 : ℝ) ≤ (1 / 4 - 3 / 4 * (3 / 256)) ^ (1 / 4 : ℝ) := by
    rw [inv4]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hc : (6921 / 10000 : ℝ) ≤ ((1 / 4 - 3 / 4 * (3 / 256)) - 3 / 256) ^ (1 / 4 : ℝ) := by
    rw [inv4]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hd : (6 / 10 : ℝ) ≤ ((1 / 4 - 3 / 4 * (3 / 256)) - γ ^ (1 / (1 / 4 : ℝ)) / 2) ^ (1 / 4 : ℝ) := by
    rw [hη, inv4]
    refine le_root_of_pow_le (by norm_num) (by norm_num) ?_
    norm_num at hη1 ⊢
    linarith
  refine ⟨by norm_num, ?_, by linarith, by linarith⟩
  rw [hη]
  norm_num at hη1 ⊢
  linarith

/-- Numeric check of the thresholds at `α = 1/5`, `u₀ = 1/20` (the value of `u` at `r = 32` for `c = 4/5`). -/
theorem thr_fifth : Thr (1 / 5) (1 / 20) := by
  unfold Thr
  have hA : (8616 / 10000 : ℝ) ≤ ((1 - 1 / 20) / 2) ^ (1 / 5 : ℝ) := by
    rw [inv5]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hA1 : ((1 - 1 / 20 : ℝ) / 2) ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  set γ := 1 - ((1 - 1 / 20 : ℝ) / 2) ^ (1 / 5 : ℝ) with hγ
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1384 / 10000 := by linarith
  have hη : γ ^ (1 / (1 / 5 : ℝ)) = γ ^ 5 := by
    rw [show (1 : ℝ) / (1 / 5) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hη1 : γ ^ 5 ≤ (1384 / 10000) ^ 5 := pow_le_pow_left₀ hγ0 hγ1 5
  have hb : (7336 / 10000 : ℝ) ≤ (1 / 4 - 3 / 4 * (1 / 20)) ^ (1 / 5 : ℝ) := by
    rw [inv5]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hc : (695 / 1000 : ℝ) ≤ ((1 / 4 - 3 / 4 * (1 / 20)) - 1 / 20) ^ (1 / 5 : ℝ) := by
    rw [inv5]; exact le_root_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hd : (6 / 10 : ℝ) ≤ ((1 / 4 - 3 / 4 * (1 / 20)) - γ ^ (1 / (1 / 5 : ℝ)) / 2) ^ (1 / 5 : ℝ) := by
    rw [hη, inv5]
    refine le_root_of_pow_le (by norm_num) (by norm_num) ?_
    norm_num at hη1 ⊢
    linarith
  refine ⟨by norm_num, ?_, by linarith, by linarith⟩
  rw [hη]
  norm_num at hη1 ⊢
  linarith

/-- `u ≤ u₀` for `r ≥ R`, where `u r = c r^{1/n}`, `R = M^n` and `u₀ = c / M^{n−1}`. Stated for the two cases
used. -/
lemma u_le_quarter {r : ℕ} (hr : 256 < r) {u : ℝ} (hu : 3 / 4 * (r : ℝ) ^ (1 / 4 : ℝ) = u * r) :
    0 ≤ u ∧ u ≤ 3 / 256 := by
  set x := (r : ℝ) ^ (1 / 4 : ℝ) with hx
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hx4 : x ^ 4 = r := by rw [hx, inv4]; exact Real.rpow_inv_natCast_pow hr0.le (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hr0.le _
  have hx1 : 4 ≤ x := by
    rw [hx, inv4]; refine le_root_of_pow_le (by norm_num) (by norm_num) ?_
    have : (256 : ℝ) < r := by exact_mod_cast hr
    norm_num; linarith
  have hu0 : 0 ≤ u := by
    by_contra h; push Not at h
    have : u * (r : ℝ) < 0 := mul_neg_of_neg_of_pos h hr0
    linarith
  refine ⟨hu0, ?_⟩
  rw [← hx4] at hu
  by_contra h; push Not at h
  have h3 : (64 : ℝ) ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx1 3
    norm_num at this
    linarith
  have : 3 / 256 * x ^ 4 < u * x ^ 4 := by
    have : 0 < x ^ 4 := by positivity
    nlinarith
  nlinarith

lemma u_le_fifth {r : ℕ} (hr : 32 < r) {u : ℝ} (hu : 4 / 5 * (r : ℝ) ^ (1 / 5 : ℝ) = u * r) :
    0 ≤ u ∧ u ≤ 1 / 20 := by
  set x := (r : ℝ) ^ (1 / 5 : ℝ) with hx
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hx5 : x ^ 5 = r := by rw [hx, inv5]; exact Real.rpow_inv_natCast_pow hr0.le (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hr0.le _
  have hx1 : 2 ≤ x := by
    rw [hx, inv5]; refine le_root_of_pow_le (by norm_num) (by norm_num) ?_
    have : (32 : ℝ) < r := by exact_mod_cast hr
    norm_num; linarith
  have hu0 : 0 ≤ u := by
    by_contra h; push Not at h
    have : u * (r : ℝ) < 0 := mul_neg_of_neg_of_pos h hr0
    linarith
  refine ⟨hu0, ?_⟩
  rw [← hx5] at hu
  by_contra h; push Not at h
  have h3 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx1 4
    norm_num at this
    linarith
  have : 1 / 20 * x ^ 5 < u * x ^ 5 := by
    have : 0 < x ^ 5 := by positivity
    nlinarith
  nlinarith

/-- The doubling bound with base cases `M(4) ≤ 6`, `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21`:
`H58 = 0, 1, 3, 4, 6, 7, 10` on `0..6` and `2t − 3` from `7` on. -/
def H58 (t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 3 else if t = 3 then 4 else if t = 4 then 6 else
  if t = 5 then 7 else if t = 6 then 10 else 2 * t - 3

/-- The doubling bound with the single base case `M(4) ≤ 6`: `H4 = 0, 1, 3, 4` on `0..3` and `2t − 2` from `4`
on. -/
def H4 (t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 3 else if t = 3 then 4 else 2 * t - 2

lemma H58_mono : Monotone H58 := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold H58
  rcases Nat.lt_or_ge t 7 with h | h
  · interval_cases t <;> simp
  · simp only [show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
      show t ≠ 4 by omega, show t ≠ 5 by omega, show t ≠ 6 by omega, show t + 1 ≠ 0 by omega,
      show t + 1 ≠ 1 by omega, show t + 1 ≠ 2 by omega, show t + 1 ≠ 3 by omega, show t + 1 ≠ 4 by omega,
      show t + 1 ≠ 5 by omega, show t + 1 ≠ 6 by omega, ↓reduceIte]
    omega

lemma H4_mono : Monotone H4 := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold H4
  rcases Nat.lt_or_ge t 4 with h | h
  · interval_cases t <;> simp
  · simp only [show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
      show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega, show t + 1 ≠ 2 by omega, show t + 1 ≠ 3 by omega,
      ↓reduceIte]
    omega

lemma H58_rec (k : ℕ) (hk : 0 < k) (hB : k ∉ ({4, 5, 8, 12} : Finset ℕ)) : k + H58 (k / 2) ≤ H58 k := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  unfold H58
  rcases Nat.lt_or_ge k 16 with h | h
  · interval_cases k <;> simp_all
  · have h2 : 8 ≤ k / 2 := by omega
    simp only [show k / 2 ≠ 0 by omega, show k / 2 ≠ 1 by omega, show k / 2 ≠ 2 by omega,
      show k / 2 ≠ 3 by omega, show k / 2 ≠ 4 by omega, show k / 2 ≠ 5 by omega, show k / 2 ≠ 6 by omega,
      show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega,
      show k ≠ 5 by omega, show k ≠ 6 by omega, ↓reduceIte]
    omega

lemma H4_rec (k : ℕ) (hk : 0 < k) (hB : k ∉ ({4} : Finset ℕ)) : k + H4 (k / 2) ≤ H4 k := by
  simp only [Finset.mem_singleton] at hB
  unfold H4
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp_all
  · simp only [show k / 2 ≠ 0 by omega, show k / 2 ≠ 1 by omega, show k / 2 ≠ 2 by omega,
      show k / 2 ≠ 3 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, ↓reduceIte]
    omega

theorem ncrk_le_H58 [Infinite K] (h5 : Base5 K) (h8 : Base8 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H58 (crk L) := by
  refine ncrk_le_of_rec H58 {4, 5, 8, 12} H58_mono H58_rec (fun m n _ _ L hL => ?_) L
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with h | h | h | h
  · rw [h]; exact ncrk_le_six_of_crk_eq_four L h
  · rw [h]; exact h5 m n L h
  · rw [h]; exact h8 m n L h
  · rw [h]; have := ncrk_le_20_of_base5 h5 L h; unfold H58; simp; omega

theorem ncrk_le_H4 [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H4 (crk L) := by
  refine ncrk_le_of_rec H4 {4} H4_mono H4_rec (fun m n _ _ L hL => ?_) L
  simp only [Finset.mem_singleton] at hL
  rw [hL]; exact ncrk_le_six_of_crk_eq_four L hL

/-- `c t^{1/n} ≤ d` from `t ≤ (d/c)^n`. -/
lemma root_bound {n : ℕ} (hn : n ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {t : ℕ}
    (ht : (t : ℝ) ≤ (d / c) ^ n) : c * (t : ℝ) ^ ((n : ℝ)⁻¹) ≤ d := by
  have := root_le_of_le_pow hn (Nat.cast_nonneg t) (div_nonneg hd hc.le) ht
  have h2 := mul_le_mul_of_nonneg_left this hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at h2

lemma base_quarter (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 256) :
    (H58 t : ℝ) ≤ 2 * t - 3 / 4 * (t : ℝ) ^ (1 / 4 : ℝ) := by
  rw [inv4]
  rcases Nat.lt_or_ge t 3 with h | h
  · have hv : H58 t + 1 ≤ 2 * t := by interval_cases t <;> decide
    have hb := root_bound (n := 4) (by norm_num) (c := 3 / 4) (d := 1) (by norm_num) (by norm_num) (t := t)
      (by have : (t : ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
          norm_num; linarith)
    have : (H58 t : ℝ) + 1 ≤ 2 * t := by exact_mod_cast hv
    linarith
  rcases Nat.lt_or_ge t 7 with h' | h'
  · have hv : H58 t + 2 ≤ 2 * t := by interval_cases t <;> decide
    have hb := root_bound (n := 4) (by norm_num) (c := 3 / 4) (d := 2) (by norm_num) (by norm_num) (t := t)
      (by have : (t : ℝ) ≤ 6 := by exact_mod_cast (show t ≤ 6 by omega)
          norm_num; linarith)
    have : (H58 t : ℝ) + 2 ≤ 2 * t := by exact_mod_cast hv
    linarith
  · have hv : H58 t + 3 ≤ 2 * t := by
      simp only [H58, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
        show t ≠ 4 by omega, show t ≠ 5 by omega, show t ≠ 6 by omega, ↓reduceIte]
      omega
    have hb := root_bound (n := 4) (by norm_num) (c := 3 / 4) (d := 3) (by norm_num) (by norm_num) (t := t)
      (by have : (t : ℝ) ≤ 256 := by exact_mod_cast h2
          norm_num; linarith)
    have : (H58 t : ℝ) + 3 ≤ 2 * t := by exact_mod_cast hv
    linarith

lemma base_fifth (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 32) :
    (H4 t : ℝ) ≤ 2 * t - 4 / 5 * (t : ℝ) ^ (1 / 5 : ℝ) := by
  rw [inv5]
  rcases Nat.lt_or_ge t 3 with h | h
  · have hv : H4 t + 1 ≤ 2 * t := by interval_cases t <;> decide
    have hb := root_bound (n := 5) (by norm_num) (c := 4 / 5) (d := 1) (by norm_num) (by norm_num) (t := t)
      (by have : (t : ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
          norm_num; linarith)
    have : (H4 t : ℝ) + 1 ≤ 2 * t := by exact_mod_cast hv
    linarith
  · have hv : H4 t + 2 ≤ 2 * t := by
      rcases Nat.lt_or_ge t 4 with h' | h'
      · interval_cases t; decide
      · simp only [H4, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
          ↓reduceIte]
        omega
    have hb := root_bound (n := 5) (by norm_num) (c := 4 / 5) (d := 2) (by norm_num) (by norm_num) (t := t)
      (by have : (t : ℝ) ≤ 32 := by exact_mod_cast h2
          norm_num; linarith)
    have : (H4 t : ℝ) + 2 ≤ 2 * t := by exact_mod_cast hv
    linarith

/-- **Theorem 1.1(2), quarter power**, from `M(5) ≤ 7` and `M(8) ≤ 13`. -/
theorem quarterBound [Infinite K] (h5 : Base5 K) (h8 : Base8 K) : DefectBound K (3 / 4) (1 / 4) := by
  intro m n _ _ L _
  refine defect_induction (K := K) (α := 1 / 4) (c := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 256 (fun m n _ _ L h1 h2 => ?_) (fun r u hr hu => ?_) (crk L) m n L rfl
  · have hH : (ncrk L : ℝ) ≤ H58 (crk L) := by exact_mod_cast ncrk_le_H58 h5 h8 L
    exact hH.trans (base_quarter _ h1 h2)
  · obtain ⟨hu0, hu1⟩ := u_le_quarter hr hu
    exact thr_mono (by norm_num) thr_quarter hu0 hu1

/-- **Theorem 1.1(2), fifth power**, with no named hypothesis. -/
theorem fifthBound [Infinite K] : DefectBound K (4 / 5) (1 / 5) := by
  intro m n _ _ L _
  refine defect_induction (K := K) (α := 1 / 5) (c := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 32 (fun m n _ _ L h1 h2 => ?_) (fun r u hr hu => ?_) (crk L) m n L rfl
  · have hH : (ncrk L : ℝ) ≤ H4 (crk L) := by exact_mod_cast ncrk_le_H4 L
    exact hH.trans (base_fifth _ h1 h2)
  · obtain ⟨hu0, hu1⟩ := u_le_fifth hr hu
    exact thr_mono (by norm_num) thr_fifth hu0 hu1

end PaperVII
