/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.PolyStep

/-!
# Theorem 1.1: the induction

`Thr α u` states the threshold inequalities (Threshold) and (Sign) of the proof of Theorem 1.1. They are written in
`u = c r^{α−1}`, with `γ = 1 − ((1 − u)/2)^α`, `η = γ^{1/α}` and `β = 1/4 − (3/4)u`.

`defect_induction`: assume the base `ncrk L ≤ 2 crk L − c crk(L)^α` for `1 ≤ crk L ≤ R₀`, and assume the thresholds
hold for every `r > R₀`. Then the bound holds for every `L`, by strong induction using the master step and
`poly_contra`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- The threshold inequalities of the proof of Theorem 1.1, at `u = c r^{α − 1}`. -/
def Thr (α u : ℝ) : Prop :=
  u < 1 / 8 ∧ 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α) ≤ (1 / 4 - 3 / 4 * u) - u ∧
    1 < 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α ∧
    4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α < 0

lemma ncrk_le_two_mul_sub_one [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h : 1 ≤ crk L) : ncrk L ≤ 2 * crk L - 1 := by
  have h1 := ncrk_le_two_mul_sub_popcount L
  have h2 := popc_pos h
  unfold TensorRanksII.popc at h2
  omega

/-- **The induction of Theorem 1.1** for a given base range and threshold range. -/
theorem defect_induction [Infinite K] {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (R0 : ℕ)
    (hbase : ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), 1 ≤ crk L →
      crk L ≤ R0 → (ncrk L : ℝ) ≤ 2 * crk L - gF c α (crk L))
    (hthr : ∀ (r : ℕ) (u : ℝ), R0 < r → c * (r : ℝ) ^ α = u * r → Thr α u) :
    ∀ (r : ℕ) (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = r →
      (ncrk L : ℝ) ≤ 2 * r - gF c α r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m n _ _ L hr
  classical
  have hG0 : ∀ t, 0 ≤ gF c α t := fun t => gF_nonneg hc0.le t
  have hG00 : gF c α 0 = 0 := by simp [gF, Real.zero_rpow hα0.ne']
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [ncrk_eq_zero_of_crk_eq_zero hr, hG00]
    simp
  by_cases hrR : r ≤ R0
  · rw [← hr]; exact hbase m n L (by omega) (by omega)
  by_contra hcon
  push Not at hcon
  have hIH : ∀ t s, t < r → Realized K t s → (s : ℝ) ≤ 2 * t - gF c α t := by
    rintro t s ht ⟨p, q, _, _, M, hMc, hMs⟩
    rw [← hMs]; exact ih t ht p q M hMc
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hpos
  have hpop : ncrk L ≤ 2 * r - 1 := hr ▸ ncrk_le_two_mul_sub_one L (by omega)
  have hGr : gF c α r ≤ r := by
    unfold gF
    have h1 : (r : ℝ) ^ α ≤ r := Real.rpow_le_self_of_one_le (by exact_mod_cast hpos) hα1.le
    have h2 : 0 ≤ (r : ℝ) ^ α := Real.rpow_nonneg hr0.le _
    nlinarith
  have hrn : r ≤ ncrk L := by
    have : (r : ℝ) < ncrk L := by linarith
    exact_mod_cast this.le
  set N := ncrk L - r with hNdef
  have hNcast : (N : ℝ) = ncrk L - r := by rw [hNdef, Nat.cast_sub hrn]
  set u : ℝ := gF c α r / r with hudef
  have hu' : c * (r : ℝ) ^ α = u * r := by rw [hudef]; unfold gF; field_simp
  have hur : u * (r : ℝ) = gF c α r := by rw [hudef]; field_simp
  obtain ⟨T1, T2, T3, T4⟩ := hthr r u (by omega) hu'
  have hNr : (r : ℝ) - u * r < N := by rw [hur, hNcast]; linarith
  have hu0 : 0 ≤ u := div_nonneg (hG0 r) hr0.le
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := by
      have : u * (r : ℝ) < r := by nlinarith
      linarith
    exact_mod_cast this
  have hNle : N ≤ r := by omega
  have hex : ∃ mm : ℕ, (N : ℝ) ≤ 2 * mm - gF c α mm := by
    refine ⟨N, ?_⟩
    have h1 : (N : ℝ) ^ α ≤ N := Real.rpow_le_self_of_one_le (by exact_mod_cast hN1) hα1.le
    have h2 : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold gF
    nlinarith
  set rmin := Nat.find hex with hrmindef
  have hminspec : (N : ℝ) ≤ 2 * rmin - gF c α rmin := Nat.find_spec hex
  have hminle : ∀ mm : ℕ, (N : ℝ) ≤ 2 * mm - gF c α mm → rmin ≤ mm := fun mm h => Nat.find_min' hex h
  have hrminN : rmin ≤ N := hminle N (by
    have h1 : (N : ℝ) ^ α ≤ N := Real.rpow_le_self_of_one_le (by exact_mod_cast hN1) hα1.le
    have h2 : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold gF
    nlinarith)
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      N ≤ ncrk M → rmin ≤ crk M := by
    intro p q _ _ M hM
    by_cases hlt : crk M < r
    · exact hminle _ ((by exact_mod_cast hM : (N : ℝ) ≤ ncrk M).trans (ih _ hlt p q M rfl))
    · omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k, qs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    master_step L (N := N) (rmin := rmin) (by omega) hmin
  rw [hr] at h1 h11 h12
  have hrQ1 : 1 ≤ rQ := by
    by_contra h
    have h0 : rQ = 0 := by omega
    rw [h0] at h3
    have := hIH 0 nQ (by omega) h3
    rw [hG00] at this
    have h5' : (N : ℝ) ≤ nQ := by exact_mod_cast h5
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    simp at *
    linarith
  have hR : (N : ℝ) ≤ 2 * rR - gF c α rR := by
    have h6' : (N : ℝ) ≤ nR := by exact_mod_cast h6
    exact h6'.trans (hIH rR nR (by omega) h4)
  have hp := hIH c12 p (by omega) h9
  have hk := hIH k qs (by omega) h10
  refine poly_contra hα0 hα1 hc0 (r := r) (by omega) hu' rfl rfl rfl T1 T2 T3 T4 hNr h1 h2 hR hminspec
    (by omega) h11 h8 hp hk ?_
  intro hk1 hkq
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := h12 hk1 hkq
  refine ⟨rQQ, a, b, σ, c12', c21', pc, qc, nB, hIH _ _ (by omega) g1, by omega, ?_, g5, g6, g7,
    hIH _ _ (by omega) g8, g10, g12, ?_, by omega, ?_, g15, g16⟩
  · have := hIH _ _ (by omega) g3
    push_cast at this ⊢
    exact this.trans (F_mono hα0 hα1.le hc0.le hc1 (by omega))
  · have := hIH _ _ (by omega) g9
    have h0 := hG0 c21'
    have : (qc : ℝ) ≤ 2 * c21' := by linarith
    exact_mod_cast this
  · have := hIH _ _ (by omega) g13
    exact this.trans (F_mono hα0 hα1.le hc0.le hc1 (by omega))

end PaperVII
