/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Excl
import PaperVII.Thm12TwoPow
import PaperVI.NoNamedInput

/-!
# Theorem 1.3 and Proposition 1.4: the ranks `t ≤ 255`

`ncrk_le_Ufin_low`: every space of commutative rank `t ≤ 255` has `ncrk ≤ Ufin t`, by strong induction on `t`. At
each rank the certificate `certOK t`, evaluated by the kernel (`certOK_all`), says that the inherited bound `inh t`
is at most `Ufin t`, or that `exclOK` excludes `ncrk ≥ Ufin t + 1` (Lemma 5.1, `excl_sound`). The ranks where an
exclusion is needed are exactly those of Tables 2 and 3 of the paper. The inherited bound (`ncrk_le_inh`) uses the
version-2 results (`smallBound`, Theorem 1.2(1) and (2)), `M(10) ≤ 16` and `M(11) ≤ 17` from the Paper VI Lean record
(`PaperVI.NoNamedInput`), and doubling (`ncrk_le_dbl`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-! ### Properties of the table -/

theorem Ufin_zero : Ufin 0 = 0 := by decide

theorem T3_le_succ (t : ℕ) : T3 t ≤ T3 (t + 1) := by
  unfold T3
  rw [lg2_eq, lg2_eq]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h1 := log_succ_le t ht
    have h2 := log_lt_self ht
    omega

theorem Ufin_eq_T3 {t : ℕ} (ht : 128 ≤ t) : Ufin t = T3 t := by
  unfold Ufin
  simp only [show ¬ t ≤ 28 by omega, show ¬ t ≤ 127 by omega, ↓reduceIte]

/-- The table checks for `t ≤ 255`, by the kernel: monotone, `t ≤ U(t)`, and `U(t) ≤ 2t − 1` for `t ≥ 1`. -/
theorem Ufin_table : ∀ t ∈ List.range 256, Ufin t ≤ Ufin (t + 1) ∧ t ≤ Ufin t ∧ (t = 0 ∨ Ufin t + 1 ≤ 2 * t) := by
  decide +kernel

theorem Ufin_le_succ (t : ℕ) : Ufin t ≤ Ufin (t + 1) := by
  rcases Nat.lt_or_ge t 256 with h | h
  · exact (Ufin_table t (List.mem_range.mpr h)).1
  · rw [Ufin_eq_T3 (by omega), Ufin_eq_T3 (by omega)]
    exact T3_le_succ t

theorem Ufin_mono : Monotone Ufin := monotone_nat_of_le_succ Ufin_le_succ

theorem Ufin_le_two_mul (t : ℕ) : Ufin t ≤ 2 * t := by
  rcases Nat.lt_or_ge t 256 with h | h
  · rcases (Ufin_table t (List.mem_range.mpr h)).2.2 with h0 | h1
    · rw [h0, Ufin_zero]
    · omega
  · rw [Ufin_eq_T3 (by omega)]
    unfold T3
    omega

theorem le_Ufin (t : ℕ) : t ≤ Ufin t := by
  rcases Nat.lt_or_ge t 256 with h | h
  · exact (Ufin_table t (List.mem_range.mpr h)).2.1
  · rw [Ufin_eq_T3 (by omega)]
    unfold T3
    rw [lg2_eq]
    have := log_lt_self (t := t) (by omega)
    omega

/-! ### The inherited bound -/

/-- The bounds `base32` for `t ≤ 32`: `smallBound` (version 2), Theorem 1.2(2) at `18, 24, 26, 30, 32`, and
`M(10) ≤ 16`, `M(11) ≤ 17` from the Paper VI Lean record. -/
theorem ncrk_le_base32 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h : crk L ≤ 32) : ncrk L ≤ base32.getD (crk L) (2 * crk L) := by
  obtain ⟨h18, h24, h26, h30, h32⟩ := smallBounds (K := K) m n L
  by_cases e10 : crk L = 10
  · rw [e10]
    exact (PaperVI.ncrk_le_16_final L e10).trans (by decide)
  by_cases e11 : crk L = 11
  · rw [e11]
    exact (PaperVI.ncrk_le_17_final L e11).trans (by decide)
  by_cases e18 : crk L = 18
  · rw [e18]
    exact (h18 e18).trans (by decide)
  by_cases e24 : crk L = 24
  · rw [e24]
    exact (h24 e24).trans (by decide)
  by_cases e26 : crk L = 26
  · rw [e26]
    exact (h26 e26).trans (by decide)
  by_cases e30 : crk L = 30
  · rw [e30]
    exact (h30 e30).trans (by decide)
  by_cases e32 : crk L = 32
  · rw [e32]
    exact (h32 e32).trans (by decide)
  have hsb := ncrk_le_smallBound L (by omega)
  have heq : ∀ t ∈ List.range 32, smallBound t ≤ base32.getD t (2 * t) ∨
      (t = 10 ∨ t = 11 ∨ t = 18 ∨ t = 24 ∨ t = 26 ∨ t = 30) := by decide
  rcases heq (crk L) (List.mem_range.mpr (by omega)) with h' | h'
  · exact hsb.trans h'
  · omega

/-- **The inherited bound**: if every space of commutative rank `c < t` has `ncrk ≤ Ufin c`, then every space of
commutative rank `t` has `ncrk ≤ inh t`. -/
theorem ncrk_le_inh [Infinite K] {t : ℕ} (hIH : ∀ c s, c < t → Realized K c s → s ≤ Ufin c)
    {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) (hcrk : crk L = t) : ncrk L ≤ inh t := by
  have hl : ncrk L ≤ (if 16 ≤ t then 2 * t - lg2 t else 2 * t) := by
    by_cases h : 16 ≤ t
    · simp only [h, ↓reduceIte]
      have := logBound (K := K) m n L (by omega)
      rw [hcrk, ← lg2_eq] at this
      omega
    · simp only [h, ↓reduceIte]
      have := ncrk_le_base32 L (by omega)
      rw [hcrk] at this
      have hle : ∀ t < 16, base32.getD t (2 * t) ≤ 2 * t := by decide
      exact this.trans (hle t (by omega))
  have h2t : ncrk L ≤ 2 * t := by
    by_cases h : 16 ≤ t
    · simp only [h, ↓reduceIte] at hl
      omega
    · simp only [h, ↓reduceIte] at hl
      exact hl
  have hb : ncrk L ≤ (if t ≤ 32 then base32.getD t (2 * t) else 2 * t) := by
    by_cases h : t ≤ 32
    · simp only [h, ↓reduceIte]
      rw [← hcrk]
      exact ncrk_le_base32 L (by omega)
    · simp only [h, ↓reduceIte]
      exact h2t
  have hd : ncrk L ≤ t + Ufin (t / 2) := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · have := ncrk_le_base32 L (by omega)
      rw [hcrk, h0] at this
      have e : base32.getD 0 (2 * 0) = 0 := by decide
      rw [e] at this
      omega
    · have := ncrk_le_dbl L (B := Ufin (t / 2))
        (fun c s h2c hR => (hIH c s (by omega) hR).trans (Ufin_mono (by omega)))
      rw [hcrk] at this
      exact this
  have hw : ncrk L ≤ (if t = 64 ∨ t = 128 then T3 t else 2 * t) := by
    by_cases h : t = 64 ∨ t = 128
    · simp only [h, ↓reduceIte]
      rcases h with h | h
      · have := pow2Bound (K := K) m n L 6 (by decide) (hcrk.trans (h.trans (by decide)))
        have e1 : (2 : ℕ) ^ (6 + 1) = 128 := by decide
        have e2 : T3 64 = 121 := by decide
        rw [e1] at this
        rw [h, e2]
        omega
      · have := pow2Bound (K := K) m n L 7 (by decide) (hcrk.trans (h.trans (by decide)))
        have e1 : (2 : ℕ) ^ (7 + 1) = 256 := by decide
        have e2 : T3 128 = 248 := by decide
        rw [e1] at this
        rw [h, e2]
        omega
    · simp only [h, ↓reduceIte]
      exact h2t
  unfold inh
  exact le_min (le_min hb hd) (le_min hl hw)

/-- **One rank of the induction**: the certificate `certOK t` and the bounds below `t` give `ncrk ≤ Ufin t`. -/
theorem ncrk_le_Ufin_of_cert [Infinite K] {t : ℕ} (hc : certOK t = true)
    (hIH : ∀ c s, c < t → Realized K c s → s ≤ Ufin c)
    {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) (hcrk : crk L = t) : ncrk L ≤ Ufin t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · have := ncrk_le_inh hIH L hcrk
    rw [h0] at this ⊢
    exact this.trans (by decide)
  unfold certOK at hc
  rw [Bool.or_eq_true, Nat.ble_eq] at hc
  rcases hc with hc | hc
  · exact (ncrk_le_inh hIH L hcrk).trans hc
  · have h1 := excl_sound hpos hIH (fun _ _ h _ => Ufin_mono h) Ufin_zero (fun t' _ => Ufin_le_two_mul t') hc L hcrk
    have h2 := le_Ufin t
    omega

/-! ### The kernel certificate -/

set_option maxHeartbeats 4000000 in
theorem certOK_0_63 : (List.range' 0 64).all certOK = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem certOK_64_127 : (List.range' 64 64).all certOK = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem certOK_128_191 : (List.range' 128 64).all certOK = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem certOK_192_255 : (List.range' 192 64).all certOK = true := by decide +kernel

theorem certOK_all {t : ℕ} (ht : t ≤ 255) : certOK t = true := by
  rcases (show t < 64 ∨ (64 ≤ t ∧ t < 128) ∨ (128 ≤ t ∧ t < 192) ∨ 192 ≤ t by omega) with h | h | h | h
  · exact List.all_eq_true.mp certOK_0_63 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp certOK_64_127 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp certOK_128_191 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp certOK_192_255 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-! ### The induction up to `255` -/

/-- **The ranks `t ≤ 255`**: every space of commutative rank `t ≤ 255` has `ncrk ≤ Ufin t`. -/
theorem ncrk_le_Ufin_low [Infinite K] : ∀ t, t ≤ 255 → ∀ (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = t → ncrk L ≤ Ufin t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht m n _ _ L hcrk
    refine ncrk_le_Ufin_of_cert (certOK_all ht) (fun c s hc hR => ?_) L hcrk
    obtain ⟨p, q, _, _, M, rfl, rfl⟩ := hR
    exact ih _ hc (by omega) p q M rfl

end PaperVII
