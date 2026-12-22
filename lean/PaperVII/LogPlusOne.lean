/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogPlusTable

/-!
# Theorem 1.3 and Proposition 1.4

* `ncrk_le_Ufin`: `ncrk L ≤ Ufin (crk L)` over every infinite field. The ranks `t ≤ 255` are
  `ncrk_le_Ufin_low`; for `r ≥ 256` the induction step of the proof of Theorem 1.3: for odd `r = 2k + 1`
  doubling, and for even `r = 2k` the master step with `N = T(k)` and `r_min = k`, which forces
  `r_Q = r_R = k`, `c₁₂ = p* = 0`, `j = k`, `q* = T(k)`, after which `chain` and `g(t) ≥ ⌊log₂ t⌋ + 1` give
  `3 g(r_{Q_Q}) + 2 g(k − r_{Q_Q}) < 4(m + 1)` with `m = ⌊log₂ k⌋ ≥ 7`, a contradiction.
* **Theorem 1.3** (`logPlusOne_ncrk`): `ncrk L ≤ 2r − ⌊log₂ r⌋ − 1` for `r = crk L ≥ 14`, `r ∉ {16, 20, 28}`.
* **Proposition 1.4** (`smallDrops_ncrk`, `pow2SubOne_ncrk`): the nine bounds `M(25) ≤ 44`, …, `M(40) ≤ 73`, the
  consequences `M(50) ≤ 94`, `M(51) ≤ 95`, `M(62) ≤ 118`, and `M(2^j − 1) ≤ 2^{j+1} − j − 3` for `j ≥ 5`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-! ### The bound `T(t) = 2t − ⌊log₂ t⌋ − 1` -/

theorem T3_add_log {t : ℕ} (ht : 1 ≤ t) : T3 t + Nat.log 2 t + 1 = 2 * t := by
  unfold T3
  rw [lg2_eq]
  have := log_lt_self ht
  omega

theorem T3_lt_succ (t : ℕ) : T3 t < T3 (t + 1) := by
  unfold T3
  rw [lg2_eq, lg2_eq]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h1 := log_succ_le t ht
    have h2 := log_lt_self ht
    have h3 := log_lt_self (t := t + 1) (by omega)
    omega

theorem T3_strictMono : StrictMono T3 := strictMono_nat_of_lt_succ T3_lt_succ

/-- `Ufin t ≤ T(t)` for `t ≥ 29`. -/
theorem Ufin_le_T3 {t : ℕ} (ht : 29 ≤ t) : Ufin t ≤ T3 t := by
  rcases Nat.lt_or_ge t 256 with h | h
  · have hc : ∀ t ∈ List.range' 29 227, Ufin t ≤ T3 t := by decide +kernel
    exact hc t (List.mem_range'_1.mpr ⟨ht, by omega⟩)
  · rw [Ufin_eq_T3 (by omega)]

/-- `g(t) = 2t − Ufin t ≥ ⌊log₂ t⌋ + 1` for `t ≥ 29`. -/
theorem Ufin_add_log_le {t : ℕ} (ht : 29 ≤ t) : Ufin t + Nat.log 2 t + 1 ≤ 2 * t := by
  have h1 := Ufin_le_T3 ht
  have h2 := T3_add_log (t := t) (by omega)
  omega

/-- `g(t) ≥ 1` for `t ≥ 1`. -/
theorem Ufin_lt_two_mul {t : ℕ} (ht : 1 ≤ t) : Ufin t + 1 ≤ 2 * t := by
  rcases Nat.lt_or_ge t 256 with h | h
  · have := (Ufin_table t (List.mem_range.mpr h)).2.2
    omega
  · have h1 := Ufin_le_T3 (t := t) (by omega)
    have h2 := T3_add_log (t := t) (by omega)
    omega

/-! ### The arithmetic of the even case -/

theorem even_arith {k m P x Ux qs : ℕ} (hPk : 4 * P ≤ k) (hmP : m - 2 < P) (hP32 : 32 ≤ P)
    (hqs : qs + m + 1 = 2 * k) (h : qs - k ≤ Ux) (hU : Ux ≤ 2 * x) : P ≤ x ∧ 29 ≤ x := by
  omega

theorem half_ge {k P x : ℕ} (hPk : 4 * P ≤ k) (hx : x ≤ k) : 2 * P ≤ x ∨ 2 * P ≤ k - x := by
  omega

theorem lt_of_even {k m P qs : ℕ} (hqs : qs + m + 1 = 2 * k) (hPk : 4 * P ≤ k) (hmP : m - 2 < P) (hP32 : 32 ≤ P) :
    k < qs := by
  omega

theorem even_ukr {k m rQQ U1 U2 L1 L2 qs : ℕ} (hm7 : 7 ≤ m) (hqs : qs + m + 1 = 2 * k) (e1 : qs - k ≤ U1)
    (hg1 : U1 + L1 + 1 ≤ 2 * rQQ) (hg2 : U2 + L2 + 1 ≤ 2 * (k - rQQ)) (hrk : rQQ ≤ k)
    (hL1 : m - 2 ≤ L1) (hL2 : m - 2 ≤ L2) (hL3 : m - 1 ≤ L1 ∨ m - 1 ≤ L2) : U2 < k := by
  omega

/-- The final contradiction of the even case: `3 g(r_{Q_Q}) + 2 g(k − r_{Q_Q}) < 4(m + 1)` is impossible for
`m ≥ 7`. -/
theorem even_final {k m rQQ U1 U2 L1 L2 qs gx gy D : ℕ} (hm7 : 7 ≤ m) (hqs : qs + m + 1 = 2 * k)
    (e1 : qs - k ≤ U1) (hg1 : U1 + L1 + 1 ≤ 2 * rQQ) (hg2 : U2 + L2 + 1 ≤ 2 * (k - rQQ)) (hrk : rQQ ≤ k)
    (hL1 : m - 2 ≤ L1) (hL2 : m - 2 ≤ L2) (hL3 : m - 1 ≤ L1 ∨ m - 1 ≤ L2) (hD : D = 0)
    (hlt : gx + gy + (k + 2 * rQQ + qs) < 2 * U2 + 2 * k + 2 * D) : False := by
  omega

/-! ### The induction for `r ≥ 256` -/

set_option maxHeartbeats 1000000 in
/-- `ncrk L ≤ Ufin (crk L)` over an infinite field (index types in `Type`). -/
theorem ncrk_le_Ufin_aux [Infinite K] : ∀ (r : ℕ) (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = r → ncrk L ≤ Ufin r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m n _ _ L hr
  classical
  by_cases hr255 : r ≤ 255
  · exact ncrk_le_Ufin_low r hr255 m n L hr
  have hIH : ∀ c s, c < r → Realized K c s → s ≤ Ufin c := by
    rintro c s hc ⟨p, q, _, _, M, hMc, hMs⟩
    rw [← hMs]
    exact ih c hc p q M hMc
  rw [Ufin_eq_T3 (by omega)]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' r
  · -- even `r = 2k`
    subst hk
    have hk128 : 128 ≤ k := by omega
    by_contra hcon
    set m := Nat.log 2 k with hm
    have hm7 : 7 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    have hTk : T3 k + m + 1 = 2 * k := T3_add_log (by omega)
    have hTr : T3 (2 * k) + m + 2 = 2 * (2 * k) := by
      have := T3_add_log (t := 2 * k) (by omega)
      rw [log_double (k := k) (by omega)] at this
      omega
    -- the powers of two
    have hPk : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hPm : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have e : m = (m - 2) + 2 := by omega
      calc 2 ^ m = 2 ^ ((m - 2) + 2) := by rw [← e]
        _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
    have hP32 : 32 ≤ 2 ^ (m - 2) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmP : m - 2 < 2 ^ (m - 2) := Nat.lt_two_pow_self
    have hP1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      ring
    have hN : crk L + T3 k ≤ ncrk L := by omega
    have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
        T3 k ≤ ncrk M → k ≤ crk M := by
      intro p q _ _ M hM
      by_contra hlt
      have h1 := ih (crk M) (by omega) p q M rfl
      have h2 : Ufin (crk M) ≤ Ufin (k - 1) := Ufin_mono (by omega)
      have h3 : Ufin (k - 1) ≤ T3 (k - 1) := Ufin_le_T3 (by omega)
      have h4 : T3 (k - 1) < T3 k := T3_strictMono (by omega)
      omega
    obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      master_step L hN hmin
    rw [hr] at h1 h11 h12
    have hQ := hIH _ _ (by omega) h3
    have hrQ : k ≤ rQ := by
      obtain ⟨_, _, _, _, M, hM1, hM2⟩ := h3
      have := hmin _ _ M (by omega)
      omega
    have hrQe : rQ = k := by omega
    have hrRe : rR = k := by omega
    have hUk : Ufin k = T3 k := Ufin_eq_T3 (by omega)
    have hp := hIH _ _ (by omega) h9
    have hc12 : c12 = 0 := by
      by_contra hc
      have := Ufin_lt_two_mul (t := c12) (by omega)
      omega
    have hp0 : p = 0 := by
      rw [hc12, Ufin_zero] at hp
      omega
    have hqs : qs = T3 k := by
      rw [hrQe, hUk] at hQ
      omega
    have hk2 := hIH _ _ (by omega) h10
    have hk2e : k2 = k := by
      by_contra hne
      have e1 := Ufin_mono (show k2 ≤ k - 1 by omega)
      have e2 := Ufin_le_T3 (show 29 ≤ k - 1 by omega)
      have e3 := T3_strictMono (show k - 1 < k by omega)
      omega
    obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      g13, g14, g15, g16⟩ := h12 (by omega) (by omega)
    rw [hk2e] at g1 g4 g5 g6 g12 g14 g15 g16
    have e1 := hIH _ _ (by omega) g1
    have e3 := hIH _ _ (by omega) g3
    have hcR : 1 ≤ cR := by
      by_contra hc0
      have hc : cR = 0 := by omega
      rw [hc, Ufin_zero] at e3
      omega
    have e3' : Ufin cR ≤ Ufin (k - rQQ) := Ufin_mono (by omega)
    have e8 := hIH _ _ (by omega) g8
    have e13 := hIH _ _ (by omega) g13
    have hU1 := Ufin_le_two_mul rQQ
    have hU2 := Ufin_le_two_mul (k - rQQ)
    have hqsk : qs + m + 1 = 2 * k := by rw [hqs]; exact hTk
    have hb2 : qs - k ≤ Ufin (k - rQQ) := (Nat.le_of_lt g5).trans (e3.trans e3')
    have h4P : 4 * 2 ^ (m - 2) ≤ k := by rw [← hPm]; exact hPk
    obtain ⟨hr1, hr1'⟩ := even_arith h4P hmP hP32 hqsk e1 hU1
    obtain ⟨hr2, hr2'⟩ := even_arith h4P hmP hP32 hqsk hb2 hU2
    have hL1 : m - 2 ≤ Nat.log 2 rQQ := Nat.le_log_of_pow_le (by norm_num) hr1
    have hL2 : m - 2 ≤ Nat.log 2 (k - rQQ) := Nat.le_log_of_pow_le (by norm_num) hr2
    have hrk : rQQ ≤ k := le_of_add_le_right g4
    have hL3 : m - 1 ≤ Nat.log 2 rQQ ∨ m - 1 ≤ Nat.log 2 (k - rQQ) := by
      rcases half_ge h4P hrk with h | h
      · exact Or.inl (Nat.le_log_of_pow_le (by norm_num) (by rw [hP1]; exact h))
      · exact Or.inr (Nat.le_log_of_pow_le (by norm_num) (by rw [hP1]; exact h))
    have hg1 := Ufin_add_log_le hr1'
    have hg2 := Ufin_add_log_le hr2'
    have hUkR := even_ukr hm7 hqsk e1 hg1 hg2 hrk hL1 hL2 hL3
    have hkq : k < qs := lt_of_even hqsk h4P hmP hP32
    obtain ⟨-, -, hlt, -⟩ := chain g6 g7 g10 g11 g14 g15 g16 (e3.trans e3') hUkR e8 e13
      (Ufin_le_two_mul _) (Ufin_le_two_mul _) h11 hkq
    have hD : 2 * k + p - (rR + k + 2 * c12) = 0 := by rw [hp0, hrRe, hc12]; omega
    exact even_final hm7 hqsk e1 hg1 hg2 hrk hL1 hL2 hL3 hD hlt
  · -- odd `r = 2k + 1`
    subst hk
    have hk128 : 128 ≤ k := by omega
    have hd := ncrk_le_dbl L (B := Ufin k)
      (fun c s h2c hR => (hIH c s (by omega) hR).trans (Ufin_mono (by omega)))
    rw [hr, Ufin_eq_T3 (by omega)] at hd
    have h1 := T3_add_log (t := k) (by omega)
    have h2 := T3_add_log (t := 2 * k + 1) (by omega)
    rw [log_double_succ (k := k) (by omega)] at h2
    omega

/-- **`ncrk L ≤ Ufin (crk L)`** over every infinite field (index types in `Type`). -/
theorem ncrk_le_Ufin [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ Ufin (crk L) :=
  ncrk_le_Ufin_aux _ m n L rfl

/-! ### Theorem 1.3 and Proposition 1.4 over an infinite field -/

/-- **Theorem 1.3**: `ncrk L ≤ 2r − ⌊log₂ r⌋ − 1` for `r = crk L ≥ 14` with `r ∉ {16, 20, 28}`. -/
theorem logPlusOne_ncrk [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h14 : 14 ≤ crk L) (h16 : crk L ≠ 16) (h20 : crk L ≠ 20) (h28 : crk L ≠ 28) :
    ncrk L + Nat.log 2 (crk L) + 1 ≤ 2 * crk L := by
  have h := ncrk_le_Ufin L
  have hT : Ufin (crk L) ≤ T3 (crk L) := by
    rcases Nat.lt_or_ge (crk L) 29 with hl | hl
    · have hc : ∀ t ∈ List.range' 14 15, t ≠ 16 → t ≠ 20 → t ≠ 28 → Ufin t ≤ T3 t := by decide
      exact hc _ (List.mem_range'_1.mpr ⟨h14, by omega⟩) h16 h20 h28
    · exact Ufin_le_T3 hl
  have := T3_add_log (t := crk L) (by omega)
  omega

/-- **Proposition 1.4**: the nine bounds at small ranks, and `M(50) ≤ 94`, `M(51) ≤ 95`, `M(62) ≤ 118`. -/
theorem smallDrops_ncrk [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    (crk L = 25 → ncrk L ≤ 44) ∧ (crk L = 31 → ncrk L ≤ 56) ∧ (crk L = 33 → ncrk L ≤ 60) ∧
      (crk L = 34 → ncrk L ≤ 62) ∧ (crk L = 35 → ncrk L ≤ 63) ∧ (crk L = 36 → ncrk L ≤ 66) ∧
      (crk L = 38 → ncrk L ≤ 70) ∧ (crk L = 39 → ncrk L ≤ 71) ∧ (crk L = 40 → ncrk L ≤ 73) ∧
      (crk L = 50 → ncrk L ≤ 94) ∧ (crk L = 51 → ncrk L ≤ 95) ∧ (crk L = 62 → ncrk L ≤ 118) := by
  have h := ncrk_le_Ufin L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at h <;> exact h.trans (by decide)

/-- `Ufin (2^j − 2) + j + 4 ≤ 2^{j+1}` for `j ≥ 5`. -/
theorem Ufin_pow2_sub_two {j : ℕ} (hj : 5 ≤ j) : Ufin (2 ^ j - 2) + j + 4 ≤ 2 ^ (j + 1) := by
  have h32 : 32 ≤ 2 ^ j := thirtytwo_le_two_pow hj
  have h1 := Ufin_le_T3 (t := 2 ^ j - 2) (by omega)
  have h2 := T3_add_log (t := 2 ^ j - 2) (by omega)
  rw [log_pow_sub_two (by omega)] at h2
  rw [pow_succ]
  omega

/-- **Proposition 1.4**, the last consequence: `ncrk L ≤ 2^{j+1} − j − 3` whenever `crk L = 2^j − 1`, `j ≥ 5`. -/
theorem pow2SubOne_ncrk [Infinite K] : ∀ j, 5 ≤ j → ∀ (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = 2 ^ j - 1 → ncrk L + j + 3 ≤ 2 ^ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro m n _ _ L h
    have := ncrk_le_Ufin L
    rw [h] at this
    have e : Ufin (2 ^ 5 - 1) = 56 := by decide
    rw [e] at this
    norm_num
    omega
  | succ j hj ih =>
    intro m n _ _ L h
    have h32 : 32 ≤ 2 ^ j := thirtytwo_le_two_pow hj
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hpow2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hd := ncrk_le_dbl L (B := 2 ^ (j + 1) - j - 3) (fun c s h2c hR => by
      obtain ⟨p, q, _, _, M, hMc, hMs⟩ := hR
      rcases Nat.lt_or_ge c (2 ^ j - 1) with hc | hc
      · have e1 := ncrk_le_Ufin M
        rw [hMc] at e1
        have e2 : Ufin c ≤ Ufin (2 ^ j - 2) := Ufin_mono (by omega)
        have e3 := Ufin_pow2_sub_two hj
        omega
      · have hce : crk M = 2 ^ j - 1 := by omega
        have := ih p q M hce
        omega)
    rw [h] at hd
    have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega

end PaperVII
