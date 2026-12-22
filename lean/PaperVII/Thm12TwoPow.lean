/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Thm12TwoSmall

/-!
# Theorem 1.2(2): powers of two

`pow2Bound : Pow2Bound K` over every infinite field `K`: `M(2^m) ≤ 2^{m+1} − m − 1` for every `m ≥ 5`, with no named
premise; `mmaxPow2Bound` is the same for Paper III's `M(r)`. The proof follows the paper.

* `ncrk_le_pow2_sub_one`: `M(2^j − 1) ≤ 2^{j+1} − j − 2` for `j ≥ 5`, by odd doubling from `M(31) ≤ 57`.
* `ncrk_lt_pow2`, `ncrk_le_below_pow2`, `ncrk_le_pow2_add_one`: the bounds below and just above `2^j` that the step
  uses, from the bound `Ulog` of Theorem 1.2(1).
* `special_64`: `M(64) ≤ 121`, the step from `M(32) ≤ 58` (`special_32`) with the table `smallBound`.
* `pow2_step`: for `m ≥ 6`, `M(2^{m+1}) ≤ 2^{m+2} − m − 2` from `M(2^m) ≤ 2^{m+1} − m − 1` and
  `M(2^{m−1}) ≤ 2^m − m`, by the master step. With `P = 2^{m−1}`, the conclusion of Proposition 2.2 forces
  `r_{Q_Q} ∈ {P − 1, P}`, and linear arithmetic (in `P` and `m` for `m ≥ 9`, with `P = 32, 64, 128` for
  `m = 6, 7, 8`) gives a contradiction.
* `pow2_all`: the induction on `m`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

lemma log_pow_sub_two {j : ℕ} (hj : 2 ≤ j) : Nat.log 2 (2 ^ j - 2) = j - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have ht : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [Nat.log_eq_iff (Or.inl (by omega))]
  simp only [show i + 2 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by omega, pow_succ]
  constructor <;> omega

lemma log_pow_add_one {j : ℕ} (hj : 1 ≤ j) : Nat.log 2 (2 ^ j + 1) = j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have ht : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [Nat.log_eq_iff (Or.inl (by omega))]
  simp only [pow_succ]
  constructor <;> omega

lemma two_pow_ge {m : ℕ} (hm : 6 ≤ m) : m + 26 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    omega

lemma thirtytwo_le_two_pow {j : ℕ} (hj : 5 ≤ j) : 32 ≤ 2 ^ j :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hj)

variable {K : Type*} [Field K]

/-- Below `2^j − 1`: `M(t) ≤ 2^{j+1} − j − 3` for `t ≤ 2^j − 2`, from `Ulog`. -/
lemma ncrk_le_below_pow2 [Infinite K] {j : ℕ} (hj : 5 ≤ j) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : crk M ≤ 2 ^ j - 2) : ncrk M + j + 3 ≤ 2 ^ (j + 1) := by
  have h32 := thirtytwo_le_two_pow hj
  have hjp : j < 2 ^ j := Nat.lt_two_pow_self
  have h1 := ncrk_le_Ulog M
  have h2 : Ulog (crk M) ≤ Ulog (2 ^ j - 2) := Ulog_le_iff.mpr h
  rw [Ulog_of_ge (t := 2 ^ j - 2) (by omega), log_pow_sub_two (by omega)] at h2
  rw [pow_succ]
  omega

/-- **`M(2^j − 1) ≤ 2^{j+1} − j − 2`** for `j ≥ 5`, by odd doubling from `M(31) ≤ 57`. -/
theorem ncrk_le_pow2_sub_one [Infinite K] : ∀ j, 5 ≤ j → ∀ (p q : Type) [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)), crk M = 2 ^ j - 1 → ncrk M + j + 2 ≤ 2 ^ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro p q _ _ M hM
    have hv := smallBound_values
    have h31 : crk M = 31 := by rw [hM]; norm_num
    have := ncrk_le_smallBound M (by omega)
    rw [h31] at this
    rw [show (2 : ℕ) ^ (5 + 1) = 64 by norm_num]
    omega
  | succ j hj ih =>
    intro p q _ _ M hM
    classical
    have h32 := thirtytwo_le_two_pow hj
    have hjp : j < 2 ^ j := Nat.lt_two_pow_self
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have e2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, e1]; ring
    have hd := ncrk_le_dbl M (B := 2 * 2 ^ j - j - 2) fun c s hc hs => by
      obtain ⟨p', q', _, _, M', rfl, rfl⟩ := hs
      rw [hM, e1] at hc
      rcases Nat.lt_or_ge (crk M') (2 ^ j - 1) with h1 | h1
      · have := ncrk_le_below_pow2 hj M' (by omega)
        omega
      · have := ih p' q' M' (by omega)
        omega
    rw [hM, e1] at hd
    rw [e2]
    omega

/-- Below `2^j`: `M(t) ≤ 2^{j+1} − j − 2` for `t < 2^j`. -/
lemma ncrk_lt_pow2 [Infinite K] {j : ℕ} (hj : 5 ≤ j) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : crk M < 2 ^ j) : ncrk M + j + 2 ≤ 2 ^ (j + 1) := by
  rcases Nat.lt_or_ge (crk M) (2 ^ j - 1) with h1 | h1
  · have := ncrk_le_below_pow2 hj M (by omega)
    omega
  · exact ncrk_le_pow2_sub_one j hj _ _ M (by omega)

/-- Just above `2^j`: `M(t) ≤ 2^{j+1} + 2 − j` for `t ≤ 2^j + 1`, from `Ulog`. -/
lemma ncrk_le_pow2_add_one [Infinite K] {j : ℕ} (hj : 4 ≤ j) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : crk M ≤ 2 ^ j + 1) : ncrk M + j ≤ 2 ^ (j + 1) + 2 := by
  have h16 : 16 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hj)
  have hjp : j < 2 ^ j := Nat.lt_two_pow_self
  have h1 := ncrk_le_Ulog M
  have h2 : Ulog (crk M) ≤ Ulog (2 ^ j + 1) := Ulog_le_iff.mpr h
  rw [Ulog_of_ge (t := 2 ^ j + 1) (by omega), log_pow_add_one (by omega)] at h2
  rw [pow_succ]
  omega

lemma realized_lt_pow2 [Infinite K] {j c s : ℕ} (hj : 5 ≤ j) (h : Realized K c s) (hc : c < 2 ^ j) :
    s + j + 2 ≤ 2 ^ (j + 1) := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact ncrk_lt_pow2 hj M hc

lemma realized_below_pow2 [Infinite K] {j c s : ℕ} (hj : 5 ≤ j) (h : Realized K c s) (hc : c ≤ 2 ^ j - 2) :
    s + j + 3 ≤ 2 ^ (j + 1) := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact ncrk_le_below_pow2 hj M hc

lemma realized_pow2_add_one [Infinite K] {j c s : ℕ} (hj : 4 ≤ j) (h : Realized K c s) (hc : c ≤ 2 ^ j + 1) :
    s + j ≤ 2 ^ (j + 1) + 2 := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact ncrk_le_pow2_add_one hj M hc

/-- **`M(64) ≤ 121`**, by the master step from `M(32) ≤ 58` and the table below `32`. -/
theorem special_64 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 64) : ncrk L ≤ 121 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 58 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 32) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have e1 : rQ = 32 := by
    by_contra h
    have t := realized_table s3 (by omega)
    have := smallBound_mono (s := rQ) (t := 31) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 32 := by omega
  have t3 : nQ ≤ 58 := by
    obtain ⟨p', q', _, _, M', hc, hn⟩ := s3
    rw [← hn]; exact special_32 M' hc
  have c9 := realized_coarse s9
  unfold Coarse at c9
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 32 := by
    by_contra h
    have t := realized_table s10 (by omega)
    have := smallBound_mono (s := k2) (t := 31) (by omega) (by omega)
    omega
  have e6 : qs = 58 := by omega
  subst e2 e3 e4 e5 e6
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  have f1' := realized_le g1
  have f1 := realized_table g1 (by omega)
  have h15 : 15 ≤ rQQ := by
    by_contra h
    have := smallBound_mono (s := rQQ) (t := 14) (by omega) (by omega)
    omega
  have h16 : rQQ ≤ 16 := by
    by_contra h
    have t := realized_table g3 (by omega)
    have := smallBound_mono (s := cR) (t := 15) (by omega) (by omega)
    omega
  have hR : a + b ≤ smallBound (32 - rQQ) :=
    (realized_table g3 (by omega)).trans (smallBound_mono (by omega) (by omega))
  have f8 := realized_coarse g8
  have f9 := realized_coarse g9
  have f13 := realized_c5 g13
  unfold Coarse at f8 f9
  unfold C5 at f13
  clear g1 g3 g8 g9 g13 s3 s4 s9 s10 c9
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

/-- The facts of the master step at `r = 2^{m+1}`, `k = 2^m = 2P`, after the reduction of `pow2_step`. -/
def Pow2Facts (m P rQQ a b σ c12' c21' pc qc cR cB nB : ℕ) : Prop :=
  m + 26 ≤ P ∧ P - 1 ≤ rQQ ∧ rQQ ≤ P ∧
    ((rQQ = P - 1 ∧ a + b + m ≤ 2 * P + 3) ∨ (rQQ = P ∧ a + b + m ≤ 2 * P)) ∧
    1 ≤ rQQ ∧ cR + rQQ ≤ 2 * P ∧ 4 * P - m - 1 - 2 * P < a + b ∧ b ≤ 2 * P ∧ σ ≤ rQQ ∧
    Coarse c12' pc ∧ Coarse c21' qc ∧ c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧
    4 * P - m - 1 - 2 * P ≤ (2 * P - b) + pc + qc ∧ C5 cB nB ∧ cB + rQQ ≤ (2 * P - b) + σ + c21' ∧
    (0 < (2 * P - b) + pc → 4 * P - m - 1 < 2 * P + pc + nB) ∧
    2 * P + 2 * (0 + ((2 * P - b) + σ)) + 2 * P ≤ 4 * P + (0 + (2 * P + a))

lemma pow2_core_big {m P rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hm : 9 ≤ m)
    (h : Pow2Facts m P rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨hPm, hlo, hhi, hab, g2, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  unfold Coarse at f8 f9
  unfold C5 at f13
  omega

lemma pow2_core_6 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : Pow2Facts 6 32 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨hPm, hlo, hhi, hab, g2, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  unfold Coarse at f8 f9
  unfold C5 at f13
  omega

lemma pow2_core_7 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : Pow2Facts 7 64 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨hPm, hlo, hhi, hab, g2, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  unfold Coarse at f8 f9
  unfold C5 at f13
  omega

lemma pow2_core_8 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : Pow2Facts 8 128 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨hPm, hlo, hhi, hab, g2, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  unfold Coarse at f8 f9
  unfold C5 at f13
  omega

lemma pow2_core {m P rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hm : 6 ≤ m) (hP : P = 2 ^ (m - 1))
    (h : Pow2Facts m P rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  rcases Nat.lt_or_ge m 9 with h9 | h9
  · interval_cases m
    · rw [show (2 : ℕ) ^ (6 - 1) = 32 by norm_num] at hP; subst hP; exact pow2_core_6 h
    · rw [show (2 : ℕ) ^ (7 - 1) = 64 by norm_num] at hP; subst hP; exact pow2_core_7 h
    · rw [show (2 : ℕ) ^ (8 - 1) = 128 by norm_num] at hP; subst hP; exact pow2_core_8 h
  · exact pow2_core_big h9 h

/-- **The powers-of-two step** for `m ≥ 6`: `M(2^{m+1}) ≤ 2^{m+2} − m − 2`, from `M(2^m) ≤ 2^{m+1} − m − 1` and
`M(2^{m−1}) ≤ 2^m − m`, by the master step. -/
theorem pow2_step [Infinite K] {m : ℕ} (hm : 6 ≤ m)
    (H1 : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)), crk M = 2 ^ m →
      ncrk M + m + 1 ≤ 2 ^ (m + 1))
    (H2 : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)), crk M = 2 ^ (m - 1) →
      ncrk M + m ≤ 2 ^ m)
    {n1 n2 : Type} [Fintype n1] [Fintype n2] (L : Submodule K (Matrix n1 n2 K)) (hr : crk L = 2 ^ (m + 1)) :
    ncrk L + (m + 1) + 1 ≤ 2 ^ (m + 2) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (m - 1) := ⟨_, rfl⟩
  have e0 : 2 ^ m = 2 * P := by rw [hP, ← pow_succ', show m - 1 + 1 = m by omega]
  have e1 : 2 ^ (m + 1) = 4 * P := by rw [pow_succ, e0]; ring
  have e2 : 2 ^ (m + 2) = 8 * P := by rw [pow_succ, e1]; ring
  have e0' : 2 ^ (m - 1 + 1) = 2 * P := by rw [show m - 1 + 1 = m by omega, e0]
  have hPm : m + 26 ≤ P := by rw [hP]; exact two_pow_ge hm
  by_contra hcon
  rw [e2] at hcon
  have hN : crk L + (4 * P - m - 1) ≤ ncrk L := by rw [hr, e1]; omega
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      4 * P - m - 1 ≤ ncrk M → 2 * P ≤ crk M := by
    intro p q _ _ M hM
    by_contra h
    have := ncrk_lt_pow2 (j := m) (by omega) M (by omega)
    omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN hmin
  rw [hr, e1] at s1 s11 s12
  have e3 : rQ = 2 * P := by
    by_contra h
    have := realized_lt_pow2 (j := m) (by omega) s3 (by omega)
    omega
  subst e3
  have e4 : rR = 2 * P := by omega
  have t3 : nQ + m + 1 ≤ 4 * P := by
    obtain ⟨p', q', _, _, M', hc, hn⟩ := s3
    rw [← hn, ← e1]; exact H1 p' q' M' (by omega)
  have c9 := realized_coarse s9
  unfold Coarse at c9
  have e5 : c12 = 0 := by omega
  have e6 : p = 0 := by omega
  have e7 : k2 = 2 * P := by
    by_contra h
    have := realized_lt_pow2 (j := m) (by omega) s10 (by omega)
    omega
  have e8 : qs = 4 * P - m - 1 := by omega
  subst e4 e5 e6 e7 e8
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  have hlo : P - 1 ≤ rQQ := by
    by_contra h
    have := realized_below_pow2 (j := m - 1) (by omega) g1 (by omega)
    rw [e0'] at this
    omega
  have hhi : rQQ ≤ P := by
    by_contra h
    have := realized_lt_pow2 (j := m - 1) (by omega) g3 (by omega)
    rw [e0'] at this
    omega
  have hab : (rQQ = P - 1 ∧ a + b + m ≤ 2 * P + 3) ∨ (rQQ = P ∧ a + b + m ≤ 2 * P) := by
    rcases Nat.lt_or_ge rQQ P with h | h
    · left
      have := realized_pow2_add_one (j := m - 1) (by omega) g3 (by omega)
      rw [e0'] at this
      omega
    · right
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge cR P with h' | h'
      · have := realized_lt_pow2 (j := m - 1) (by omega) g3 (by omega)
        rw [e0'] at this
        omega
      · obtain ⟨p', q', _, _, M', hc, hn⟩ := g3
        rw [← hn, ← e0]; exact H2 p' q' M' (by omega)
  exact pow2_core hm hP ⟨hPm, hlo, hhi, hab, g2, g4, g5, g6, g7, realized_coarse g8, realized_coarse g9, g10, g11,
    g12, realized_c5 g13, g14, g15, g16⟩

/-- **`M(2^m) ≤ 2^{m+1} − m − 1`** for every `m ≥ 5`, over every infinite field. -/
theorem pow2_all [Infinite K] : ∀ m, 5 ≤ m → ∀ (p q : Type) [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)), crk M = 2 ^ m → ncrk M + m + 1 ≤ 2 ^ (m + 1) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p q _ _ M hM
  rcases (show m = 5 ∨ m = 6 ∨ 7 ≤ m by omega) with rfl | rfl | h7
  · have := special_32 M (by rw [hM]; norm_num)
    rw [show (2 : ℕ) ^ (5 + 1) = 64 by norm_num]
    omega
  · have := special_64 M (by rw [hM]; norm_num)
    rw [show (2 : ℕ) ^ (6 + 1) = 128 by norm_num]
    omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := pow2_step (m := m') (by omega) (fun p' q' _ _ M' h => ih m' (by omega) (by omega) p' q' M' h)
      (fun p' q' _ _ M' h => by
        have := ih (m' - 1) (by omega) (by omega) p' q' M' h
        rw [show m' - 1 + 1 = m' by omega] at this
        omega) M hM
    rwa [show m' + 1 + 1 = m' + 2 by omega]

/-- **Theorem 1.2(2), powers of two**, over every infinite field, with no named premise. -/
theorem pow2Bound [Infinite K] : Pow2Bound K := fun _ _ _ _ L e he h => pow2_all e he _ _ L h

/-- **Theorem 1.2(2), powers of two**, for Paper III's `M(r)`, with no named premise. -/
theorem mmaxPow2Bound : MmaxPow2Bound := by
  intro e he
  have h : Mmax (2 ^ e) ≤ 2 ^ (e + 1) - (e + 1) := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
    have := pow2_all e he m n L hc
    omega
  have h2 : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
  omega

end PaperVII
