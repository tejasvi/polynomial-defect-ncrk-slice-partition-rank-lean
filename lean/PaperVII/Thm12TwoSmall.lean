/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogMain

/-!
# Theorem 1.2(2): the five small bounds

`smallBounds : SmallBounds K` over every infinite field `K`: `M(18) ≤ 31`, `M(24) ≤ 43`, `M(26) ≤ 46`,
`M(30) ≤ 55` and `M(32) ≤ 58`, with no named premise; `mmaxSmallBounds` is the same for Paper III's `M(r)`.

Each bound is proved as in the paper (`special_18` … `special_32`): the master step (`master_step`, which carries
Proposition 2.2) is applied with the table `smallBound` of `SmallRanks.lean` for the smaller ranks. The integer
inequalities of the conclusion are contradicted by linear arithmetic after a case split on `r_{Q_Q}`, using the
exact table at `r_{Q_Q}` and at `k − r_{Q_Q}`, and coarse bounds elsewhere (`Coarse`, `C5`).

The module also proves the coarse bounds for every space (`ncrk_c5`, `ncrk_coarse`), from the table below rank `32`
and from `Ulog` above.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- The coarse bound: the defect `2c − n` is `≥ 1` for `c ≥ 1` (with `n ≤ 4` for `c ≤ 3`) and `≥ 2` for `c ≥ 4`. -/
def Coarse (c n : ℕ) : Prop :=
  (c = 0 ∧ n = 0) ∨ (1 ≤ c ∧ c ≤ 3 ∧ n + 1 ≤ 2 * c ∧ n ≤ 4) ∨ (4 ≤ c ∧ n + 2 ≤ 2 * c)

/-- The finer coarse bound: the defect `2c − n` is `≥ 1`, `≥ 2`, `≥ 3`, `≥ 4` for `c ≥ 1, 3, 7, 11`. -/
def C5 (c n : ℕ) : Prop :=
  (c = 0 ∧ n = 0) ∨ (1 ≤ c ∧ c ≤ 2 ∧ n + 1 ≤ 2 * c) ∨ (3 ≤ c ∧ c ≤ 6 ∧ n + 2 ≤ 2 * c) ∨
    (7 ≤ c ∧ c ≤ 10 ∧ n + 3 ≤ 2 * c) ∨ (11 ≤ c ∧ n + 4 ≤ 2 * c)

lemma smallBound_c5 {c n : ℕ} (hc : c ≤ 31) (h : n ≤ smallBound c) : C5 c n := by
  have hv := smallBound_values
  unfold C5
  interval_cases c <;> omega

lemma coarse_of_c5 {c n : ℕ} (h : C5 c n) : Coarse c n := by
  unfold C5 at h; unfold Coarse; omega

variable {K : Type*} [Field K]

/-- `C5 (crk M) (ncrk M)` for every space over an infinite field. -/
lemma ncrk_c5 [Infinite K] {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) :
    C5 (crk M) (ncrk M) := by
  rcases Nat.lt_or_ge (crk M) 32 with h | h
  · exact smallBound_c5 (by omega) (ncrk_le_smallBound M (by omega))
  · have h1 := ncrk_le_Ulog M
    rw [Ulog_of_ge (by omega)] at h1
    have h2 : 5 ≤ Nat.log 2 (crk M) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h)
    have h3 := log_lt_self (t := crk M) (by omega)
    unfold C5; omega

lemma ncrk_coarse [Infinite K] {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) :
    Coarse (crk M) (ncrk M) :=
  coarse_of_c5 (ncrk_c5 M)

lemma realized_c5 [Infinite K] {c s : ℕ} (h : Realized K c s) : C5 c s := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact ncrk_c5 M

lemma realized_coarse [Infinite K] {c s : ℕ} (h : Realized K c s) : Coarse c s :=
  coarse_of_c5 (realized_c5 h)

lemma realized_table [Infinite K] {c s : ℕ} (h : Realized K c s) (hc : c ≤ 31) : s ≤ smallBound c := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact ncrk_le_smallBound M hc

/-- `rmin ≤ crk M` whenever `N ≤ ncrk M` and the table below `rmin` stays below `N`. -/
lemma rmin_small [Infinite K] {N rmin : ℕ} (h1 : 1 ≤ rmin) (h32 : rmin ≤ 32) (hlt : smallBound (rmin - 1) < N)
    {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) (hM : N ≤ ncrk M) : rmin ≤ crk M := by
  by_contra h
  have e1 := ncrk_le_smallBound M (by omega)
  have e2 := smallBound_mono (s := crk M) (t := rmin - 1) (by omega) (by omega)
  omega

/-- The inner facts of the master step with exact table values at `r_{Q_Q}` and `k − r_{Q_Q}`. -/
def InnerFacts2 (r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ) : Prop :=
  qs - k ≤ smallBound rQQ ∧ rQQ ≤ qs - k ∧ 1 ≤ rQQ ∧ a + b ≤ smallBound (k - rQQ) ∧ cR + rQQ ≤ k ∧
    qs - k < a + b ∧ b ≤ k ∧ σ ≤ rQQ ∧ Coarse c12' pc ∧ Coarse c21' qc ∧ c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧
    qs - k ≤ (k - b) + pc + qc ∧ C5 cB nB ∧ cB + rQQ ≤ (k - b) + σ + c21' ∧
    (0 < (k - b) + pc → qs < k + pc + nB) ∧ rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a))

lemma innerFacts2_of [Infinite K] {r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hk : k ≤ 31)
    (g1 : Realized K rQQ (qs - k)) (g2 : 1 ≤ rQQ) (g3 : Realized K cR (a + b)) (g4 : cR + rQQ ≤ k)
    (g5 : qs - k < a + b) (g6 : b ≤ k) (g7 : σ ≤ rQQ) (g8 : Realized K c12' pc) (g9 : Realized K c21' qc)
    (g10 : c12' + c21' ≤ σ) (g11 : c12' + c21' ≤ b) (g12 : qs - k ≤ (k - b) + pc + qc) (g13 : Realized K cB nB)
    (g14 : cB + rQQ ≤ (k - b) + σ + c21') (g15 : 0 < (k - b) + pc → qs < k + pc + nB)
    (g16 : rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a))) :
    InnerFacts2 r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB :=
  ⟨realized_table g1 (by omega), realized_le g1, g2,
    (realized_table g3 (by omega)).trans (smallBound_mono (by omega) (by omega)), g4, g5, g6, g7,
    realized_coarse g8, realized_coarse g9, g10, g11, g12, realized_c5 g13, g14, g15, g16⟩

lemma inner2_18 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts2 18 9 9 0 0 9 14 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, hR, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  have hv := smallBound_values
  unfold Coarse at f8 f9; unfold C5 at f13
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

lemma inner2_24 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts2 24 12 12 0 0 12 20 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, hR, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  have hv := smallBound_values
  unfold Coarse at f8 f9; unfold C5 at f13
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

lemma inner2_26 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts2 26 13 13 0 0 13 21 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, hR, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  have hv := smallBound_values
  unfold Coarse at f8 f9; unfold C5 at f13
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

lemma inner2_30 {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts2 30 15 15 0 0 15 26 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, hR, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  have hv := smallBound_values
  unfold Coarse at f8 f9; unfold C5 at f13
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

lemma inner2_32 {qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hq : 27 ≤ qs ∧ qs ≤ 28)
    (h : InnerFacts2 32 16 16 0 0 16 qs rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, hR, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  have hv := smallBound_values
  have hr12 : rQQ ≤ 12 := by omega
  unfold Coarse at f8 f9; unfold C5 at f13
  interval_cases rQQ <;> (try simp only [Nat.reduceSub] at hR) <;> omega

/-- **`M(18) ≤ 31`** (Theorem 1.2(2)), by the master step with the table below `18`. -/
theorem special_18 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 18) : ncrk L ≤ 31 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 14 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 9) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have t3 := realized_table s3 (by omega)
  have c9 := realized_coarse s9
  have t10 := realized_table s10 (by omega)
  unfold Coarse at c9
  have e1 : rQ = 9 := by
    by_contra h
    have := smallBound_mono (s := rQ) (t := 8) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 9 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 9 := by
    by_contra h
    have := smallBound_mono (s := k2) (t := 8) (by omega) (by omega)
    omega
  have e6 : qs = 14 := by omega
  subst e2 e3 e4 e5 e6
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner2_18 (innerFacts2_of (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(24) ≤ 43`** (Theorem 1.2(2)), by the master step with the table below `24`. -/
theorem special_24 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 24) : ncrk L ≤ 43 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 20 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 12) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have t3 := realized_table s3 (by omega)
  have c9 := realized_coarse s9
  have t10 := realized_table s10 (by omega)
  unfold Coarse at c9
  have e1 : rQ = 12 := by
    by_contra h
    have := smallBound_mono (s := rQ) (t := 11) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 12 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 12 := by
    by_contra h
    have := smallBound_mono (s := k2) (t := 11) (by omega) (by omega)
    omega
  have e6 : qs = 20 := by omega
  subst e2 e3 e4 e5 e6
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner2_24 (innerFacts2_of (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(26) ≤ 46`** (Theorem 1.2(2)), by the master step with the table below `26`. -/
theorem special_26 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 26) : ncrk L ≤ 46 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 21 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 13) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have t3 := realized_table s3 (by omega)
  have c9 := realized_coarse s9
  have t10 := realized_table s10 (by omega)
  unfold Coarse at c9
  have e1 : rQ = 13 := by
    by_contra h
    have := smallBound_mono (s := rQ) (t := 12) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 13 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 13 := by
    by_contra h
    have := smallBound_mono (s := k2) (t := 12) (by omega) (by omega)
    omega
  have e6 : qs = 21 := by omega
  subst e2 e3 e4 e5 e6
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner2_26 (innerFacts2_of (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(30) ≤ 55`** (Theorem 1.2(2)), by the master step with the table below `30`. -/
theorem special_30 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 30) : ncrk L ≤ 55 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 26 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 15) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have t3 := realized_table s3 (by omega)
  have c9 := realized_coarse s9
  have t10 := realized_table s10 (by omega)
  unfold Coarse at c9
  have e1 : rQ = 15 := by
    by_contra h
    have := smallBound_mono (s := rQ) (t := 14) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 15 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 15 := by
    by_contra h
    have := smallBound_mono (s := k2) (t := 14) (by omega) (by omega)
    omega
  have e6 : qs = 26 := by omega
  subst e2 e3 e4 e5 e6
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner2_30 (innerFacts2_of (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(32) ≤ 58`** (Theorem 1.2(2)), by the master step with the table below `32`. -/
theorem special_32 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 32) : ncrk L ≤ 58 := by
  classical
  by_contra hcon
  have hv := smallBound_values
  have hN : crk L + 27 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 16) fun _ _ _ _ M hM => rmin_small (by norm_num) (by norm_num) (by decide) M hM
  rw [hr] at s1 s11 s12
  have t3 := realized_table s3 (by omega)
  have c9 := realized_coarse s9
  have t10 := realized_table s10 (by omega)
  unfold Coarse at c9
  have e1 : rQ = 16 := by
    by_contra h
    have := smallBound_mono (s := rQ) (t := 15) (by omega) (by omega)
    omega
  subst e1
  have e2 : rR = 16 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 16 := by
    by_contra h
    have := smallBound_mono (s := k2) (t := 15) (by omega) (by omega)
    omega
  have e6 : 27 ≤ qs ∧ qs ≤ 28 := by omega
  subst e2 e3 e4 e5
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner2_32 e6 (innerFacts2_of (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **Theorem 1.2(2), the five small bounds**, over every infinite field, with no named premise. -/
theorem smallBounds [Infinite K] : SmallBounds K := fun _ _ _ _ L =>
  ⟨special_18 L, special_24 L, special_26 L, special_30 L, special_32 L⟩

/-- **Theorem 1.2(2), the five small bounds**, for Paper III's `M(r)`, with no named premise. -/
theorem mmaxSmallBounds : MmaxSmallBounds := by
  have key : ∀ r b : ℕ, (∀ (K : Type) [Field K] [IsAlgClosed K] (m n : Type) [Fintype m] [Fintype n]
      (L : Submodule K (Matrix m n K)), crk L = r → ncrk L ≤ b) → Mmax r ≤ b := by
    intro r b h
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
    exact h K m n L hc
  exact ⟨key 18 31 fun _ _ _ _ _ _ _ L h => special_18 L h, key 24 43 fun _ _ _ _ _ _ _ L h => special_24 L h,
    key 26 46 fun _ _ _ _ _ _ _ L h => special_26 L h, key 30 55 fun _ _ _ _ _ _ _ L h => special_30 L h,
    key 32 58 fun _ _ _ _ _ _ _ L h => special_32 L h⟩

end PaperVII
