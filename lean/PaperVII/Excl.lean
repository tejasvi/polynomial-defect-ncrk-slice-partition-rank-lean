/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogPlusDefs
import PaperVII.SmallRanks

/-!
# Lemma 5.1: soundness of the exclusion criterion

`excl_sound`: if `exclOK U r N` holds and `U` bounds `M(t)` for `t < r` (monotone, `U 0 = 0`, `U t ≤ 2t`), then every
space of commutative rank `r` has `ncrk < r + N`. The proof applies the master step (`master_step`, Steps 1–3 of the
proof of Theorem 1.1) with `r_min = m₀ = min {m : U m ≥ N}`; every tuple it produces is one of those enumerated by
`exclOK`, and `chain` (Lemma 5.1's inequality `g(c₁₂') + g(arg) < S`: lines 1–3 of the chain in Step 3 of
Section 3, in the form of line 3) turns the inner facts into a pair that `innerOK` excludes.

Differences from the paper's Lemma 5.1 (each is sound; see `excl_sound`):
1. `ncrk ≥ r + N` is excluded in one step; the paper excludes `ncrk = r + N` one value at a time (at `r = 40`, the one
   exclusion `ncrk ≥ 74` replaces the paper's two). The master step only needs `crk L + N ≤ ncrk L`.
2. The inequality `p* + 2q* ≥ 2r_Q − Δ_Q` and the clause "`c = 0` forces `j = r_Q`" are not used, so a superset of the
   paper's tuples is enumerated.
3. The pair test is `U(c₁₂') + U(cB) ≤ q* − j`; the strict inequality `q* < j + p_c + n_B` comes from
   Proposition 2.2(2) (in `StepConcl`).
4. The second member of the pair is `cB = crk B̂' ≤ arg` (the sharper form of Proposition 2.2(2) in `master_step`).
5. Admissibility of `r_{Q_Q}` adds the derived conditions `1 ≤ r_{Q_Q} ≤ q* − j` and `r_{Q_Q} < j`.
6. `U` is assumed monotone below `r` (the paper uses the monotonicity of `M`); `Ufin` is monotone (`Ufin_mono`).
7. `U t ≤ 2t` and `U 0 = 0` replace the paper's `U t ≤ 2t − 1`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-! ### The search for `m₀` -/

theorem firstGe_le (U : ℕ → ℕ) (N : ℕ) : ∀ (f s : ℕ), firstGe U N f s ≤ s + f
  | 0, s => by simp [firstGe]
  | f + 1, s => by
    unfold firstGe
    by_cases hs : N ≤ U s
    · simp only [hs, ↓reduceIte]
      omega
    · simp only [hs, ↓reduceIte]
      have := firstGe_le U N f (s + 1)
      omega

theorem lt_of_lt_firstGe (U : ℕ → ℕ) (N : ℕ) : ∀ (f s t : ℕ), s ≤ t → t < firstGe U N f s → U t < N
  | 0, s, t, h1, h2 => by
    simp only [firstGe] at h2
    omega
  | f + 1, s, t, h1, h2 => by
    unfold firstGe at h2
    by_cases hs : N ≤ U s
    · simp only [hs, ↓reduceIte] at h2
      omega
    · simp only [hs, ↓reduceIte] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · omega
      · exact lt_of_lt_firstGe U N f (s + 1) t (by omega) h2

/-! ### The arithmetic of Lemma 5.1 -/

/-- **The chain of Step 3** (lines 1–3, in the form of line 3), with the bounds `U` in place of `M`: the inner facts of
the master step, `a + b ≤ U(k − r_{Q_Q}) < k`, `p_c ≤ U(c₁₂')`, `n_B ≤ U(cB)` (where `cB = crk B̂' ≤ arg`) and
`U t ≤ 2t` give `c₁₂', cB ≤ k`, `g(c₁₂') + g(cB) < S` and `U(c₁₂') + U(cB) > q* − k`, where `S = Sp − Sn` as in
`innerOK`. -/
theorem chain {r rmin rR p c12 k qs rQQ a b σ c12' c21' pc cB nB Ux Uy UkR : ℕ}
    (g6 : b ≤ k) (g7 : σ ≤ rQQ) (g10 : c12' + c21' ≤ σ)
    (g11 : c12' + c21' ≤ b) (g14 : cB + rQQ ≤ (k - b) + σ + c21') (g15 : 0 < (k - b) + pc → qs < k + pc + nB)
    (g16 : rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a)))
    (hab : a + b ≤ UkR) (hUk : UkR < k) (hpc : pc ≤ Ux) (hnB : nB ≤ Uy) (hUx : Ux ≤ 2 * c12')
    (hUy : Uy ≤ 2 * cB) (hs11 : rmin + 2 * c12 + rR ≤ r + p) (hk : k < qs) :
    c12' ≤ k ∧ cB ≤ k ∧
      (2 * c12' - Ux) + (2 * cB - Uy) + (k + 2 * rQQ + qs) < 2 * UkR + 2 * k + 2 * (r + p - (rR + rmin + 2 * c12)) ∧
      qs - k < Ux + Uy := by
  have hb : 0 < (k - b) + pc := by omega
  have h15 := g15 hb
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The inner check: for an admissible `r_{Q_Q}`, `innerOK` gives `U(k − r_{Q_Q}) < k` and excludes every pair
`x, y ≤ k` with `g(x) + g(y) < S` and `U(x) + U(y) > q* − k`. -/
theorem innerOK_spec {U : ℕ → ℕ} {k qs D' rQQ : ℕ} (h : innerOK U k qs D' rQQ = true) (h1 : 1 ≤ rQQ)
    (h2 : rQQ ≤ qs - k) (h3 : qs - k ≤ U rQQ) (h4 : rQQ < k) (h5 : qs - k < U (k - rQQ)) :
    U (k - rQQ) < k ∧ ∀ x y, x ≤ k → y ≤ k →
      (2 * x - U x) + (2 * y - U y) + (k + 2 * rQQ + qs) < 2 * U (k - rQQ) + 2 * k + 2 * D' →
      U x + U y ≤ qs - k := by
  unfold innerOK at h
  have hadm : (Nat.ble 1 rQQ && Nat.ble rQQ (qs - k) && Nat.ble (qs - k) (U rQQ) && Nat.blt rQQ k &&
      Nat.blt (qs - k) (U (k - rQQ))) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [hadm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hk, hall⟩ := h
  refine ⟨hk, fun x y hx hy hlt => ?_⟩
  dsimp only at hall
  rw [List.all_eq_true] at hall
  have hxL : x ∈ (List.range (k + 1)).filter
      (fun x => Nat.blt (2 * x - U x + (k + 2 * rQQ + qs)) (2 * U (k - rQQ) + 2 * k + 2 * D')) := by
    rw [List.mem_filter, List.mem_range, Nat.blt_eq]
    exact ⟨by omega, by omega⟩
  have hyL : y ∈ (List.range (k + 1)).filter
      (fun x => Nat.blt (2 * x - U x + (k + 2 * rQQ + qs)) (2 * U (k - rQQ) + 2 * k + 2 * D')) := by
    rw [List.mem_filter, List.mem_range, Nat.blt_eq]
    exact ⟨by omega, by omega⟩
  have hx' := List.all_eq_true.mp (hall x hxL) y hyL
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hx'
  omega

/-- `(!a || b) = true` and `a = true` give `b = true`. -/
theorem bool_imp {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha
  simpa using h

/-- **Lemma 5.1** (soundness of `exclOK`): if `exclOK U r N` holds, `U` bounds the non-commutative rank of every
space of commutative rank `c < r`, `U` is monotone below `r`, `U 0 = 0` and `U t ≤ 2t` below `r`, then every space
of commutative rank `r ≥ 1` has `ncrk < r + N`. -/
theorem excl_sound [Infinite K] {U : ℕ → ℕ} {r N : ℕ} (hr1 : 1 ≤ r)
    (hU : ∀ c s, c < r → Realized K c s → s ≤ U c) (hmono : ∀ s t, s ≤ t → t < r → U s ≤ U t)
    (h0 : U 0 = 0) (h2 : ∀ t, t < r → U t ≤ 2 * t) (h : exclOK U r N = true)
    {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) (hcrk : crk L = r) : ncrk L < r + N := by
  classical
  by_contra hcon
  have hN : crk L + N ≤ ncrk L := by omega
  unfold exclOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hm1, hall⟩ := h
  set m0 := firstGe U N r 0 with hm0
  have hm0r : m0 ≤ r := by have := firstGe_le U N r 0; omega
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)), N ≤ ncrk M → m0 ≤ crk M := by
    intro p q _ _ M hM
    by_contra hlt
    have hc : crk M < r := by omega
    have e1 := hU _ _ hc (realized M)
    have e2 := lt_of_lt_firstGe U N r 0 (crk M) (Nat.zero_le _) (by omega)
    omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN hmin
  rw [hcrk] at s1 s11 s12
  -- bounds on the outer tuple
  have hrQ : m0 ≤ rQ := by
    obtain ⟨_, _, _, _, M, hM1, hM2⟩ := s3
    have := hmin _ _ M (by omega)
    omega
  have hrQr : rQ < r := by omega
  have hnQ : nQ ≤ U rQ := hU _ _ hrQr s3
  have hcp : c12 ≤ p := realized_le s9
  have hpU : p ≤ U c12 := hU _ _ (by omega) s9
  have hkq : k ≤ qs := realized_le s10
  have hqU : qs ≤ U k := hU _ _ (by omega) s10
  -- the enumeration of `exclOK` contains this tuple
  have hA := List.all_eq_true.mp hall rQ (List.mem_range'_1.mpr ⟨hrQ, by omega⟩)
  have hB := List.all_eq_true.mp hA rR (List.mem_range'_1.mpr ⟨s2, by omega⟩)
  have hC := List.all_eq_true.mp hB nQ (List.mem_range'_1.mpr ⟨s5, by omega⟩)
  have hD := List.all_eq_true.mp hC c12 (List.mem_range.mpr (by omega))
  have hE := List.all_eq_true.mp hD p (List.mem_range'_1.mpr ⟨hcp, by omega⟩)
  have hF := bool_imp hE (by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨by omega, s11⟩)
  have hG := List.all_eq_true.mp hF k (List.mem_range.mpr (by omega))
  have hH := bool_imp hG (by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hH
  obtain ⟨⟨hk1, hkq'⟩, hinner⟩ := hH
  have hqs : nQ - p = qs := by omega
  rw [hqs] at hinner hkq'
  -- the inner facts of the master step
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13,
    g14, g15, g16⟩ := s12 hk1 hkq'
  have hcR : 1 ≤ cR := by
    by_contra hc0
    have hc : cR = 0 := by omega
    subst hc
    have := hU 0 (a + b) hr1 g3
    omega
  have hkr : k < r := by omega
  have hab : a + b ≤ U (k - rQQ) := (hU _ _ (by omega) g3).trans (hmono _ _ (by omega) (by omega))
  have hI := List.all_eq_true.mp hinner rQQ (List.mem_range.mpr (by omega))
  obtain ⟨hUk, hpair⟩ := innerOK_spec hI g2 (realized_le g1) (hU _ _ (by omega) g1) (by omega) (by omega)
  have hpc : pc ≤ U c12' := hU _ _ (by omega) g8
  have hcBk : cB < r := by omega
  have hnB : nB ≤ U cB := hU _ _ hcBk g13
  obtain ⟨hx, hy, hlt, hgt⟩ := chain g6 g7 g10 g11 g14 g15 g16 hab hUk hpc hnB (h2 _ (by omega))
    (h2 _ hcBk) s11 hkq'
  have := hpair c12' cB hx hy hlt
  omega

end PaperVII
