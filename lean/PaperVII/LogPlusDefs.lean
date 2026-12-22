/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Log

/-!
# Theorem 1.3 and Proposition 1.4: definitions of the finite checks

* `lg2 n = ⌊log₂ n⌋` computed by halving (`lg2_eq`), `T3 t = 2t − ⌊log₂ t⌋ − 1` (the bound of Theorem 1.3) and the
  table `Ufin` of upper bounds on `M(t)` used in Section 5 of the paper (`T3` and `Ufin` are the paper's `T` and `U`):
  the values `U(t)` for `t ≤ 28`, `T(t) − 1` at the seventeen exceptional ranks `29 ≤ t ≤ 127`, and `T(t)` otherwise.
* `exclOK U r N`: the exclusion criterion of Lemma 5.1 as a Boolean check. It enumerates every tuple
  `(r_Q, r_R, q, c, p*, j, q*)` that the master step allows for a space of commutative rank `r` with
  `ncrk ≥ r + N`, given the bounds `U` below `r`, and every admissible `r_{Q_Q}`, and checks the contradiction.
* `certOK t`: either the inherited bound `inh t` (from the version-2 results, the Paper VI record and doubling) is at
  most `Ufin t`, or
  `exclOK` excludes `ncrk ≥ Ufin t + 1`.

All functions are written for evaluation by the kernel (`decide +kernel`); their soundness is proved in
`PaperVII.Excl` and `PaperVII.LogPlusTable`.
-/

namespace PaperVII

/-! ### Arithmetic -/

/-- `⌊log₂ n⌋` by halving, with fuel `f`. -/
def lg2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else lg2f f (n / 2) + 1

/-- `⌊log₂ n⌋` by halving (`lg2_eq`). -/
def lg2 (n : ℕ) : ℕ := lg2f n n

theorem lg2f_eq : ∀ (f n : ℕ), n ≤ f → lg2f f n = Nat.log 2 n
  | 0, n, h => by
    have : n = 0 := by omega
    subst this
    simp [lg2f]
  | f + 1, n, h => by
    unfold lg2f
    by_cases hn : n < 2
    · simp only [hn, ↓reduceIte]
      exact (Nat.log_of_lt hn).symm
    · simp only [hn, ↓reduceIte]
      rw [lg2f_eq f (n / 2) (by omega), Nat.log_of_one_lt_of_le (b := 2) (n := n) (by decide) (by omega)]

theorem lg2_eq (n : ℕ) : lg2 n = Nat.log 2 n := lg2f_eq n n le_rfl

/-- The bound of Theorem 1.3: `T(t) = 2t − ⌊log₂ t⌋ − 1`. -/
def T3 (t : ℕ) : ℕ := 2 * t - lg2 t - 1

/-- The values `U(t)` for `t ≤ 28` in Section 5 of the paper (for `t ≤ 13`, the exact values of `M(t)` known from
Paper VI; only the upper bounds are used, and they are proved here or in the included records). -/
def U28 : List ℕ :=
  [0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 24, 26, 28, 29, 31, 33, 36, 37, 39, 40, 43, 44, 46, 48, 52]

/-- The ranks `29 ≤ t ≤ 127` at which `U(t) = T(t) − 1`, as a bitmask:
`31, 35, 39, 40, 47, 51, 53, 55, 63, 71, 79, 81, 95, 103, 107, 111, 127`. -/
def excMask : ℕ :=
  2 ^ 31 + 2 ^ 35 + 2 ^ 39 + 2 ^ 40 + 2 ^ 47 + 2 ^ 51 + 2 ^ 53 + 2 ^ 55 + 2 ^ 63 + 2 ^ 71 + 2 ^ 79 + 2 ^ 81 +
    2 ^ 95 + 2 ^ 103 + 2 ^ 107 + 2 ^ 111 + 2 ^ 127

/-- The table of upper bounds of Section 5: `U28` for `t ≤ 28`, `T(t)` minus one at the exceptional ranks up to
`127`, and `T(t)` for `t ≥ 128`. -/
def Ufin (t : ℕ) : ℕ :=
  if t ≤ 28 then U28.getD t 0 else if t ≤ 127 then T3 t - (excMask >>> t) % 2 else T3 t

/-! ### The exclusion criterion of Lemma 5.1 -/

/-- The first `m ≥ s` with `N ≤ U m`, searching at most `f` steps (`s + f` if there is none). -/
def firstGe (U : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | f + 1, s => if N ≤ U s then s else firstGe U N f (s + 1)

/-- The inner part of the criterion, for `j = k`, `q* = qs`, slack `D' = Δ'` and a value `rQQ = r_{Q_Q}`: if `rQQ` is
admissible (`1 ≤ rQQ`, `rQQ ≤ qs − k`, `qs − k ≤ U rQQ`, `rQQ < k` and `qs − k < U(k − rQQ)`), then `U(k − rQQ) < k`, and no pair `x, y ≤ k` has `g(x) + g(y) < S` and `U(x) + U(y) > qs − k`, where
`g(t) = 2t − U(t)` and `S = Sp − Sn = 2U(k − rQQ) − k − 2 rQQ + (2k − qs) + 2Δ'`. -/
def innerOK (U : ℕ → ℕ) (k qs D' rQQ : ℕ) : Bool :=
  !(Nat.ble 1 rQQ && Nat.ble rQQ (qs - k) && Nat.ble (qs - k) (U rQQ) && Nat.blt rQQ k &&
      Nat.blt (qs - k) (U (k - rQQ))) ||
    (Nat.blt (U (k - rQQ)) k &&
      (let Sp := 2 * U (k - rQQ) + 2 * k + 2 * D'
       let Sn := k + 2 * rQQ + qs
       let Ls := (List.range (k + 1)).filter (fun x => Nat.blt (2 * x - U x + Sn) Sp)
       Ls.all fun x => Ls.all fun y =>
         Nat.ble Sp (2 * x - U x + (2 * y - U y) + Sn) || Nat.ble (U x + U y) (qs - k)))

/-- **The exclusion criterion** (Lemma 5.1) for commutative rank `r` and `ncrk ≥ r + N`, given bounds `U` below
`r`: with `m₀ = min {m : U m ≥ N}`, every tuple `(rQ, rR, nQ, c12, p, k)` allowed by the master step satisfies
`1 ≤ k < nQ − p`, and `innerOK` holds for every `rQQ ≤ k`. -/
def exclOK (U : ℕ → ℕ) (r N : ℕ) : Bool :=
  let m0 := firstGe U N r 0
  Nat.ble 1 m0 &&
  (List.range' m0 (r / 2 + 1 - m0)).all fun rQ =>
  (List.range' rQ (r - rQ + 1 - rQ)).all fun rR =>
  (List.range' N (U rQ + 1 - N)).all fun nQ =>
  (List.range (rQ + 1)).all fun c12 =>
  (List.range' c12 (U c12 + 1 - c12)).all fun p =>
    !(Nat.ble p nQ && Nat.ble (m0 + 2 * c12 + rR) (r + p)) ||
    (List.range (rQ - c12 + 1)).all fun k =>
      !(Nat.ble k (nQ - p) && Nat.ble (nQ - p) (U k)) ||
      (Nat.ble 1 k && Nat.blt k (nQ - p) &&
        (List.range (k + 1)).all (innerOK U k (nQ - p) (r + p - (rR + m0 + 2 * c12))))

/-! ### The certificate for ranks `t ≤ 255` -/

/-- Bounds for `t ≤ 32` from the version-2 record (`smallBound`, Theorem 1.2(2)) and the Paper VI record
(`M(10) ≤ 16`, `M(11) ≤ 17`). -/
def base32 : List ℕ :=
  [0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 24, 26, 28, 29, 31, 33, 36, 38, 40, 41, 43, 45, 46, 48, 52,
    53, 55, 57, 58]

/-- The inherited bound at rank `t`: the minimum of `base32` (for `t ≤ 32`), doubling `t + U(⌊t/2⌋)`,
Theorem 1.2(1) `2t − ⌊log₂ t⌋` (for `t ≥ 16`), Theorem 1.2(2) at `t = 64, 128`, and `2t`. -/
def inh (t : ℕ) : ℕ :=
  min (min (if t ≤ 32 then base32.getD t (2 * t) else 2 * t) (t + Ufin (t / 2)))
    (min (if 16 ≤ t then 2 * t - lg2 t else 2 * t) (if t = 64 ∨ t = 128 then T3 t else 2 * t))

/-- The certificate at rank `t`: the inherited bound suffices, or `ncrk ≥ Ufin t + 1` is excluded. -/
def certOK (t : ℕ) : Bool := Nat.ble (inh t) (Ufin t) || exclOK Ufin t (Ufin t + 1 - t)

end PaperVII
