/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.PolyGeneral

/-!
# Theorem 1.1(3): the partition-rank bounds over a finite field

`prQuarter : PRQuarter F n a b`: for an `𝓜_d`-matrix `M` over a finite field `F` with `r = CR(M) ≥ 2` and
`MRk_F(M) = r`, `PR_F(M) ≤ 4r − (3/4) r^{1/4}` (`d = 2`) and `PR_F(M) ≤ 2^d r − (3/4) d r^{1/4}` (`d ≥ 3`).
It combines the named hypothesis `PaperIII_Thm13` ([Tom26c, Theorem 1.3(1)–(2)]) with `δ_M(r) ≥ (3/4) r^{1/4}`
(`deltaQuarter`, from `Base5` and `Base8`). Only the clause of `PaperIII_Thm13` for `r ≥ 2` (Theorem 1.3(2):
`PR_F(M) ≤ 4r − δ_M(r)` and `PR_F(M) ≤ 2^d r − d δ_M(r)`) is used, as in the paper; its clause for `r = 1` is not
needed. `prQuarter_final` (`Final.lean`) discharges `Base5` and `Base8` with `base5`, `base8`, so its only named
hypothesis is `PaperIII_Thm13`; `prQuarter_holds` has none, for `F, a, b : Type`.
-/

open scoped BigOperators
open MvPolynomial PaperIV

namespace PaperVII

/-- `δ_M(k) ≤ 2k`, so the natural-number subtractions below do not truncate. -/
lemma deltaM_le_two_mul (k : ℕ) : deltaM k ≤ 2 * k := by
  unfold deltaM
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} {n : Fin d → ℕ}
  {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Theorem 1.1(3), partition-rank bounds** (finite-field case, `MRk_F(M) = CR(M)`), from Paper III's
Theorem 1.3 (`PaperIII_Thm13`) and from `M(5) ≤ 7`, `M(8) ≤ 13` over every algebraically closed field `K : Type`. -/
theorem prQuarter (H : PaperIII_Thm13 F n a b)
    (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], PaperVI.Base5 K)
    (h8 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base8 K) : PRQuarter F n a b := by
  intro M hM hk hmrk
  have hδ := deltaQuarter h5 h8 (CR M) hk
  have hle := deltaM_le_two_mul (CR M)
  obtain ⟨-, h2⟩ := H M hM
  obtain ⟨hd2, hd3⟩ := h2 hk hmrk
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h : (PR M : ℝ) ≤ ((4 * CR M - deltaM (CR M) : ℕ) : ℝ) := by exact_mod_cast hd2 hd
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  · have h2d : 2 * d ≤ 2 ^ d := (two_mul_lt_two_pow hd).le
    have hdd : d * deltaM (CR M) ≤ 2 ^ d * CR M :=
      calc d * deltaM (CR M) ≤ d * (2 * CR M) := Nat.mul_le_mul_left d hle
        _ = (2 * d) * CR M := by ring
        _ ≤ 2 ^ d * CR M := Nat.mul_le_mul_right _ h2d
    have h : (PR M : ℝ) ≤ ((2 ^ d * CR M - d * deltaM (CR M) : ℕ) : ℝ) := by exact_mod_cast hd3 hd
    rw [Nat.cast_sub hdd] at h
    push_cast at h
    have hm := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) d)
    have key : (3 / 4 : ℝ) * (d : ℝ) * (CR M : ℝ) ^ (1 / 4 : ℝ) =
        (d : ℝ) * (3 / 4 * (CR M : ℝ) ^ (1 / 4 : ℝ)) := by ring
    rw [key]
    linarith

end PaperVII
