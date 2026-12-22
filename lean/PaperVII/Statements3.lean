/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.StatementsField

/-!
# Statements of Theorem 1.3 and Proposition 1.4

New in version 3 of this record. The definitions of `crk`, `ncrk`, `Mmax`, `crkBar`, `rankBar` and
`PaperIII.sliceRank` are those of `PaperVII.Statements` and `PaperVII.StatementsField`. The bound of Theorem 1.3,
`2r − ⌊log₂ r⌋ − 1`, is written without truncated subtraction as `x + ⌊log₂ r⌋ + 1 ≤ 2r`.

* `LogPlusOneBound K`, `MmaxLogPlusOneBound`, `LogPlusOneBoundField` (**Theorem 1.3**: over `K`, for Paper III's
  `M(r)`, and over every field with the slice-rank form);
* `SmallDrops K`, `MmaxSmallDrops`, `SmallDropsField` (**Proposition 1.4**, with its consequences; the exponent `j`
  of `2^j − 1` is the paper's `m`).

For an infinite field `K` these are the paper's statements. For a finite `K`, the `crk` of TensorRanksII is a
maximum over `K`-points rather than the paper's generic rank (see the field caveat in `PaperVII.Statements`); the
forms over every field, with `r = crk(L_{F̄})`, are `LogPlusOneBoundField` and `SmallDropsField`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- **Theorem 1.3** over `K`: `ncrk L ≤ 2r − ⌊log₂ r⌋ − 1` for `r = crk L ≥ 14` with `r ∉ {16, 20, 28}`. This is the
paper's statement for infinite `K` (for finite `K` see the module docstring and `LogPlusOneBoundField`). -/
def LogPlusOneBound (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), 14 ≤ crk L → crk L ≠ 16 →
    crk L ≠ 20 → crk L ≠ 28 → ncrk L + Nat.log 2 (crk L) + 1 ≤ 2 * crk L

/-- **Theorem 1.3** for Paper III's `M(r)`. -/
def MmaxLogPlusOneBound : Prop :=
  ∀ r : ℕ, 14 ≤ r → r ≠ 16 → r ≠ 20 → r ≠ 28 → Mmax r + Nat.log 2 r + 1 ≤ 2 * r

/-- **Theorem 1.3** over every field `F` and for slice rank: `ncrk_F(L) ≤ 2r − ⌊log₂ r⌋ − 1` with `r = crk(L_{F̄})`,
and `SR_F(T) ≤ 2r − ⌊log₂ r⌋ − 1` with `r = max_{x ∈ F̄^a} rank M(x)`, for `r ≥ 14`, `r ∉ {16, 20, 28}`. -/
def LogPlusOneBoundField : Prop :=
  (∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
      14 ≤ crkBar L → crkBar L ≠ 16 → crkBar L ≠ 20 → crkBar L ≠ 28 →
        ncrk L + Nat.log 2 (crkBar L) + 1 ≤ 2 * crkBar L) ∧
    (∀ (F : Type) [Field F] (a b c : Type) [Fintype a] [Fintype b] [Fintype c] (T : a → b → c → F),
      14 ≤ rankBar T → rankBar T ≠ 16 → rankBar T ≠ 20 → rankBar T ≠ 28 →
        PaperIII.sliceRank T + Nat.log 2 (rankBar T) + 1 ≤ 2 * rankBar T)

/-- **Proposition 1.4** over `K`: `M(25) ≤ 44`, `M(31) ≤ 56`, `M(33) ≤ 60`, `M(34) ≤ 62`, `M(35) ≤ 63`,
`M(36) ≤ 66`, `M(38) ≤ 70`, `M(39) ≤ 71`, `M(40) ≤ 73`, the consequences `M(50) ≤ 94`, `M(51) ≤ 95`, `M(62) ≤ 118`,
and `M(2^j − 1) ≤ 2^{j+1} − j − 3` for every `j ≥ 5`. This is the paper's statement for infinite `K` (for finite `K`
see the module docstring and `SmallDropsField`). -/
def SmallDrops (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    ((crk L = 25 → ncrk L ≤ 44) ∧ (crk L = 31 → ncrk L ≤ 56) ∧ (crk L = 33 → ncrk L ≤ 60) ∧
      (crk L = 34 → ncrk L ≤ 62) ∧ (crk L = 35 → ncrk L ≤ 63) ∧ (crk L = 36 → ncrk L ≤ 66) ∧
      (crk L = 38 → ncrk L ≤ 70) ∧ (crk L = 39 → ncrk L ≤ 71) ∧ (crk L = 40 → ncrk L ≤ 73) ∧
      (crk L = 50 → ncrk L ≤ 94) ∧ (crk L = 51 → ncrk L ≤ 95) ∧ (crk L = 62 → ncrk L ≤ 118)) ∧
    ∀ j : ℕ, 5 ≤ j → crk L = 2 ^ j - 1 → ncrk L + j + 3 ≤ 2 ^ (j + 1)

/-- **Proposition 1.4** for Paper III's `M(r)`. -/
def MmaxSmallDrops : Prop :=
  (Mmax 25 ≤ 44 ∧ Mmax 31 ≤ 56 ∧ Mmax 33 ≤ 60 ∧ Mmax 34 ≤ 62 ∧ Mmax 35 ≤ 63 ∧ Mmax 36 ≤ 66 ∧ Mmax 38 ≤ 70 ∧
    Mmax 39 ≤ 71 ∧ Mmax 40 ≤ 73 ∧ Mmax 50 ≤ 94 ∧ Mmax 51 ≤ 95 ∧ Mmax 62 ≤ 118) ∧
  ∀ j : ℕ, 5 ≤ j → Mmax (2 ^ j - 1) + j + 3 ≤ 2 ^ (j + 1)

/-- **Proposition 1.4** for matrix spaces over every field `F`, with `r = crk(L_{F̄})`. -/
def SmallDropsField : Prop :=
  ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
    ((crkBar L = 25 → ncrk L ≤ 44) ∧ (crkBar L = 31 → ncrk L ≤ 56) ∧ (crkBar L = 33 → ncrk L ≤ 60) ∧
      (crkBar L = 34 → ncrk L ≤ 62) ∧ (crkBar L = 35 → ncrk L ≤ 63) ∧ (crkBar L = 36 → ncrk L ≤ 66) ∧
      (crkBar L = 38 → ncrk L ≤ 70) ∧ (crkBar L = 39 → ncrk L ≤ 71) ∧ (crkBar L = 40 → ncrk L ≤ 73) ∧
      (crkBar L = 50 → ncrk L ≤ 94) ∧ (crkBar L = 51 → ncrk L ≤ 95) ∧ (crkBar L = 62 → ncrk L ≤ 118)) ∧
    ∀ j : ℕ, 5 ≤ j → crkBar L = 2 ^ j - 1 → ncrk L + j + 3 ≤ 2 ^ (j + 1)

end PaperVII
