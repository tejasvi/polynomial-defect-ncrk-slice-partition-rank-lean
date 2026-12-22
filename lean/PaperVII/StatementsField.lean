/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Statements
import PaperIII.SliceRank

/-!
# Paper VII: the statements over every field and for slice rank

The paper states Theorems 1.1 and 1.2 for matrix spaces over an arbitrary field `F`, with `r` the commutative rank
over the algebraic closure, and for the slice rank of order-3 tensors over `F`. This module states these forms;
`EveryField.lean` proves them. The definitions of `bc` (base change), `pencil`, `genRank` and `sliceRank` are those of
the vendored Paper III record (namespace `PaperIII`).

* `crkBar L = crk(L_{F̄})`: the commutative rank of the base change of `L ⊆ Mat(F)` to `F̄ = AlgebraicClosure F`
  (the paper's `crk(L)`); `ncrk L` is the minimal compression size over `F` (the paper's `ncrk_F(L)`).
* `rankBar T = max_{x ∈ F̄^a} rank M(x)`, for the slice pencil `M(x) = ∑ᵢ xᵢ T_{i,·,·}` of an order-3 tensor `T` over
  `F` (the paper's `r` for tensors); `PaperIII.sliceRank T` is `SR_F(T)`.
* `DefectBoundField c α`, `SliceDefectBound c α`: `ncrk_F(L) ≤ 2r − c r^α` and `SR_F(T) ≤ 2r − c r^α` for `r ≥ 1`,
  over every field `F : Type`.
* `PolyDefectField` (**Theorem 1.1(1)**, both forms with one constant `c(α)`); Theorem 1.1(2) is
  `DefectBoundField (3/4) (1/4)`, `SliceDefectBound (3/4) (1/4)` and the same with `(4/5) (1/5)`.
* `LogBoundField` (**Theorem 1.2(1)**, both forms).
* `SmallBoundsField`, `Pow2BoundField` (**Theorem 1.2(2)** for matrix spaces over every field).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- `crk(L_{F̄})`: the commutative rank of the base change of `L` to the algebraic closure of `F`. -/
noncomputable def crkBar {F : Type} [Field F] {m n : Type} [Fintype n] (L : Submodule F (Matrix m n F)) : ℕ :=
  crk (PaperIII.bc (AlgebraicClosure F) L)

/-- `max_{x ∈ F̄^a} rank M(x)` for the slice pencil `M(x) = ∑ᵢ xᵢ T_{i,·,·}` of an order-3 tensor over `F`. -/
noncomputable def rankBar {F : Type} [Field F] {a b c : Type} [Fintype a] [Fintype c] (T : a → b → c → F) : ℕ :=
  PaperIII.genRank (AlgebraicClosure F) T

/-- `ncrk_F(L) ≤ 2r − c r^α` with `r = crk(L_{F̄}) ≥ 1`, for every field `F : Type` and every matrix space over `F`. -/
def DefectBoundField (c α : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
    1 ≤ crkBar L → (ncrk L : ℝ) ≤ 2 * (crkBar L : ℝ) - c * (crkBar L : ℝ) ^ α

/-- `SR_F(T) ≤ 2r − c r^α` with `r = max_{x ∈ F̄^a} rank M(x) ≥ 1`, for every field `F : Type` and every order-3
tensor `T` over `F`. -/
def SliceDefectBound (c α : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (a b c' : Type) [Fintype a] [Fintype b] [Fintype c'] (T : a → b → c' → F),
    1 ≤ rankBar T → (PaperIII.sliceRank T : ℝ) ≤ 2 * (rankBar T : ℝ) - c * (rankBar T : ℝ) ^ α

/-- **Theorem 1.1(1)** over every field `F` and for slice rank: for every `0 < α < log₂(6/5)` there is `c > 0`, the
same for every field and for both forms. -/
def PolyDefectField : Prop :=
  ∀ α : ℝ, 0 < α → α < alphaStar → ∃ c : ℝ, 0 < c ∧ DefectBoundField c α ∧ SliceDefectBound c α

/-- **Theorem 1.2(1)** over every field `F` and for slice rank: `ncrk_F(L) ≤ 2r − ⌊log₂ r⌋` and
`SR_F(T) ≤ 2r − ⌊log₂ r⌋` for `r ≥ 16`. -/
def LogBoundField : Prop :=
  (∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
      16 ≤ crkBar L → ncrk L + Nat.log 2 (crkBar L) ≤ 2 * crkBar L) ∧
    (∀ (F : Type) [Field F] (a b c : Type) [Fintype a] [Fintype b] [Fintype c] (T : a → b → c → F),
      16 ≤ rankBar T → PaperIII.sliceRank T + Nat.log 2 (rankBar T) ≤ 2 * rankBar T)

/-- **Theorem 1.2(2), the five small bounds**, for matrix spaces over every field `F`, with `r = crk(L_{F̄})`. -/
def SmallBoundsField : Prop :=
  ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
    (crkBar L = 18 → ncrk L ≤ 31) ∧ (crkBar L = 24 → ncrk L ≤ 43) ∧ (crkBar L = 26 → ncrk L ≤ 46) ∧
      (crkBar L = 30 → ncrk L ≤ 55) ∧ (crkBar L = 32 → ncrk L ≤ 58)

/-- **Theorem 1.2(2), powers of two**, for matrix spaces over every field `F`: `ncrk_F(L) ≤ 2^{e+1} − e − 1` whenever
`crk(L_{F̄}) = 2^e`, `e ≥ 5`. -/
def Pow2BoundField : Prop :=
  ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)) (e : ℕ), 5 ≤ e →
    crkBar L = 2 ^ e → ncrk L + e + 1 ≤ 2 ^ (e + 1)

end PaperVII
