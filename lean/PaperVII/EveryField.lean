/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Final
import PaperVII.Thm12TwoPow
import PaperVII.StatementsField

/-!
# Theorems 1.1 and 1.2 over every field, and for slice rank

The transfer is Paper III's Lemma 2.1 without `PR_F`, as formalized in the vendored Paper III record: for an algebraic
extension `K/F`, `ncrk_K(L_K) = ncrk_F(L)` (`PaperIII.ncrk_bc_eq`). So a bound proved over the infinite field
`F̄ = AlgebraicClosure F` for `L_{F̄}` holds for `ncrk_F(L)`, with `r = crk(L_{F̄})` (`ncrk_eq_bc`). The slice-rank
forms follow from the covering step `SR_F(T) ≤ ncrk_F(M)` for the slice pencil `M` (`PaperIII.sliceRank_le_ncrk`) and
`max_{x ∈ F̄^a} rank M(x) = crk(M_{F̄})` (`PaperIII.genRank_eq_crk`), as in the paper.

* `polyDefectField : PolyDefectField` — **Theorem 1.1(1)**, both forms, one constant;
* `quarterField`, `fifthField` — **Theorem 1.1(2)**, both forms;
* `logBoundField : LogBoundField` — **Theorem 1.2(1)**, both forms;
* `smallBoundsField`, `pow2BoundField` — **Theorem 1.2(2)** for matrix spaces over every field.

All with no named premise.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- **Lemma 2.1 (transfer)**: `ncrk_F(L) = ncrk_{F̄}(L_{F̄})`. -/
lemma ncrk_eq_bc {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)) :
    ncrk L = ncrk (PaperIII.bc (AlgebraicClosure F) L) := by
  classical
  rw [← ncrk_eq_paperIII, ← ncrk_eq_paperIII]
  exact (PaperIII.ncrk_bc_eq L).symm

/-- The covering step and the identification of `r` for tensors: `SR_F(T) ≤ ncrk_F(M)` and
`max_{x ∈ F̄^a} rank M(x) = crk(M_{F̄})` for the slice pencil `M`. -/
lemma sliceRank_le_and_rankBar {F : Type} [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (T : a → b → c → F) :
    PaperIII.sliceRank T ≤ ncrk (PaperIII.pencil T) ∧ rankBar T = crkBar (PaperIII.pencil T) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← ncrk_eq_paperIII]
    exact PaperIII.sliceRank_le_ncrk T
  · unfold rankBar crkBar
    rw [← crk_eq_paperIII]
    exact PaperIII.genRank_eq_crk _ T

/-- A bound over every infinite field `K : Type` gives the bound over every field `F : Type` with `r = crk(L_{F̄})`. -/
lemma defectBoundField_of {c α : ℝ} (h : ∀ (K : Type) [Field K] [Infinite K], DefectBound K c α) :
    DefectBoundField c α := by
  intro F _ m n _ _ L hr
  rw [ncrk_eq_bc L]
  exact h (AlgebraicClosure F) m n (PaperIII.bc (AlgebraicClosure F) L) hr

/-- The slice-rank form of a bound over every field. -/
lemma sliceDefectBound_of {c α : ℝ} (h : DefectBoundField c α) : SliceDefectBound c α := by
  intro F _ a b c' _ _ _ T hr
  obtain ⟨h1, h2⟩ := sliceRank_le_and_rankBar T
  rw [h2] at hr ⊢
  have h3 := h F b c' (PaperIII.pencil T) hr
  have h4 : (PaperIII.sliceRank T : ℝ) ≤ (ncrk (PaperIII.pencil T) : ℝ) := by exact_mod_cast h1
  linarith

/-- **Theorem 1.1(1)** over every field `F : Type` and for slice rank, with one constant `c(α)` for both, and no named
premise. -/
theorem polyDefectField : PolyDefectField := by
  intro α hα0 hα
  obtain ⟨c, hc, hK⟩ := polyDefect α hα0 hα
  have hF := defectBoundField_of hK
  exact ⟨c, hc, hF, sliceDefectBound_of hF⟩

/-- **Theorem 1.1(2), `2r − (3/4) r^{1/4}`**, over every field and for slice rank, with no named premise. -/
theorem quarterField : DefectBoundField (3 / 4) (1 / 4) ∧ SliceDefectBound (3 / 4) (1 / 4) := by
  have hF : DefectBoundField (3 / 4) (1 / 4) := defectBoundField_of fun _ _ _ => quarterBound_final
  exact ⟨hF, sliceDefectBound_of hF⟩

/-- **Theorem 1.1(2), `2r − (4/5) r^{1/5}`**, over every field and for slice rank, with no named premise. -/
theorem fifthField : DefectBoundField (4 / 5) (1 / 5) ∧ SliceDefectBound (4 / 5) (1 / 5) := by
  have hF : DefectBoundField (4 / 5) (1 / 5) := defectBoundField_of fun _ _ _ => fifthBound
  exact ⟨hF, sliceDefectBound_of hF⟩

/-- **Theorem 1.2(1)** over every field and for slice rank, with no named premise. -/
theorem logBoundField : LogBoundField := by
  have hF : ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
      16 ≤ crkBar L → ncrk L + Nat.log 2 (crkBar L) ≤ 2 * crkBar L := by
    intro F _ m n _ _ L hr
    rw [ncrk_eq_bc L]
    exact logBound m n (PaperIII.bc (AlgebraicClosure F) L) hr
  refine ⟨hF, ?_⟩
  intro F _ a b c _ _ _ T hr
  obtain ⟨h1, h2⟩ := sliceRank_le_and_rankBar T
  rw [h2] at hr ⊢
  have := hF F b c (PaperIII.pencil T) hr
  omega

/-- **Theorem 1.2(2), the five small bounds**, for matrix spaces over every field, with no named premise. -/
theorem smallBoundsField : SmallBoundsField := by
  intro F _ m n _ _ L
  rw [ncrk_eq_bc L]
  exact smallBounds m n (PaperIII.bc (AlgebraicClosure F) L)

/-- **Theorem 1.2(2), powers of two**, for matrix spaces over every field, with no named premise. -/
theorem pow2BoundField : Pow2BoundField := by
  intro F _ m n _ _ L e he h
  rw [ncrk_eq_bc L]
  exact pow2Bound m n (PaperIII.bc (AlgebraicClosure F) L) e he h

end PaperVII
