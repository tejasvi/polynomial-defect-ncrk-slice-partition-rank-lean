/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogPlusOne
import PaperVII.EveryField
import PaperVII.Statements3

/-!
# Theorem 1.3 and Proposition 1.4: all forms

New in version 3. All with no named input:
* over every infinite field `K`: `logPlusOneBound : LogPlusOneBound K` (**Theorem 1.3**) and
  `smallDrops : SmallDrops K` (**Proposition 1.4**);
* for Paper III's `M(r)`: `mmaxLogPlusOneBound`, `mmaxSmallDrops`;
* over every field `F : Type` (through Paper III's Lemma 2.1, `ncrk_eq_bc`): `logPlusOneBoundField` (**Theorem 1.3**,
  both forms, including the slice rank of order-3 tensors) and `smallDropsField` (**Proposition 1.4** for matrix
  spaces).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- **Theorem 1.3** over every infinite field `K`, with no named input. -/
theorem logPlusOneBound [Infinite K] : LogPlusOneBound K :=
  fun _ _ _ _ L h14 h16 h20 h28 => logPlusOne_ncrk L h14 h16 h20 h28

/-- **Proposition 1.4** over every infinite field `K`, with no named input. -/
theorem smallDrops [Infinite K] : SmallDrops K :=
  fun m n _ _ L => ⟨smallDrops_ncrk L, fun j hj h => pow2SubOne_ncrk j hj m n L h⟩

/-- `M(r) ≤ Ufin r` for Paper III's `M(r)`. -/
theorem mmax_le_Ufin (r : ℕ) : Mmax r ≤ Ufin r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  have := ncrk_le_Ufin L
  rwa [hc] at this

/-- **Theorem 1.3** for Paper III's `M(r)`, with no named input. -/
theorem mmaxLogPlusOneBound : MmaxLogPlusOneBound := by
  intro r h14 h16 h20 h28
  have h : Mmax r ≤ 2 * r - Nat.log 2 r - 1 := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
    have := logPlusOne_ncrk L (by omega) (by omega) (by omega) (by omega)
    rw [hc] at this
    omega
  have := log_lt_self (t := r) (by omega)
  omega

/-- **Proposition 1.4** for Paper III's `M(r)`, with no named input. -/
theorem mmaxSmallDrops : MmaxSmallDrops := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try exact (mmax_le_Ufin _).trans (by decide)
  intro j hj
  have h : Mmax (2 ^ j - 1) ≤ 2 ^ (j + 1) - j - 3 := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
    have := pow2SubOne_ncrk j hj m n L hc
    omega
  have h32 : 32 ≤ 2 ^ j := thirtytwo_le_two_pow hj
  have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  omega

/-- **Theorem 1.3** over every field and for slice rank, with no named input. -/
theorem logPlusOneBoundField : LogPlusOneBoundField := by
  have hF : ∀ (F : Type) [Field F] (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
      14 ≤ crkBar L → crkBar L ≠ 16 → crkBar L ≠ 20 → crkBar L ≠ 28 →
        ncrk L + Nat.log 2 (crkBar L) + 1 ≤ 2 * crkBar L := by
    intro F _ m n _ _ L h14 h16 h20 h28
    rw [ncrk_eq_bc L]
    exact logPlusOne_ncrk (PaperIII.bc (AlgebraicClosure F) L) h14 h16 h20 h28
  refine ⟨hF, ?_⟩
  intro F _ a b c _ _ _ T h14 h16 h20 h28
  obtain ⟨h1, h2⟩ := sliceRank_le_and_rankBar T
  rw [h2] at h14 h16 h20 h28 ⊢
  have := hF F b c (PaperIII.pencil T) h14 h16 h20 h28
  omega

/-- **Proposition 1.4** for matrix spaces over every field, with no named input. -/
theorem smallDropsField : SmallDropsField := by
  intro F _ m n _ _ L
  rw [ncrk_eq_bc L]
  exact smallDrops m n (PaperIII.bc (AlgebraicClosure F) L)

end PaperVII
