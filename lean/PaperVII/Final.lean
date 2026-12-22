/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.PRBound
import Bridge.Main

/-!
# The results of Theorem 1.1(2)–(3) with `M(5) ≤ 7` and `M(8) ≤ 13` proved

`base5` and `base8` (module `PaperIIIBase`, from the vendored Paper III record) discharge the named hypotheses
`Base5` and `Base8`:

* `quarterBound_final`: Theorem 1.1(2), `ncrk L ≤ 2r − (3/4) r^{1/4}`, over every infinite field;
* `mmaxQuarter_final`: the same for Paper III's `M(r)`;
* `deltaQuarter_final`: Theorem 1.1(3), `δ_M(r) ≥ (3/4) r^{1/4}` for `r ≥ 2`;
* `prQuarter_final`: the partition-rank bounds of Theorem 1.1(3) over a finite field, whose only named hypothesis
  is now `PaperIII_Thm13` (Paper III, Theorem 1.3);
* `prQuarter_holds`: the same with no named hypothesis, for `F, a, b : Type`: the vendored bridge of the Paper IV
  record proves `PaperIII_Thm13` there (`MLNCBridge.PaperIII_Thm13_holds`).

Theorem 1.2(1) (`logBound`, `mmaxLogBound`, module `LogMain`) has no named hypothesis.
-/

open scoped BigOperators
open MvPolynomial TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- **Theorem 1.1(2), `2r − (3/4) r^{1/4}`**, over every infinite field, with no named hypothesis. -/
theorem quarterBound_final {K : Type*} [Field K] [Infinite K] : DefectBound K (3 / 4) (1 / 4) :=
  quarterBound base5 base8

/-- **Theorem 1.1(2), `2r − (3/4) r^{1/4}`**, for Paper III's `M(r)`, with no named hypothesis. -/
theorem mmaxQuarter_final : MmaxDefect (3 / 4) (1 / 4) :=
  mmaxQuarter (fun _ _ _ => base5) (fun _ _ _ => base8)

/-- **Theorem 1.1(3), `δ_M(r) ≥ (3/4) r^{1/4}`** for `r ≥ 2`, with no named hypothesis. -/
theorem deltaQuarter_final : DeltaQuarter :=
  deltaQuarter (fun _ _ _ => base5) (fun _ _ _ => base8)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} {n : Fin d → ℕ}
  {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Theorem 1.1(3), partition-rank bounds** over a finite field (with `MRk_F(M) = CR(M)`), from Paper III's
Theorem 1.3 (`PaperIII_Thm13`) alone. -/
theorem prQuarter_final (H : PaperIII_Thm13 F n a b) : PRQuarter F n a b :=
  prQuarter H (fun _ _ _ => base5) (fun _ _ _ => base8)

/-- **Theorem 1.1(3), partition-rank bounds** over a finite field `F : Type` (with `MRk_F(M) = CR(M)`, row and column
index types `a b : Type`), with no named hypothesis. -/
theorem prQuarter_holds (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : PRQuarter F n a b :=
  prQuarter_final (MLNCBridge.PaperIII_Thm13_holds F n a b)

end PaperVII
