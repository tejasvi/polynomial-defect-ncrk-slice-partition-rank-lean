# Response to the final audit of the PaperVII Lean 4 companion record, version 1

Verdict received: PASS-with-fixes (3 MUST, 4 SHOULD, 6 NOTE). Every finding was addressed as below. No existing
statement or proof changed: the edits to existing Lean files are to comments and docstrings only. One module was
added, `lean/PaperVII/PRBound.lean`, which proves `PRQuarter` (see MUST-3). After the edits every module was
recompiled from source in dependency order: 111/111 modules compiled, with 0 errors and 0 warnings, and
139/139 `#print axioms` lines of `AxPaperVII` are within `[propext, Classical.choice, Quot.sound]`
(`build_final/`). `README.md`, `VERIFICATION.md` and `SHA256SUMS` were regenerated.

## MUST

- **MUST-1 (fixed).** `subLin_apply` was missed because its declaration line begins with `@[simp]`. The generator of
  `lean/PaperVIICheck/AxPaperVII.lean` now accepts an attribute prefix and cross-checks, per file, the number of
  `theorem`/`lemma` declarations against the number of lines it prints. The file now prints the 15 main results and
  all 124 theorems and lemmas of the 20 `PaperVII` modules, including `subLin_apply` and the two declarations of the
  new `PRBound.lean`.
- **MUST-2 (fixed).** `README.md` now says "cited results of Papers III, IV and VI" and introduces "[Tom26d]" (Paper IV,
  `10.5281/zenodo.25468760`). The list of named hypotheses under the coverage table attributes `M(10) ≤ 16` to Paper
  IV, Theorem 1.2(2), and gives the sources of every other base case of `H17Base'`.
- **MUST-3 (fixed by proving it).** The finite-field partition-rank bound is now derived as the docstring said:
  `prQuarter : PRQuarter F n a b` (`lean/PaperVII/PRBound.lean`) combines the vendored named hypothesis
  `PaperIII_Thm13` with `deltaQuarter`, as the paper does, using `δ_M(r) ≤ 2r` (`deltaM_le_two_mul`) so that the
  natural-number subtractions do not truncate. Its named hypotheses are `PaperIII_Thm13 F n a b`, and `Base5`, `Base8`
  for every algebraically closed `K : Type`. The `Statements` docstring now names `prQuarter` and its hypotheses; the
  README lists it as a headline result and in the coverage table, and lists the infinite-field case as not formalized.

## SHOULD

- **SHOULD-4 (fixed).** The `Statements` docstring now describes `MmaxDefect`/`MmaxPolyDefect` as Theorem 1.1(1), (2)
  through `MmaxDefect`, and the `δ_M` claim of (3).
- **SHOULD-5 (fixed).** `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds`, `MmaxPow2Bound` and the "moreover" instance
  `DefectBound K (4/5) (13/50)` are marked "stated, not proved" in the module docstring and in their `def` docstrings.
  `PRQuarter` is now proved (MUST-3), and its docstring says so.
- **SHOULD-6 (fixed).** The vendored-use list now attributes `ncrk_le_two_mul_sub_popcount` to
  `TensorRanksII.NcrkPopcount`, lists `Mmax`, `deltaM`, `popc_pos`, `Mmax_zero` and `PaperIII_Thm13` from
  `PaperIV.Thm13PR`, and adds `ncrk_le_of_rec` (`PaperIV.H12`) as the recursion behind both explicit bounds.
- **SHOULD-7 (fixed).** The coverage table's column is now "Premises (fields)" and is uniform: `quot_block` is
  "every field", `poly_contra` "real and natural-number arithmetic only", and every row with named hypotheses states
  its field condition (infinite `K`, or every algebraically closed `K : Type` for the `M(r)` forms). `quarterBound`
  and `mmaxQuarter` now have separate rows, as do `logBound` and `mmaxLogBound`.

## NOTE

- **NOTE-8 (adopted).** The field caveat in the `Statements` docstring now applies to the `Prop`s about matrix spaces
  and says that `LaurentRank K` matches Lemma 2.1 over every field and that the `Mmax…`/`DeltaQuarter` `Prop`s do not
  depend on a field.
- **NOTE-9 (adopted).** The README now reads "`M(12) ≤ 21` (from `M(12) ≤ 20`, `ncrk_le_20_of_base5`)", matching
  `PolyExplicit.lean`.
- **NOTE-10 (adopted).** The README's not-formalized list now says that the explicitness of `c(α)` is not formalized:
  `PolyDefect` asserts only that some `c > 0` exists.
- **NOTE-11 (no change).** These deviations of Proposition 2.2 are already disclosed in the README conventions.
- **NOTE-12 (no change).** `pencil_rank` keeps `[Infinite K]`; the coverage table reports the hypothesis as stated.
- **NOTE-13 (no change).** The audit file names follow the convention of the earlier PaperVI record.

## Also changed

- The `PolyGeneral.lean` header now also lists `mmaxQuarter` and `mmaxFifth` (Theorem 1.1(2) for `M(r)`).
