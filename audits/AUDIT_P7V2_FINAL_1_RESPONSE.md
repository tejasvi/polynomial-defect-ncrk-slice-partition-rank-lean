# Response to the audit of the PaperVII Lean 4 companion record, version 2

Verdict received: PASS-with-fixes (1 MUST, 4 SHOULD, 12 NOTE). Every item was addressed as below. The Lean edits
after the audit are to comments, plus one mechanical renaming (NOTE 17); no statement or proof changed otherwise.
After the edits every module was recompiled from source in dependency order (`build_final/`), and `README.md`,
`VERIFICATION.md` and `SHA256SUMS` were regenerated.

## MUST

- **MUST-1 (fixed).** The final build compiles the release as shipped: all 155 modules, including
  `Bridge/Encode.lean`, `Bridge/Main.lean`, the final `Final.lean`, `Statements.lean` and `AxPaperVII.lean`. Its
  results, source hashes and `#print axioms` counts are in `build_final/` and `VERIFICATION.md`.

## SHOULD

- **SHOULD-2 (fixed).** The README now says that all 90 `.lean` files of the PaperVI record are included
  byte-identically, and that its `BUILD_ORDER.txt` and `lakefile.toml` are replaced by this record's.
- **SHOULD-3 (fixed).** The README now lists the changes in `LogArith`, `LogBound` and `LogMain` in full: the bound
  function `Ulog` (new `Usmall`), the statements of `Ulog_small`, `Ulog_def_small` and `case_m4`, the signatures of
  `ncrk_le_Ulog`, `logBound` and `mmaxLogBound` (which lose `H17Base'`), and the removal of `H17s_le_Ulog`.
- **SHOULD-4 (fixed).** The `PRQuarter` docstring in `Statements.lean` and the `PRBound.lean` module docstring now
  name `prQuarter_final` and `prQuarter_holds`.
- **SHOULD-5 (fixed).** The coverage table now says that its "Premises" column lists named hypotheses and field
  assumptions; that the induction steps `special_14`, `special_16`, `special_17` and `special_20` also take the
  induction hypothesis as an argument, and `defect_induction` a base-range and a threshold hypothesis; and that
  `ncrk_le_smallBound` (for `crk L ≤ 31`) has no named hypothesis. (This wording follows the delta check; see
  `AUDIT_P7V2_FINAL_2_RESPONSE.md`.)

## NOTE

- **NOTE-6 (adopted).** The README says that version 2 also provides `prQuarter_final`; "remain" now refers only to
  the version-1 forms.
- **NOTE-7 (adopted).** "proves" is now "discharges `Base5` and `Base8` with `base5`, `base8`" in `Statements.lean`,
  `PRBound.lean` and `PolyGeneral.lean`.
- **NOTE-8 (adopted).** The README names version 6 of the Paper III record, its toolchain and Mathlib commit, and
  says that only the 38 `PaperIII` modules use the module system.
- **NOTE-9 (no change).** The status table, which precedes the "Building" section, gives the Mathlib commit.
- **NOTE-10 (adopted).** The README and the `SmallRanks.lean` docstring now list all the facts used by the linear
  arithmetic: `2c − n ≥ 1` and `n ≤ 4` for `1 ≤ c ≤ 3`, `2c − n ≥ 2` for `c ≥ 4`, and `crk ≤ ncrk`.
- **NOTE-11 (adopted).** Both now explain the value `18` at rank `11`: it keeps the bound function strictly
  increasing below rank `16`, although `M(11) ≤ 17` is proved; `22` and `23` follow from it by doubling.
- **NOTE-12 (adopted).** The coverage row for Theorem 1.2(1) now describes `ncrk_le_Ulog` as the form `M(r) ≤ U(r)` of
  the proof, with `U` changed at `10` and `11`; the README's proof route says the same.
- **NOTE-13 (adopted).** The "Small ranks" headline bullet now says that the four values are Paper VI's (Theorem 1.2(2)
  and `H*_17(20)`), proved here by a different route, and that they are auxiliary to Theorem 1.2(1).
- **NOTE-14 (adopted).** The vendored-use list now mentions the PaperVI helper lemmas `comp_blocks`, `comp_transport`
  and `finrank_map_eq_rank`.
- **NOTE-15 (adopted).** `M(8) ≤ 13` is cited throughout as Paper III, Proposition 3.5 (an entry of Theorem 1.2(1)).
- **NOTE-16 (no change needed).** As in version 1, the packaging keeps only `RESULTS.txt` (with the host redacted) and
  the `.out` files; timing files are not shipped.
- **NOTE-17 (adopted).** The table `T2` is renamed `smallBound` (with `smallBound_values`, `smallBound_mono`,
  `smallBound_coarse`, `smallBound_one`, `smallBound_dbl`, `smallBound_le_succ`, `smallBound_le_Ulog`,
  `ncrk_le_smallBound` and `ncrk_le_smallBound_aux`), in `SmallRanks.lean`, `LogMain.lean`, the axiom check and the
  documentation. This is a renaming only.
