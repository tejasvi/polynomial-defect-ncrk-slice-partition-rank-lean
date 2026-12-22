# Response to the delta check of the PaperVII Lean 4 companion record, version 1

Verdict received: PASS-with-fixes (0 MUST, 2 SHOULD, 3 NOTE). Every item was addressed as below. The only Lean edit
is to the module docstring of `lean/PaperVII/PRBound.lean`; no statement or proof changed. After it every module was
recompiled from source in dependency order (`build_final/`), and `README.md`, `VERIFICATION.md` and `SHA256SUMS`
were regenerated.

- **S1 (fixed).** The vendored-use list now attributes `exists_normal_form` and `crk_transport` to
  `TensorRanksII.NcrkTransport` and `ncrk_le_six_of_crk_eq_four` to `TensorRanksII.NcrkGBound`. Every name in the
  list was checked to be declared in the module given and to be used by a `PaperVII` module.
- **S2 (fixed).** The coverage-table footnote now states both clauses of `PaperIII_Thm13`
  (`CR(M) = 1 ⇒ PR_F(M) = 1`, and the bounds for `r ≥ 2`) and says that `prQuarter` uses only the second. The README
  headline bullet and proof-route item, and the `PRBound.lean` docstring, now say that only the clause for `r ≥ 2`
  (Paper III, Theorem 1.3(2)) is used, as in the paper.
- **N1 (adopted).** The opening sentence of the README now also names `𝓜_d`-matrices over finite fields, for the
  partition-rank bounds.
- **N2 (adopted).** The `deltaQuarter` and `prQuarter` headline bullets now say that `Base5` and `Base8` are assumed
  for every algebraically closed `K : Type`.
- **N3 (adopted).** `fifthBound` and `mmaxFifth` now have separate coverage rows, with "infinite `K`" and "none"
  respectively.
