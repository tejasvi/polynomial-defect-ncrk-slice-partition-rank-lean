# Response to the audit of the PaperVII Lean 4 companion record, version 2

Verdict received: PASS-with-fixes (1 MUST, 2 SHOULD, 12 NOTE), with no soundness or statement-faithfulness problem.
The fixes are to `README.md` and the packaging; no `.lean` file changed after the audit, so the audited build
(`build_final/`) is the shipped one.

## MUST

- **MUST-1 (done in packaging).** As for version 1, the release ships only `build_final/RESULTS.txt`, with the host
  field redacted, and the `.out` compiler outputs; the timing files are not shipped.

## SHOULD

- **SHOULD-2 (fixed).** The README now says that the theorems, Proposition 2.2 and Lemma 2.1 read the same in versions 1
  and 2 of the paper, that version 2 adds two points of proof (the inductions run over `F̄`, and `Δ(5) = 3` in the proof
  of Theorem 1.1(2)), that the audits of version 1 of this record used a pre-publication draft whose statements differ
  only in the wording of Proposition 2.2 and of the "moreover" clause, and that this audit used version 2 of the paper.
- **SHOULD-3 (fixed).** The coverage row is relabelled "Tools for the every-field and slice-rank forms: Paper III's
  Lemma 2.1 (transfer) and Theorem 1.2(4) (covering step)".

## NOTE

- **NOTE-4, 6, 7 (Lean part), 9 (deferred).** These ask for docstring changes in `EveryField.lean`, `Statements.lean`,
  `Thm12TwoSmall.lean` and `Thm12TwoPow.lean`: "Paper III, Lemma 2.1" in the docstring of `ncrk_eq_bc`, "named
  premise" throughout `Statements.lean`, the differences from the paper's proof of Theorem 1.2(2), and the use of
  `ncrk_le_pow2_sub_one` at rank `2^j − 1`. They change comments only, but would need a new build of the audited copy.
  They are left for the next version; the README states the corresponding facts.
- **NOTE-5 (adopted).** The README's not-formalized list says that the final clause of Theorem 1.2(2) is the bound
  `M(2^m) ≤ 2^{m+1} − m − 1` rewritten with `s₂(2^m) = 1`, and is not stated separately.
- **NOTE-7 (README part adopted).** The README now says that the proof of Theorem 1.2(2) follows the structure of the
  paper's, with the table `smallBound` in place of `H*_17` and the coarse bounds `Coarse` and `C5` in place of the
  values of `g_17`, and that at `r = 32` the subcase `q = 28` is handled together with `q = 27`.
- **NOTE-8 (adopted).** The proof-route text now says that the bounds below `2^{m−1}` force `r_{Q_Q} ∈ {P − 1, P}` and
  that the bounds at and just above `2^{m−1}` bound `a + b`.
- **NOTE-10 (adopted).** The coverage row for the five small bounds says "proved by `special_18`, …", and the note under
  the table adds that `pow2_step` takes the bounds at `2^m` and `2^{m−1}` as arguments, which `pow2_all` supplies.
- **NOTE-11 (adopted).** The not-formalized item now names `PolyDefect`, `PolyDefectField` and `MmaxPolyDefect`.
- **NOTE-12 (adopted).** The not-formalized list now says that `PolyDefectField` and `MmaxPolyDefect` each share one
  constant, and that no single statement combines the two.
- **NOTE-13 (adopted).** The README says "over every field `F : Type`" in its opening paragraph, mentions that
  `AxPaperVII.lean` is regenerated, and calls the small-rank table auxiliary to Theorem 1.2.
- **NOTE-14 (no change).** As the audit recommends, the version-1 report names are kept.
- **NOTE-15 (adopted).** `lean/BUILD_ORDER.txt` is the wave list of the audited build, and the status table is computed
  from that build's record; the audited copy is the shipped one.
