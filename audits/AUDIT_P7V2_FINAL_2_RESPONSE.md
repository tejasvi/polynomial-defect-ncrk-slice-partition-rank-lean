# Response to the delta check of the PaperVII Lean 4 companion record, version 2

Verdict received: PASS-with-fixes (0 MUST, 1 SHOULD, 6 NOTE). The SHOULD item and four of the notes were applied in
the documentation; no Lean file changed, so the final build (`build_final/`) stands as checked. `README.md`,
`VERIFICATION.md` and `SHA256SUMS` were regenerated.

- **S1 (fixed).** The sentence under the coverage table now reads: the induction steps `special_14`, `special_16`,
  `special_17` and `special_20` also take the induction hypothesis (the smaller values) as an argument, and
  `defect_induction` takes a base-range hypothesis and a threshold hypothesis, which `polyDefect`, `quarterBound` and
  `fifthBound` supply. The response to the first audit (SHOULD-5) was corrected to match.
- **"No hypothesis" for `ncrk_le_smallBound` (adopted).** The coverage row now says "no named hypothesis; for
  `crk L ≤ 31`".
- **`Ulog_of_lt` (adopted).** The README's list of changed statements now includes it.
- **"`21` follows by doubling" (adopted).** The README now says that the table values at ranks `21`, `22`, `23` follow
  by doubling.
- **Long lines in `SmallRanks.lean` and the wrapping in `Statements.lean` (no change).** These are layout only; a
  change would need a rebuild of the checked copy for no change in content.
- **Fixed text in the status table (adopted).** The "Build" row is now derived from the compiler outputs of the
  library modules, as the verification table already was.
- **The Review section (adopted).** It now names both version-2 reports and their responses.
