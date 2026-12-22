# Summary of the development audit (PaperVII Lean record, version 1)

One independent statement-faithfulness audit was run on `PaperVII/Statements.lean` before the proofs were written.
The auditor was an AI agent that did not write the code. It compared every `Prop` with Lemma 2.1, Proposition 2.2,
Theorem 1.1 and Theorem 1.2 of the paper, read the definitions it depends on (`crk`, `ncrk`, `Mmax`, `deltaM`,
`Base5`, `H17Base'`, `H17s`) as text, and looked for hidden hypotheses, vacuity and over-claims.

**Verdict:** FAIL, with 1 MUST, 3 SHOULD and 8 NOTE items. All were addressed before any proof was written; every
other `Prop` was judged a faithful rendering of its paper statement.

- **MUST: `MasterSchur` lacked the hypothesis `q₀ > k`** and claimed it as a conclusion instead; the auditor gave an
  explicit instance (all `2 × 1` matrices) where the statement fails. Fixed: `q₀ > k` is now a hypothesis, written
  `1 ≤ n_QQ`, and the docstrings list it.
- **SHOULD: in `PolyDefect` the constant could depend on the field.** Fixed: `PolyDefect` now reads
  `∃ c > 0, ∀ (K : Type) [Field K] [Infinite K], DefectBound K c α`, matching the paper's field-independent `c(α)`.
- **SHOULD: the development plan over-listed the premises of `DefectBound K (4/5) (1/5)`.** Adopted: that bound needs
  no named hypothesis (its base range follows from the proved `M(4) ≤ 6` by doubling); `Base5` and `Base8` are needed
  only for the exponent `1/4`.
- **SHOULD: some planned statements were missing.** Fixed: added `MmaxLogBound`, `MmaxSmallBounds`, `MmaxPow2Bound`
  (Theorem 1.2 for `M(r)`) and `PRQuarter` (the partition-rank bounds of Theorem 1.1(3), finite-field case).
- **NOTE items:** the field caveat (statements over infinite fields; `LaurentRank` over every field), `σ` defined
  through the identity of Proposition 2.2(1), the sharper `ncrk B̂'` in place of `M(arg)`, the existential rather
  than explicit constant in Theorem 1.1(1), and a docstring variable name in `Pow2Bound` (fixed). The others needed no
  change.
