# Final audit of the PaperVII Lean 4 companion record (release copy)

## Scope

- `lean/PaperVII/*.lean` (19 modules, namespace `PaperVII`) and `lean/PaperVIICheck/AxPaperVII.lean`.
- The paper *A Polynomial Defect Below 2r for Non-Commutative Rank, Order-3 Tensor Slice Rank, and Multilinear
  Partition Rank*: Lemma 2.1, Proposition 2.2, Theorems 1.1 and 1.2, and their proofs in Sections 2–4.
- The release documentation: `README.md` (template text) and its coverage table.
- The vendored modules (`TensorRanksII`, `PaperIV`, `PaperVI`, `MLNC`, `Bridge`) were read only for the definitions
  the new statements depend on: `crk`, `ncrk`, `IsCompression`, `Mmax`, `deltaM`, `Base5`, `H17Base'`, `H17s`,
  `PaperIII_Thm13`, `CR`, `MRk`, `PR`.

Method: reading only. Nothing was compiled; soundness relies on the recorded build and the `#print axioms` output,
together with the text checks below.

## Overall verdict

**PASS-with-fixes.** Every headline statement matches the paper, with the documented deviations (infinite fields
instead of every field; `M(r)` as a supremum over algebraically closed fields; `σ` in Proposition 2.2 defined
through the identity `crk Q₀,₁₂ = (k − b) + σ`). I found no hidden or vacuity-inducing hypotheses, no truncated
subtraction or `rpow` edge case that changes a statement, and no forbidden constructs. The fixes below are
documentation fixes plus one missing `#print axioms` line.

## Findings

1. **MUST**: the axiom check does not cover every lemma, although the README says it does.
   - Where: `lean/PaperVIICheck/AxPaperVII.lean:39–45`; `lean/PaperVII/MasterBlk.lean:26`.
   - Problem: the `@[simp] lemma subLin_apply` has no `#print axioms` line. It is the only `theorem`/`lemma` of the
     19 modules without one (122 declared, 121 printed). Two places claim full coverage: `README.md`, § "Contents
     and provenance" ("prints `#print axioms` … for every `PaperVII` theorem and lemma"), and the generated Status
     table, row "Axioms" ("they cover the main results and every `PaperVII` theorem and lemma"). The lemma is a
     `rfl` fact, so soundness is not affected, but the claim is false as written.
   - Fix: add `#print axioms PaperVII.subLin_apply` to the `-- PaperVII/MasterBlk.lean` block and rebuild the
     check. The axiom counts in the Status table change accordingly.

2. **MUST**: the README misstates the sources of the named hypotheses.
   - Where: `README.md`, § "What is formalized", first paragraph: "All of them are cited results of Papers III and VI."
   - Problem: `H17Base'` includes `M(10) ≤ 16`. The vendored docstrings attribute it to Paper IV (Theorem 1.2(2)):
     `lean/PaperVI/H13.lean:147` and `lean/PaperIV/H12.lean:26`. The README never introduces Paper IV, and the
     coverage-table footnote only says "the cited `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`".
   - Fix: change the sentence to "Papers III, IV and VI". Add the Paper IV citation key and DOI next to the ones for
     Papers III and VI. In the footnote, write "`M(10) ≤ 16` (Paper IV, Theorem 1.2(2))".

3. **MUST**: the `Statements` module docstring implies that the finite-field partition-rank bound is derived.
   - Where: `lean/PaperVII/Statements.lean:49–51`, "… for infinite `F` (the finite-field case goes through the named
     hypothesis `PaperIII_Thm13`)".
   - Problem: the wording says the finite-field case of Theorem 1.1(3) is obtained from `PaperIII_Thm13`. No
     `PaperVII` declaration mentions `PaperIII_Thm13`, and `PRQuarter` is never proved. The README is correct here
     (it lists `PRQuarter` as "stated, not proved"), so the module docstring contradicts it.
   - Fix: "… for infinite `F`. The finite-field case is stated as `PRQuarter` but not proved (it would follow from
     the vendored named hypothesis `PaperIII_Thm13` together with `DeltaQuarter`)."

4. **SHOULD**: the `Statements` docstring over-states what `MmaxDefect` and `MmaxPolyDefect` cover.
   - Where: `lean/PaperVII/Statements.lean:38–39`, "`MmaxDefect c α` and `MmaxPolyDefect` (**Theorem 1.1(1)–(3)**
     for Paper III's `M(r)`)".
   - Problem: the partition-rank half of Theorem 1.1(3) is not covered.
   - Fix: "(Theorem 1.1(1), (2) through `MmaxDefect`, and the `δ_M` claim of (3))".

5. **SHOULD**: the `Statements` docstring lists unproved `Prop`s as if they were formalized.
   - Where: `lean/PaperVII/Statements.lean:35–37` and `41–45`, and the docstrings at lines 213, 219, 227, 231
     and 236.
   - Problem: `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds`, `MmaxPow2Bound`, `PRQuarter` and the "moreover"
     instance `DefectBound K (4/5) (13/50)` appear next to the proved statements with no sign that no theorem
     proves them. Only the README says so.
   - Fix: append "(stated, not proved)" to each of these in the module docstring and in the `def` docstrings.

6. **SHOULD**: the README's list of vendored code used has an attribution error and an important omission.
   - Where: `README.md`, § "What the new modules use from the vendored code".
   - Problem 1: `ncrk_le_two_mul_sub_popcount` is listed as coming "from `PaperIV.Thm13PR`". It is declared in
     `lean/TensorRanksII/NcrkPopcount.lean:87`. What the new modules actually take from `PaperIV.Thm13PR` is
     `Mmax`, `deltaM`, `popc_pos` and `Mmax_zero`.
   - Problem 2: `ncrk_le_of_rec` (`lean/PaperIV/H12.lean:238`) is not listed. Both explicit bounds of Theorem 1.1(2)
     rest on this doubling recursion (`ncrk_le_H58`, `ncrk_le_H4`).
   - Fix: correct the attribution and add `ncrk_le_of_rec`.

7. **SHOULD**: the "Premises" column of the coverage table is imprecise and inconsistent.
   - Problem 1: row "Proof of Theorem 1.1, Steps 1–3" gives "none (infinite `K`)" for `quot_block`, which holds over
     every field (`lean/PaperVII/Step1.lean:42`).
   - Problem 2: row "the induction from the thresholds" gives the same for `poly_contra`, which involves no field at
     all (real and natural-number arithmetic, `lean/PaperVII/PolyStep.lean:75`).
   - Problem 3: the rows for `quarterBound`/`mmaxQuarter`, `deltaQuarter` and `logBound` list only the named
     hypotheses. They omit "infinite `K`" (or "for every algebraically closed `K`" for the `M(r)` forms), which the
     other rows state.
   - Fix: make the column uniform, e.g. "`Base5`, `Base8` (infinite `K`; for `mmaxQuarter`/`deltaQuarter`, every
     algebraically closed `K : Type`)", and "every field" for `quot_block`, "—" for `poly_contra`.

8. **NOTE**: the field caveat in the `Statements` docstring is broader than it needs to be.
   - Where: `lean/PaperVII/Statements.lean:53–54`, "They match the paper only for infinite `K`".
   - Problem: this applies only to the `crk`-based `Prop`s. `LaurentRank K` matches Lemma 2.1 over every field
     (`laurent_rank` is proved for every field), and the `Mmax…`/`DeltaQuarter` `Prop`s do not depend on a field.
   - Suggested: "The `Prop`s about matrix spaces over `K` match the paper only for infinite `K` …".

9. **NOTE**: two places describe the `M(12)` base case of `H58` differently.
   - Where: `lean/PaperVII/PolyExplicit.lean:15` and `:170` say "`M(12) ≤ 21` (proved from `Base5`)", while
     `README.md`, § "Proof route", says "`M(12) ≤ 20` (`ncrk_le_H58`)".
   - Both are accurate: `H58 12 = 21`, and the proof uses `ncrk_le_20_of_base5`.
   - Suggested: harmonize, e.g. "`M(12) ≤ 21`, from `M(12) ≤ 20` (`ncrk_le_20_of_base5`)".

10. **NOTE**: the constant in Theorem 1.1(1) is not explicit in the formalization.
    - The paper promises an *explicit* `c(α)`. `PolyDefect` is a plain `∃ c > 0`. The constructed constant
      `c = R₀^{−α}` (`lean/PaperVII/PolyGeneral.lean:103–159`) depends on an `ε` extracted from a continuity
      argument (`thr_exists`, lines 38–100), so it is not explicit.
    - The README states the existential form honestly. One sentence under "Proof route" would make the difference
      visible, e.g. "explicitness of `c(α)` is not formalized".

11. **NOTE**: deviations in Proposition 2.2 that the README already discloses, recorded for completeness.
    - `σ` is `crk Q₀,₁₂ − |C_unc|`, so the identity `crk(Q₀,₁₂) = (k − b) + σ_Schur` of (1) is a definition here
      rather than a theorem, and "`σ ≤ r_QQ`" means `crk Q₀,₁₂ ≤ (k − b) + r_QQ`.
    - The conclusion `q₀ < k + p_c + ncrk B̂'` with `crk B̂' ≤ arg` gives the paper's `M(arg)` form only after
      `ncrk B̂' ≤ M(crk B̂') ≤ M(arg)`, which uses monotonicity of `M`. This step is not stated as a corollary.
    - Two set-up facts of the proposition, the zero bottom-right block and `R_Q Q_Q = 0`, are proved inside
      `master_schur` (`block_core_gen`) but are not part of the exported conclusion.
    - None of this weakens the statement relative to the documentation.

12. **NOTE**: `pencil_rank` (`lean/PaperVII/Laurent.lean:158`) assumes `[Infinite K]`, which is unnecessary.
    - Over a finite field the exceptional set is automatically finite, and the proof (roots of a nonzero polynomial)
      does not use infiniteness.
    - This is harmless. The coverage table correctly reports the hypothesis as stated.

13. **NOTE**: release hygiene.
    - No file-system paths, user or host names, project-management vocabulary, or model or company names appear in
      the audited files, and they consistently say "premise-free", as the house style requires.
    - The audit file names (`audits/AUDIT_P7V1_FINAL_*.md`, referenced in § "Review") carry an internal-looking
      release code. This follows the naming of the earlier PaperVI record, but neutral names would be cleaner.
    - The § "Building" remark that the final build reused an olean directory from development is honest. It does
      not affect the result: every module was recompiled, and every non-Mathlib import of the 20 new files resolves
      to a file in the release tree.

## Confirmed

- **Lemma 2.1**:
  - `LaurentRank` uses `S ∈ Mat(K⟦X⟧)` with `X = t⁻¹`, `S₀ = constantCoeff`, `S₁ = coeff 1` and `σ` the rank over
    `HahnSeries ℤ K` (Laurent series).
  - The induced map `ker S₀ → K^{m₁}/im S₀` is formed correctly.
  - The natural-number subtraction `σ − rank S₀` is guarded by the first conjunct `rank S₀ ≤ σ`.
  - `laurent_rank` is proved over every field.
- **Proposition 2.2 (`MasterSchur`)**:
  - The block index maps `blkRQ`, `blkQQ`, `blkQ012`, `blkQc`, `blkQc12`, `blkQc21` and `blkBhat` match the paper's
    adapted bases.
  - The uniqueness hypothesis is exactly "no compression of size `≤ q₀` with `dim Y ≥ 1` rows".
  - The `(a, b)`- and `(p_c, q_c)`-compressions are encoded as zero blocks plus a minimality equation.
  - The column count is `q₀ = ncrk Q₀`, as in the paper.
  - Every conclusion of (1) and (2) is present, and `arg` is written additively, so no truncation can occur.
  - `master_abstract`'s existential `σ` is pinned below the true block rank by its last conjunct, so it is not
    weaker than the version with the true `σ`.
- **Theorem 1.1(1)**:
  - In `PolyDefect`, `c` is chosen after `α` and before the field, `r` and `L`. So `c` is independent of the field
    and of `r`.
  - The range is `0 < α < logb 2 (6/5)`.
  - The bound is in `ℝ` with base `crk L ≥ 1`, so there is no `0^α` case.
- **`MmaxPolyDefect`**: uses the same `c` for `M(r)` (`r ≥ 1`) and for `δ_M(r)` (`r ≥ 2`), as in the paper.
- **`Mmax`**: it is a `sSup` of a set bounded by `2r − 1` (`Mmax_le`), so upper bounds on it are meaningful.
- **`deltaM`**: uses truncated subtraction, but `deltaM_ge_of_mmax` shows the supremum is at most `2r`, so the lower
  bounds are not vacuous.
- **Exponents**: `1/4`, `1/5` and `13/50` are real literals, not natural-number divisions.
- **Theorem 1.1(2) and (3), `δ_M` part**:
  - `quarterBound` and `fifthBound` are `DefectBound K (3/4) (1/4)` and `DefectBound K (4/5) (1/5)` over infinite
    `K`.
  - `mmaxQuarter`, `mmaxFifth` and `deltaQuarter` are the corresponding `M(r)` forms.
  - The named hypotheses are exactly as documented: `fifthBound`/`mmaxFifth` need none, because `M(4) ≤ 6`
    (`ncrk_le_six_of_crk_eq_four`) is proved in the vendored code.
  - The threshold values `u = 3/256` and `u = 1/20` correspond to `r = 256` and `r = 32`.
- **Theorem 1.2(1)**:
  - `LogBound` and `MmaxLogBound` use `Nat.log 2`, which equals `⌊log₂ r⌋` for `r ≥ 1`, in additive form with no
    truncation.
  - The hypothesis is `crk L ≥ 16` (resp. `r ≥ 16`).
  - The premise is `H17Base'`, as documented.
- **Statements stated but not proved**: `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds`, `MmaxPow2Bound` and
  `PRQuarter` match Theorem 1.2(2) and the finite-field part of Theorem 1.1(3). The README lists them as not
  proved.
- **Soundness text checks**:
  - In the 19 modules and the check file there is no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
    `implemented_by`, `@[extern]`, `opaque`, `set_option`, `macro`/`elab`/`syntax`, `instance` or `attribute`
    override.
  - The only `decide` calls are kernel `decide` on small concrete cases (`lean/PaperVII/PolyExplicit.lean`).
- **Axiom check file**:
  - It prints all 14 headline results.
  - Its single import (`PaperVII.PolyGeneral`) reaches all 19 modules.
  - It has a line for every other declared theorem and lemma except `subLin_apply` (item 1).
- **README claims checked against the sources**:
  - The headline list.
  - The premises of each result.
  - The module counts (19 new; vendored 16/1/24/10/37/2).
  - The conventions paragraph.
  - The proof-route descriptions: the `exists_FE` normal form; Proposition 2.2 via `pencil_rank` and `master_pt`
    without forming the Schur complement; `master_step`; subadditivity replacing `h'(θ) > 0`; `c = R₀^{−α}` with
    the base range from `ncrk ≤ 2 crk − 1`; doubling base ranges `H58`/`H4`; `deltaM_ge_of_mmax`; the
    `case_m4`…`case_big` analysis.
  - The not-formalized list.
  - Apart from items 1, 2, 6 and 7, all of these match.
