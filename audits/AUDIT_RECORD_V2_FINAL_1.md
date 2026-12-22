# Audit of the PaperVII Lean 4 companion record, version 2 (changes since version 1)

## Scope

- **Lean sources.** The new modules `lean/PaperVII/Thm12TwoSmall.lean`, `lean/PaperVII/Thm12TwoPow.lean`,
  `lean/PaperVII/StatementsField.lean` and `lean/PaperVII/EveryField.lean`. The changed `lean/PaperVII/Statements.lean`
  (comments only, as claimed) and the regenerated `lean/PaperVIICheck/AxPaperVII.lean`. I compared all other `.lean`
  files byte for byte with version 1.
- **Vendored code, read as text.** I read the definitions that the new statements use:
  - `lean/PaperIII/AnyField.lean`: `bc`, `ncrk_bc_le`, `ncrk_le_ncrk_bc`, `ncrk_bc_eq`.
  - `lean/PaperIII/SliceRank.lean`: `slice`, `pencil`, `IsSlice`, `sliceRank`, `genRank`, `sliceRank_le_ncrk`,
    `genRank_eq_crk`.
  - `lean/PaperIII/Defs.lean`, `lean/TensorRanksII/NcrkDefs.lean`, and `Mmax` in `lean/PaperIV/Thm13PR.lean`.

  I also read the version-1 helpers that the new proofs call: `master_step`, `smallBound`, `ncrk_le_smallBound`,
  `Ulog`, `ncrk_le_dbl`, `Realized`, `crk_eq_paperIII`, `ncrk_eq_paperIII`, `polyDefect`, `quarterBound_final`,
  `fifthBound` and `logBound`.
- **Paper.** The LaTeX source of version 2: Theorem 1.1, Theorem 1.2 and Section 4. For item 2, I also used the LaTeX
  source of version 1.
- **Documentation.** The draft `README.md`, together with the coverage table that replaces its `__COVERAGE_TABLE__`
  placeholder. The status table is filled in at packaging, so I did not review it.
- **Build record.** `build_final/`: `RESULTS.txt` and one `.out` file per module, from a build of the current sources.
- **Method.** Reading only. Nothing was compiled. I checked hashes, tokens and declaration lists with short Python
  scripts.

`README.md:n` is line `n` of the reviewed draft. "Coverage table, line `n`" counts lines within the table itself
(header row = line 1).

## Verdict

**PASS-with-fixes.** I found no soundness or statement-faithfulness problem:
- Every new `Prop` matches the paper.
- Each new theorem proves exactly its `Prop` with no named premise.
- The build record is complete and clean.

The fixes are:
- one MUST, for packaging `build_final/`;
- two SHOULD, both in `README.md`;
- twelve NOTE items.

## Items

1. **MUST**: `build_final/RESULTS.txt:1`, and the per-module `.time` files written by the build.
   - **Problem.** The `START` line of `RESULTS.txt` records the build machine's host name. Each `.time` file begins with
     the full command line, which contains absolute file-system paths, including the user's home directory. Shipping
     either would put a host name, a user name and paths into the release.
   - **Fix.** In `build_final/`:
     - replace the host field of the `START` line (for example with `host <redacted>`);
     - ship only `RESULTS.txt` and the `.out` files, as in version 1.

     Neither step changes a hash line or a `rc=` line. Before publishing, search `build_final/` for home-directory and
     host strings.

2. **SHOULD**: `README.md:14–16`.
   - **Problem.** The sentence makes two claims:
     - "The audits compared the Lean statements with version 1 of the paper". This audit compared them with version 2.
     - Version 2 "rewords two statements (Proposition 2.2 and the 'moreover' clause of Theorem 1.1(2))". The LaTeX
       sources of versions 1 and 2 differ in two places only:
       - one sentence added to Section 1: every induction runs with `M := M_F̄`, and `M_F(r) ≤ M_F̄(r)` because
         `ncrk_F(L) = ncrk_F̄(L_F̄)`;
       - `Δ(5) = 3` added to the small values listed in the proof of Theorem 1.1(2).

       Proposition 2.2 and the "moreover" clause have the same wording in both versions.
   - **Fix.** For example: "The audit of this version compared the Lean statements with version 2 of the paper; the
     earlier audits used version 1. Version 2 changes no statement. It adds a sentence to Section 1 on running the
     inductions over `F̄`, and the value `Δ(5) = 3` to the proof of Theorem 1.1(2)." If the authors know of other
     rewordings in the published version 1, cite them precisely instead.

3. **SHOULD**: `README.md`, coverage table, line 32 (the row "Lemma 2.1 transfer, the covering step").
   - **Problem.** The first column is headed "Paper VII", and the README says that lemma numbers refer to Paper VII.
     Paper VII's Lemma 2.1 is the Laurent-series rank lemma (table lines 3–4). The transfer is Paper III's Lemma 2.1,
     and the covering step comes from the proof of Paper III's Theorem 1.2(4).
   - **Fix.** Label the row "Transfer to every field (Paper III, Lemma 2.1) and the slice-rank covering step (Paper III,
     Theorem 1.2(4))".

4. **NOTE**: `lean/PaperVII/EveryField.lean:31`.
   - **Problem.** The docstring of `ncrk_eq_bc` has the same ambiguity: "**Lemma 2.1 (transfer)**". The module
     docstring (line 12) says "Paper III's Lemma 2.1", so a reader can recover the meaning.
   - **Fix.** Change it to "**Paper III, Lemma 2.1 (transfer)**" the next time the file is edited. Any edit to a
     `.lean` file requires a new build.

5. **NOTE**: the last clause of Theorem 1.2(2) (`README.md:183–188`; `lean/PaperVII/Statements.lean:64–65`).
   - **Problem.** Theorem 1.2(2) ends: "so along powers of two `r = 2^m ≥ 32` the saving `2r − s₂(r) − M(r)` is at
     least `m`".
     - No `Prop` states this clause, and neither "not formalized" list mentions it.
     - Since `s₂(2^m) = 1`, the clause is `Pow2Bound`, `Pow2BoundField` and `MmaxPow2Bound` read as a saving, so the
       gap is only in the presentation.
   - **Fix.** Add to `README.md` (Conventions or "Not formalized"): "The final clause of Theorem 1.2(2) is the bound
     `M(2^m) ≤ 2^{m+1} − m − 1` rewritten with `s₂(2^m) = 1`; it is not stated separately." A later version could state
     it with `TensorRanksII.popc`.

6. **NOTE**: `lean/PaperVII/Statements.lean:41–42, 48, 51, 57, 60, 256–257`, compared with line 43.
   - **Problem.** The module docstring now says "proved with no named premise" (line 43, new). Elsewhere it keeps
     "named hypothesis" and "named hypotheses", including line 60, in a passage that was re-wrapped in version 2. The
     new modules all use "named premise".
   - **Fix.** Use "named premise(s)" throughout the next time the file is edited. The change is comment-only but
     requires a new build. Line 153 ("hypothesis `q₀ > k`") refers to a hypothesis of the `Prop` itself and should
     stay.

7. **NOTE**: `lean/PaperVII/Thm12TwoSmall.lean:13` ("proved as in the paper") and `README.md:228–231` ("follows the
   paper").
   - **Problem.** The proof has the paper's structure, with three differences:
     - The table is `smallBound`, not `H*_17`; it is larger by one at ranks 10, 11, 21, 22 and 23.
     - The values `g_17(c₁₂′)` and `g_17(arg)` are replaced by the coarse bounds `Coarse` and `C5`.
     - At `r = 32`, the subcase `q = 28` is handled together with `q = 27` (`inner2_32`), not through part (1).

     None of these affects a statement.
   - **Fix.** Add "with the table `smallBound` in place of `H*_17` and the coarse bounds `Coarse` and `C5` in place of
     the values of `g_17`" to both texts. In the Lean file, do this the next time it is edited.

8. **NOTE**: `README.md:233–235`.
   - **Problem.** The text says "the bounds below and just above `2^j` force `r_{Q_Q} ∈ {P − 1, P}`". In `pow2_step`:
     - the bounds below `2^{m−1}` force this (`realized_below_pow2`, `realized_lt_pow2`);
     - the bound just above `2^{m−1}` (`realized_pow2_add_one`) and `M(2^{m−1}) ≤ 2^m − m` instead bound `a + b`
       (the fact `hab`).
   - **Fix.** "the bounds below `2^{m−1}` force `r_{Q_Q} ∈ {P − 1, P}`, the bounds at and just above `2^{m−1}` bound
     `a + b`, and linear arithmetic …".

9. **NOTE**: `lean/PaperVII/Thm12TwoPow.lean:14–15`.
   - **Problem.** The docstring says that `ncrk_lt_pow2`, `ncrk_le_below_pow2` and `ncrk_le_pow2_add_one` come "from
     the bound `Ulog`". However, at rank `2^j − 1` `ncrk_lt_pow2` also uses `ncrk_le_pow2_sub_one` (odd doubling).
   - **Fix.** "… from `Ulog` and, at rank `2^j − 1`, `ncrk_le_pow2_sub_one`", the next time the file is edited.

10. **NOTE**: `README.md`, coverage table, lines 26–27 and 34–37.
    - **Problem.**
      - Line 26 calls `special_18` … `special_32` "induction steps". They are stand-alone theorems and take no argument
        beyond `crk L = r`.
      - Conversely, `pow2_step` (line 27) does take the induction hypotheses `H1` and `H2`, supplied by `pow2_all`.
        The note at lines 34–37 lists the lemmas that take such arguments, but not this one.
    - **Fix.**
      - Line 26: "proved by `special_18`, …".
      - Lines 34–37: add "`pow2_step` takes the bounds at `2^m` and `2^{m−1}` as arguments, supplied by `pow2_all`".

11. **NOTE**: `README.md:186`.
    - **Problem.** "`PolyDefect` asserts only that some `c > 0` exists". The same holds for `PolyDefectField` and
      `MmaxPolyDefect`.
    - **Fix.** "`PolyDefect`, `PolyDefectField` and `MmaxPolyDefect` assert only that some `c > 0` exists."

12. **NOTE**: one constant for Theorem 1.1(1) and (3) (`lean/PaperVII/StatementsField.lean:54–55`;
    `lean/PaperVII/Statements.lean:215–217`).
    - **Problem.** The paper uses one constant `c(α)` for both forms of (1) and for `δ_M(r) ≥ c(α) r^α` in (3). In
      Lean, a constant is shared within each of two `Prop`s:
      - `PolyDefectField`: both forms, for every field;
      - `MmaxPolyDefect`: `M(r)` and `δ_M`.

      No `Prop` asserts a single constant across the two. The combination follows from `MmaxPolyDefect`,
      `ncrk_eq_bc` and `sliceRank_le_and_rankBar`, but it is not stated.
    - **Fix.** Disclose this in `README.md` (Conventions or "Not formalized"), or state the combined `Prop` in a later
      version.

13. **NOTE**: wording in `README.md:5`, `:32` and `:58`.
    - **Line 5.** Change "over every field `F`" to "over every field `F : Type`". The universe restriction is otherwise
      disclosed only at lines 66 and 187.
    - **Line 32.** Add "and `AxPaperVII.lean` is regenerated", since that file also changed.
    - **Line 58.** "(auxiliary to Theorem 1.2(1))" is now incomplete. The table is also used for Theorem 1.2(2)
      (`special_18` … `special_32`, `special_64`). Change it to "(auxiliary to Theorem 1.2)".

14. **NOTE**: `README.md:245–250`.
    - **Problem.** The file names of the version-1 audit reports carry short project codes.
    - **Fix.** None recommended. The reports were published under these names with version 1, and they cite each other
      by these names. The name of this report avoids the pattern.

15. **NOTE**: packaging.
    - **Problem.** The README's build description depends on files produced at packaging. Any edit to a `.lean` file
      (items 4, 6, 7, 9) would make the recorded build stale.
    - **Fix.**
      - Generate `lean/BUILD_ORDER.txt` from the order of the hash lines in `build_final/RESULTS.txt`. That order is
        the compile order, and it respects the dependencies (see Confirmed).
      - Generate the status table from this build record.
      - If any `.lean` file is edited, rebuild and replace `build_final/`.

## Confirmed

- **Tree.** The release has 159 `.lean` files.
  - 153 of them are byte-identical to version 1.
  - `lean/PaperVIICheck/AxPaperVII.lean` is regenerated, and four modules are new.
  - `lean/PaperVII/Statements.lean` changes only in comments. With comments removed, the version-1 and version-2
    files are token-for-token identical (1595 tokens), so `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds` and
    `MmaxPow2Bound` are unchanged.
- **Statement faithfulness.**
  - **Theorem 1.2(2).** `SmallBounds K` and `Pow2Bound K` state Theorem 1.2(2) for matrix spaces over `K`.
    - Over an infinite `K`, `crk` is the generic rank, so these are the bounds on `M_K(r)`.
    - The natural-number forms are additive (for example `ncrk L + e + 1 ≤ 2^(e+1)`), so nothing truncates.
    - `Mmax r` is an `sSup` over a set bounded by `2r − 1` (`Mmax_le`), so `Mmax r ≤ b` is a real bound.
  - **The paper's quantities.**
    - `crkBar L` is the `crk` of `PaperIII.bc (AlgebraicClosure F) L`, the `F̄`-span of `L` in `Mat(F̄)`. This is the
      paper's `crk(L)`.
    - `ncrk L` is the minimal compression size over `F`, the paper's `ncrk_F(L)`. By `PaperIII.ncrk_bc_eq`, it equals
      the size over `F̄`.
    - `rankBar T` is `PaperIII.genRank (AlgebraicClosure F) T`, the supremum over `x ∈ F̄^a` of
      `rank ∑ᵢ xᵢ T_{i,·,·}`. Ranks are bounded, so this supremum is a maximum. It is the paper's `r`.
    - `PaperIII.sliceRank T` is the least number of rank-one slices along any of the three modes, which is `SR_F(T)`.
  - **The every-field `Prop`s.**
    - `PolyDefectField` has one `c > 0` for both forms and for every field `F : Type`. This is uniform in `F`, which is
      stronger than the paper's statement for a fixed `F`.
    - `quarterField`, `fifthField` and `LogBoundField` give both forms.
    - `SmallBoundsField` and `Pow2BoundField` cover matrix spaces only, as in the paper.
  - **Vacuity.** I found nothing that makes a statement vacuous:
    - The real-valued forms assume `r ≥ 1`, so `rpow` has base at least 1 and exponent in `(0, 1)`.
    - With `r ≥ 16`, `Nat.log 2 r` is `⌊log₂ r⌋`.
    - All natural-number comparisons are additive.
  - **Universe restrictions.** The restrictions `F : Type` and index types in `Type` are disclosed in the
    `StatementsField.lean` docstring, the README headline list and "Not formalized".
- **Proofs.** Each of the following proves exactly its `Prop`: `smallBounds`, `mmaxSmallBounds`, `pow2Bound`,
  `mmaxPow2Bound`, `polyDefectField`, `quarterField`, `fifthField`, `logBoundField`, `smallBoundsField` and
  `pow2BoundField`.
  - The only extra argument is `[Infinite K]`, in the `K`-forms. There is no named premise.
  - The every-field forms apply the infinite-field results at `AlgebraicClosure F`, through `PaperIII.ncrk_bc_eq` and
    the `rfl` identification of the two `crk` and `ncrk` definitions.
- **Soundness, text checks.**
  - The four new files and `Statements.lean` contain none of: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
    `implemented_by`, `@[extern]`, `opaque`, `set_option`, macro or elaborator definitions, notation, or instances.
    `decide`, which the kernel checks, appears 6 times.
  - Across the whole tree, the only `set_option` is a linter option in an unchanged vendored `MLNC` file.
- **Axiom check.** The 27 `PaperVII` modules declare 209 theorems and lemmas: 79 `theorem` and 130 `lemma`.
  `Statements` and `StatementsField` declare none.
  - `lean/PaperVIICheck/AxPaperVII.lean` prints all 209, plus 33 main results, for 242 lines in total.
  - It imports `PaperVII.EveryField`, whose import closure contains every other `PaperVII` module.
- **Build (`build_final/`).**
  - **Return codes and hashes.** All 159 modules report `rc=0`, and the `ALLDONE` line is present. The 159 hashes in
    `RESULTS.txt` equal the SHA-256 of the current sources.
  - **Outputs.** The 156 library `.out` files are empty. The three axiom-check outputs contain only `#print axioms`
    results, each within `[propext, Classical.choice, Quot.sound]`:
    - `AxPaperVII`: 242 results for 242 commands, in the file's order;
    - `AxPaperVI`: 171;
    - `PaperIIIAxioms`: 161.
  - **Order and options.** By the timestamps, every module started after all its project imports had finished, and at
    most four modules ran at once. The compile options are the ones stated in `README.md` § Building.
- **Documentation.** I confirmed the following against the sources:
  - The module list and counts: 27 `PaperVII` modules, the 90 + 2 + 39 vendored files, 159 in total.
  - The vendored-use list: every `PaperIII` name that the new modules use is listed.
  - The headline lists.
  - The premise and field columns of the new coverage rows.
  - The every-field transfer text.
  - The new module docstrings.

  The exceptions are the items above.
- **Hygiene.** The new and changed files and the two notes contain no file-system paths, user or host names, AI model
  or company names, or project-management words. The only project codes are in item 14. The house term
  "premise-free" is used, and the README says "named premise(s)" throughout.
