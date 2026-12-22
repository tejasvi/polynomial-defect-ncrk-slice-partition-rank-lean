# Delta audit of the PaperVII Lean 4 companion record, version 2, after the fixes

## Scope

- **The fixes** made in response to `audits/AUDIT_P7V2_FINAL_1.md` (1 MUST, 4 SHOULD, 12 NOTE), as described in
  `audits/AUDIT_P7V2_FINAL_1_RESPONSE.md`. I did not take the response's word for any of them.
- **Lean files changed since that audit:** `lean/PaperVII/Statements.lean`, `PRBound.lean`, `PolyGeneral.lean`,
  `SmallRanks.lean`, `LogMain.lean` and `lean/PaperVIICheck/AxPaperVII.lean`. File dates show that no other source
  file changed after the audit.
- **Documentation:** the `README.md` draft and its coverage table. I also read the packaging step that generates the
  status table, `VERIFICATION.md` and `build_final/`, but did not run it.
- **Build record:** the final full build, read in the raw form from which `build_final/` is generated: `RESULTS.txt`,
  the 155 compiler outputs and the per-module timing records, which are not shipped.
- **Method:** reading, SHA-256 hashing and scripted comparison only. Nothing was compiled.
  - Where the README describes changes since version 1, I compared with the published version-1 sources.
  - I did not re-read the paper. Statements about it (its bound `U`, Paper VI's theorem numbers) rest on the
    earlier audit and on the vendored sources.
- **Line numbers:** Lean line numbers are those of the current files. README locations are given by section, because
  line numbers move when the status and coverage tables are inserted.

## Verdict

**PASS-with-fixes.**
- **The release gate (MUST-1) is met.** A full build of exactly the released sources compiled all 155 modules with
  exit code 0. Every recorded source hash equals the released file, and every library output is empty. All three
  axiom checks print the expected number of lines (180, 171, 161), each within
  `[propext, Classical.choice, Quot.sound]`.
- **The Lean edits since the audit are as claimed.** They change comments, plus the mechanical renaming of `T2` to
  `smallBound`. With comments removed, every changed file is token-for-token identical to its pre-fix version once the
  name is substituted. So no statement, proof or value changed.
- **Of the 17 earlier findings, 16 are resolved and one (item 5) is partly resolved.**
- **One new SHOULD item (S1):** the sentence added under the coverage table misdescribes `defect_induction`. The fix is
  to documentation only and needs no rebuild.
- **Six new NOTE items (N1–N6),** all optional.

## The 17 earlier findings

| # | Severity | Status | Evidence |
|---|---|---|---|
| 1 | MUST | Resolved | Final build of the released sources: 155/155 modules with exit code 0. All 155 hashes equal the released files. The 152 library outputs are empty. Axiom checks: 180, 171 and 161 lines. See "Confirmed". |
| 2 | SHOULD | Resolved | § Contents and provenance: "All 90 of its `.lean` files …". All 90 are byte-identical. That record's `lean/` tree has four other files: `BUILD_ORDER.txt` and `lakefile.toml` (replaced, as stated), and `LICENSE` and `lean-toolchain` (identical). |
| 3 | SHOULD | Resolved, with one omission (N2) | The change list now names `Ulog` and `Usmall`, the statements of `Ulog_small`, `Ulog_def_small` and `case_m4`, the signatures of `ncrk_le_Ulog`, `logBound` and `mmaxLogBound`, and the removal of `H17s_le_Ulog`. |
| 4 | SHOULD | Resolved | `Statements.lean:251–255` (the `PRQuarter` docstring) and `PRBound.lean:15–16` name `prQuarter_final` and `prQuarter_holds`. |
| 5 | SHOULD | Partly resolved (S1, N1) | The convention is now stated under the coverage table, but its example is wrong for `defect_induction`. |
| 6 | NOTE | Resolved | § Changes since version 1, third bullet, and § What is formalized. "Remain" now refers only to the version-1 forms. |
| 7 | NOTE | Resolved | "Discharges" at `Statements.lean:49`, `PRBound.lean:15` and `PolyGeneral.lean:21`; `Final.lean:11` already used it. No "proves `Base5`/`Base8`" wording remains. |
| 8 | NOTE | Resolved | The README names version 6, Lean `v4.35.0` and the same Mathlib commit. The module-system sentence is limited to the 38 `PaperIII` modules. All 39 `.lean` files match the record's archive, read in memory. The DOI was not resolved online. |
| 9 | NOTE | Resolved (no change needed) | The generated status table, which precedes § Building, has a "Mathlib" row with the commit. |
| 10 | NOTE | Resolved | `SmallRanks.lean:23–26` and § Proof route list `2c − n ≥ 1` and `n ≤ 4` for `1 ≤ c ≤ 3`, `2c − n ≥ 2` for `c ≥ 4`, and `crk ≤ ncrk`. |
| 11 | NOTE | Resolved | `SmallRanks.lean:13–15` and § Proof route. Checked: with the value 17 at rank 11, `Ulog 10 = Ulog 11`, and `Ulog_strictMono` (`LogArith.lean:81`) would fail. |
| 12 | NOTE | Resolved | The coverage row for Theorem 1.2(1), and § Proof route ("equals the paper's `U` except at `10` and `11`"). The docstring at `LogArith.lean:26` is unchanged, but the module docstring (lines 10–11) states the change, which suffices. |
| 13 | NOTE | Resolved | § Headline results, "Small ranks" bullet. |
| 14 | NOTE | Resolved | § Contents and provenance, PaperVI bullet. `comp_blocks` (`PaperVI/CompIneq.lean`), `comp_transport` (`PaperVI/Span.lean`) and `finrank_map_eq_rank` (`PaperVI/Residual.lean`) are used in `Step2.lean` and `Adapt.lean`. |
| 15 | NOTE | Resolved | `Statements.lean:51` and `:84`, the README and the coverage table cite Proposition 3.5, as `PaperIIIBase.lean:14` and `:43` already did. No bare "Paper III, Theorem 1.2(1)" citation for `M(8) ≤ 13` remains. |
| 16 | NOTE | Resolved by the packaging step | The packaging redacts the host field of `RESULTS.txt` and copies only the `.out` files, with timing lines removed. In this build the host name occurs once, on the first line of `RESULTS.txt`, and in no output. No file-system path remains after the filtering. The packaged copy did not exist yet. |
| 17 | NOTE | Resolved | `T2` is now `smallBound`; see "Confirmed". |

## New findings

**S1. SHOULD: the sentence under the coverage table misdescribes `defect_induction`.**
- **Where:**
  - `README.md`, the sentence under the coverage table: "induction steps such as `special_14` and `defect_induction`
    also take the induction hypothesis as an argument";
  - the response, SHOULD-5, repeats it.
- **Problem:**
  - `defect_induction` (`lean/PaperVII/PolyMain.lean:39–45`) is not an induction step and takes no induction
    hypothesis. It carries out the strong induction itself (line 47). Its hypotheses are a base range `hbase` (the
    bound for `1 ≤ crk L ≤ R0`) and thresholds `hthr`.
  - The coverage-table lemmas that take hypotheses of their own are these:
    - `special_14` … `special_20`: `hIH`;
    - `master_step`: `hN` and `hmin` (`lean/PaperVII/Step2.lean:167–168`);
    - `poly_contra`: the thresholds `T1`–`T4` and the bounds at smaller ranks (`lean/PaperVII/PolyStep.lean:75–92`).
- **Fix (README only):** "The "Premises" column lists named hypotheses and field assumptions, not the hypotheses of a
  lemma's own statement: for example the induction hypothesis `hIH` of `special_14` … `special_20`, `hN` and `hmin` of
  `master_step`, the threshold and smaller-rank hypotheses of `poly_contra`, and `hbase` and `hthr` of
  `defect_induction`."

**N1. NOTE: "(no hypothesis)" for `ncrk_le_smallBound`.**
- **Where:** the coverage row "Proof of Theorem 1.2(1), the base range". The response (SHOULD-5) says the same.
- **Problem:** `ncrk_le_smallBound` takes `h : crk L ≤ 31` (`lean/PaperVII/SmallRanks.lean:333–334`). This is a
  condition of its own statement, not a named hypothesis.
- **Suggested:** "(no named hypothesis)" or "(no hypothesis besides `crk L ≤ 31`)".

**N2. NOTE: the change list omits `Ulog_of_lt`.**
- **Where:** § Contents and provenance, first bullet ("the statements of the internal lemmas `Ulog_small`,
  `Ulog_def_small` and `case_m4`").
- **Problem:**
  - I compared the declaration statements with version 1. The statement of `Ulog_of_lt` also changed, from
    `Ulog t = H17s t` to `Ulog t = Usmall t` (`lean/PaperVII/LogArith.lean:29`).
  - The internal `ncrk_le_Ulog_aux` also loses `H17Base'`.
  - Nothing else changed in statement, and nothing else was added or removed. The earlier audit's list also missed
    `Ulog_of_lt`.
  - So the response's "in full" (SHOULD-3) is not quite true.
- **Suggested:** add `Ulog_of_lt` to the list, and optionally `ncrk_le_Ulog_aux` to the changed signatures.

**N3. NOTE: "`21` follows by doubling" can be read as a table value.**
- **Where:** `lean/PaperVII/SmallRanks.lean:13`; § Proof route ("`21`, `22`, `23` follow by doubling").
- **Problem:** `21` is also a value of the table (`smallBound 13 = 21`). The rank is meant.
- **Suggested:** "the values at ranks `21`, `22`, `23`". In the Lean file, change this only in a later version, since any
  source edit invalidates the build record.

**N4. NOTE: line layout after the renaming.**
- **Where:**
  - `lean/PaperVII/SmallRanks.lean` lines 11, 17, 42–45 and 170–171, which are 122 to 179 characters long;
  - `lean/PaperVII/Statements.lean:51–53`, where a re-wrapped sentence leaves a short line.
- **Problem:** cosmetic only. Every other `PaperVII` line, and all of version 1, is at most 119 characters.
- **Suggested:** re-wrap in a later version. This changes whitespace only, but it would need a rebuild.

**N5. NOTE: fixed text in the generated status table.**
- **Where:** `README.md` § Status, row "Build": "0 errors, 0 warnings".
- **Problem:** the packaging fills in the module counts, but writes this phrase as fixed text, without deriving or
  checking it from the compiler outputs. It is true for this build: all 152 library outputs are empty.
- **Suggested:** derive the phrase from the outputs, or stop the packaging when an output is non-empty.

**N6. NOTE: § Review mentions a single version-2 audit.**
- **Where:** `README.md` § Review ("an independent audit of its changes (`audits/AUDIT_P7V2_*.md`)"), and the status
  row "Review".
- **Suggested:** as for version 1, name the files: the final audit `audits/AUDIT_P7V2_FINAL_1.md` with its response,
  and this delta check, `audits/AUDIT_P7V2_FINAL_2.md`.

## Confirmed

- **The Lean edits since the audit:**
  - With comments removed, each of the six changed files equals its pre-fix version once the identifier `T2` is
    replaced by `smallBound`, as a whole name or as an underscore-separated part of one. That is 111 replacements: 96
    in `SmallRanks.lean`, 5 in `LogMain.lean` and 10 in `AxPaperVII.lean`. The match is token for token and includes
    whitespace.
  - `Statements.lean`, `PRBound.lean` and `PolyGeneral.lean` changed in comments only.
  - No `T2` identifier remains. The `T2` binders in `PolyMain`, `PolyExplicit` and `PolyStep` are unrelated local
    names (`T1`–`T4`), unchanged since version 1.
  - `smallBound` names occur nowhere else in the tree, so there is no clash. The table's list of values is unchanged.
- **Old and new names:** the earlier audit's `T2`, `T2_values`, `T2_le_succ`, `T2_mono`, `T2_coarse`, `T2_one`,
  `T2_dbl`, `T2_le_Ulog`, `ncrk_le_T2_aux` and `ncrk_le_T2` are now `smallBound`, `smallBound_values`, …,
  `ncrk_le_smallBound_aux` and `ncrk_le_smallBound`.
- **Comparison with the published version 1:**
  - `Statements`, `PolyExplicit`, `PolyGeneral` and `PRBound` differ only in comments.
  - The other 12 shared `PaperVII` modules are byte-identical.
  - `LogArith`, `LogBound` and `LogMain` changed as the README says, with the omission noted in N2.
- **Vendored files, byte-identical:**
  - the 90 `.lean` files from the PaperVI record version 1;
  - the four `Bridge` files, against the PaperIV record version 1;
  - the 39 `.lean` files of the Paper III record.
- **Table values:** I recomputed Paper VI's `H*_17` from `lean/PaperVI/H17.lean`. `smallBound` exceeds it by one at
  ranks 10, 11, 21, 22 and 23, and equals it elsewhere.
- **Axiom check file:** `AxPaperVII.lean` has 180 `#print axioms` lines. They are 23 main results plus the 157
  distinct theorem and lemma names of the 23 `PaperVII` modules (set equality checked), and include
  `ncrk_le_smallBound` and `prQuarter_holds`.
- **Build order:** `lean/BUILD_ORDER.txt` is generated from the wave list used by the build. It has 70 waves of at
  most four files and covers each of the 155 files once. Every import lies in an earlier wave.
- **Build record (`build_final/`):**
  - `RESULTS.txt` records 155 source hashes. Recomputed with SHA-256 over the release paths, all 155 equal the
    released files.
  - 155/155 modules have exit code 0. They started in the 70 waves of `BUILD_ORDER.txt`, in order, each wave after the
    previous one finished, at most four at a time.
  - All 152 library outputs are empty (0 bytes).
  - `AxPaperVII` prints 180 lines, in the order of its source; `AxPaperVI` prints 171 and `PaperIIIAxioms` 161.
    Every line is within `[propext, Classical.choice, Quot.sound]`; some lines list a subset.
  - The timing records give `--threads=1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false` for
    every module. They also show the reused olean directory described in § Building.
- **Forbidden constructs:** none in the `PaperVII` and check files.
- **Hygiene:** the new and changed text contains no file-system paths, user or host names, project-management
  vocabulary, internal codes, or model or company names. This covers the Lean comments, the README draft, the
  coverage table and the response.
