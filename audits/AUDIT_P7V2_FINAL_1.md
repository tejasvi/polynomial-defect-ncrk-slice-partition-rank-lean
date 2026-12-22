# Final audit of the PaperVII Lean 4 companion record, version 2

## Scope

- **Lean sources of version 2, compared with version 1:**
  - new modules `lean/PaperVII/PaperIIIBase.lean`, `lean/PaperVII/SmallRanks.lean` and `lean/PaperVII/Final.lean`;
  - changed modules `lean/PaperVII/LogArith.lean`, `lean/PaperVII/LogBound.lean` and `lean/PaperVII/LogMain.lean`;
  - modules said to change only in comments: `lean/PaperVII/Statements.lean`, `PolyExplicit.lean`,
    `PolyGeneral.lean` and `PRBound.lean`;
  - the regenerated check file `lean/PaperVIICheck/AxPaperVII.lean`;
  - the late additions: `lean/Bridge/Encode.lean`, `lean/Bridge/Main.lean`, and `prQuarter_holds` in `Final.lean`.
    I audited the release copy as it stood at the end of the audit, including these.
- **Vendored files.** I checked byte identity with SHA-256:
  - `lean/PaperIII/` (38 files) and `lean/AxiomsCheck/PaperIIIAxioms.lean`, against the source archive of the
    Paper III Sections 3–4 Lean record. The archive was read in memory, not extracted.
  - `lean/PaperVI/`, `lean/PaperVICheck/`, `lean/PaperIV/`, `lean/TensorRanksII/`, `lean/MLNC/`,
    `lean/Bridge/Iface.lean` and `lean/Bridge/Mmax.lean`, against the `lean/` tree of the PaperVI Lean record
    version 1.
  - `lean/Bridge/Encode.lean` and `lean/Bridge/Main.lean`, against `lean/Bridge/` of the PaperIV Lean record version 1.
  - Beyond that, I read vendored modules only where the new code uses them. These were `PaperIII/Defs`,
    `FinalForms`, `SuperLogSpaces`, `Thm12One`, `ExactTable` and `AnyField`; `TensorRanksII/NcrkDefs`;
    `PaperVI/H17`, `Exact1213`, `Statements`, `Core9` and `M11Upper`; `PaperIV/Rig4Final` and `Thm13PR`; and
    `Bridge/*`.
- **Documentation:** the draft `README.md` and its coverage table. The status table was still a placeholder.
- **The paper:** Theorems 1.1 and 1.2, Proposition 2.2, and Section 4 (the proof of Theorem 1.2).
- **Build record:** the complete one available during the audit, a full rebuild of an earlier snapshot of the
  release copy (see item 1).
- **Method:** reading and hashing only. Nothing was compiled.

README line numbers below refer to the reviewed draft. They shift by the size of the status table once it is filled.

## Verdict

**PASS-with-fixes.**
- I found no soundness or statement-faithfulness problem in the version-2 sources:
  - `base5`, `base8` and `crk_le_ncrk'` prove exactly `Base5 K`, `Base8 K` and `crk M ≤ ncrk M`. They rest on
    `rfl` identities between textually identical definitions.
  - The four `_final` theorems state the version-1 `Prop`s, with `Base5` and `Base8` removed.
  - `LogBound K` and `MmaxLogBound` are unchanged. `logBound` and `mmaxLogBound` take no hypothesis.
  - `prQuarter_holds` states the version-1 `Prop` `PRQuarter F n a b` for `F, a, b : Type`. The universe restriction
    is documented.
  - All vendored files are byte-identical to the records named in the README.
- One MUST item (item 1): the build record does not yet cover the final release copy. Two files in it were never
  compiled and three were changed after the build. This blocks the release until the planned final rebuild is
  done.
- Four SHOULD items, all on documentation, and twelve optional NOTE items.

## Findings

**1. MUST (release gate): the build record does not cover the release copy as released.**
- **Where:**
  - `README.md` § "Status" (the status table, still a placeholder) and § "Building" (lines 113–122);
  - `build_final/`.
- **Problem:** the only complete build record is a full rebuild of 153 modules, all with exit code 0. It used an
  earlier snapshot of the release copy. The release copy now has 155 modules:
  - `lean/Bridge/Encode.lean` and `lean/Bridge/Main.lean` were not compiled at all.
  - `lean/PaperVII/Final.lean` differs from the compiled source. It now imports `Bridge.Main` and adds
    `prQuarter_holds` (`Final.lean:6`, `:50–54`).
  - `lean/PaperVIICheck/AxPaperVII.lean` differs too: it has two more `#print axioms` lines for `prQuarter_holds`.
  - `lean/PaperVII/Statements.lean` differs in comments only.
  - So the headline result `prQuarter_holds` has never been compiled in this tree, and its axioms have never been
    printed. The README's statement that every module was compiled from source, importing only oleans written
    earlier in the same run, cannot be supported by that record.
- **Mitigating evidence:**
  - The two bridge files are byte-identical to those of the PaperIV Lean record version 1. That record's build used
    the same Lean `v4.35.0` and the same Mathlib commit. It compiled both files with exit code 0, and it reports
    `MLNCBridge.PaperIII_Thm13_holds` within `[propext, Classical.choice, Quot.sound]`.
  - The new Lean code in `Final.lean` is a one-line application.
- **Fix:** run the final full rebuild of the release copy, from source and in dependency order. Fill the status
  table and `build_final/` from that rebuild only, after checking:
  - 155/155 modules with exit code 0;
  - every source hash in `RESULTS.txt` equal to the released file;
  - empty compiler output for every library module;
  - `AxPaperVII` prints 180 lines (157 distinct theorem and lemma names plus 23 main-result lines), including
    `prQuarter_holds`, each within `[propext, Classical.choice, Quot.sound]`;
  - `AxPaperVI` (171 lines) and `PaperIIIAxioms` (161 lines) are likewise clean.

**2. SHOULD: "Its whole `lean/` tree is included; each file is byte-identical" is literally false.**
- **Where:** `README.md` § "Contents and provenance", PaperVI-record bullet (lines 81–83).
- **Problem:**
  - The PaperVI record's `lean/` tree also contains `BUILD_ORDER.txt` and `lakefile.toml`. This release must ship
    its own versions of both, at the same paths, to cover the new modules.
  - So "each file is byte-identical to the file of the same path in that record" fails for those two files.
  - The claim holds for every `.lean` file: 90 of 90, checked.
  - The same sentence was in version 1.
- **Fix:** "Every Lean source file of its `lean/` tree is included, byte-identical to the file of the same path in
  that record (the build files `lean/BUILD_ORDER.txt` and `lean/lakefile.toml` are this record's own):".

**3. SHOULD: the change list understates the changes to `LogArith`, `LogBound` and `LogMain`.**
- **Where:** `README.md` § "Contents and provenance", lines 76–78 ("changes the proofs in `LogArith`, `LogBound` and
  `LogMain`").
- **Problem:** besides proofs, version 2 changes the following:
  - the definition `Ulog` (`LogArith.lean:27`), with the new definition `Usmall` (`:24`);
  - the statements of `Ulog_small` (`:56`), `Ulog_def_small` (`:112`, which gains `t ≠ 10`) and `case_m4`
    (`LogBound.lean:39`, one more disjunct);
  - the signatures of `ncrk_le_Ulog_aux`, `ncrk_le_Ulog`, `logBound` and `mmaxLogBound`, which lose the `H17Base'`
    argument (`LogMain.lean:26`, `:105`, `:110`, `:118`);
  - it also removes the lemma `H17s_le_Ulog`, replaced by `T2_le_Ulog` in `SmallRanks.lean`. Nothing else was
    removed.
- **Fix:**
  - Write "changes definitions, lemma statements and proofs in `LogArith`, `LogBound` and `LogMain`".
  - In "Changes since version 1", state the signature changes of `logBound`, `mmaxLogBound` and `ncrk_le_Ulog`, and
    the removal of `H17s_le_Ulog`.

**4. SHOULD: the docstring of the headline `Prop` `PRQuarter` is out of date.**
- **Where:** `lean/PaperVII/Statements.lean:249–251` ("Proved as `prQuarter` from named hypotheses."). Also the
  module docstring `lean/PaperVII/PRBound.lean:12–16`.
- **Problem:** `PRQuarter F n a b` is now also proved with no named hypothesis for `F, a, b : Type`
  (`prQuarter_holds`, `Final.lean:52`). This docstring is the one a reader sees next to the definition. The
  module docstring of `Statements.lean` (lines 56–57) already says so.
- **Fix:** comment-only:
  - At `Statements.lean:251`: "Proved as `prQuarter` from named hypotheses, and with no named hypothesis for
    `F, a, b : Type` as `prQuarter_holds` (`Final.lean`)."
  - Add the same sentence to `PRBound.lean:15–16`.

**5. SHOULD: the coverage table's "Premises" column does not say what it lists. The new row reads as standalone.**
- **Where:** `README.md`, coverage table:
  - the row "Proof of Theorem 1.2(1), the base range … | `ncrk_le_T2`; `special_14`, `special_16`, `special_17`,
    `special_20` | none (infinite `K`)";
  - also the rows for `master_step`, `poly_contra` and `defect_induction`.
- **Problem:**
  - `special_14` … `special_20` (`SmallRanks.lean:179`, `:203`, `:227`, `:270`) each take the induction hypothesis
    `hIH : ∀ c s, c < t → Realized K c s → s ≤ T2 c` as an explicit `Prop`-valued premise.
  - Only `ncrk_le_T2` is free of premises.
  - The column follows a convention: it lists named hypotheses and field assumptions, not a lemma's own hypotheses
    (`master_step` likewise has `hN` and `hmin`). The table never states that convention.
  - So "none" next to `special_14` suggests that `special_14` alone proves `M(14) ≤ 24`.
  - This is not a soundness issue: `ncrk_le_T2` is the premise-free statement, and its type has no premise beyond
    `crk L ≤ 31`.
- **Fix:** do either of these:
  - add under the table: "The Premises column lists named hypotheses and field assumptions; hypotheses that belong
    to a lemma's own statement (for example the induction hypothesis of `special_14` … `special_20`, or `hN`, `hmin`
    of `master_step`) are not listed";
  - or split the row: `ncrk_le_T2`, none; `special_*`, "the table below `t` (induction hypothesis)".

**6. NOTE: "remains" is used for `prQuarter_final`, which is new.**
- **Where:** `README.md` line 35 ("The form with the hypothesis, for arbitrary universes, remains
  (`prQuarter_final`)") and lines 130–131 ("… `prQuarter`, `prQuarter_final`) remain alongside them").
- **Problem:** version 1 had `prQuarter`, with three hypotheses. `prQuarter_final` first appears in version 2
  (`Final.lean:47`).
- **Suggested:** "Version 2 also provides `prQuarter_final`, with `PaperIII_Thm13` as its only hypothesis, for
  arbitrary universes."

**7. NOTE: "proves `Base5` and `Base8`" should read "discharges".**
- **Where:** `Statements.lean:49` and `PRBound.lean:15` ("`prQuarter_final` … proves `Base5` and `Base8`");
  `PolyGeneral.lean:20–21` ("`deltaQuarter_final` and `mmaxQuarter_final` … prove them").
- **Problem:** these theorems apply `base5` and `base8`, which are proved in `PaperIIIBase.lean`. They do not prove
  the bounds themselves.
- **Suggested:** "discharges `Base5` and `Base8` with `base5`, `base8` (`PaperIIIBase.lean`)".

**8. NOTE: the description of the vendored Paper III record could be more exact.**
- **Where:** `README.md` lines 91–94.
- **Suggestions:**
  - Name the record version, as the other two provenance bullets do. The vendored files match version 6 of that
    record (38 library modules and one axiom-check file, Lean `v4.35.0`, the same Mathlib commit as here).
  - "These files use Lean's module system" is true of the 38 `PaperIII` modules. The axiom check
    `AxiomsCheck/PaperIIIAxioms.lean` is an ordinary file.
  - The DOI `10.5281/zenodo.25500860` could not be checked offline.

**9. NOTE: "the commit above" needs the status table to give the Mathlib commit.**
- **Where:** `README.md` line 115.
- **Problem:** nothing above that line names a commit until the status table is filled.
- **Suggested:** as in version 1, include "Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`" in the status table.

**10. NOTE: the proof-route text for `special_*` leaves out two of the facts used.**
- **Where:** `README.md` lines 195–196 ("using only coarse bounds on smaller ranks (`2c − n ≥ 1` for `c ≥ 1`, `≥ 2`
  for `c ≥ 4`)").
- **Problem:** the linear arithmetic also uses two more facts:
  - `n ≤ 4` for `c ≤ 3`, part of `T2_coarse` (`SmallRanks.lean:59–62`);
  - `crk ≤ ncrk`, through `realized_le` (`:95–97`), which comes from the Paper III record (`crk_le_ncrk'`).
- **Suggested:** add "(and `n ≤ 4` for `c ≤ 3`), together with `crk ≤ ncrk`".

**11. NOTE: the "+1" of the table `T2` is explained only at ranks 10 and 21.**
- **Where:** `SmallRanks.lean:12–13` and `README.md` lines 191–192 ("larger by one; so the bound `M(10) ≤ 16` … is not
  used").
- **Problem:**
  - Taking `T2(10) = 17` accounts for ranks 10 and 21.
  - At rank 11, and hence at 22 and 23, the table is also larger by one, although `M(11) ≤ 17` is proved and used
    (`SmallRanks.lean:320`). The value 18 is a choice. It keeps `T2 = Ulog` below 16, where `Ulog` must stay
    strictly increasing after `Ulog(10) = 17`.
- **Suggested:** one clause saying so.

**12. NOTE: `ncrk_le_Ulog` sits in the Theorem 1.2(1) coverage row, but `Ulog` is not the paper's `U`.**
- **Where:** `README.md`, coverage row "Theorem 1.2(1) … | `logBound` (`LogBound K`), `ncrk_le_Ulog`". Also
  `LogArith.lean:26` ("The bound of Theorem 1.2: …").
- **Problem:**
  - `Ulog` equals the paper's `U` (Section 4) except at `r = 10, 11`, where it takes the values 17 and 18 instead of
    16 and 17.
  - The headline `Prop`s `LogBound K` and `MmaxLogBound` do not mention `Ulog`; it is internal.
- **Suggested:** mark `ncrk_le_Ulog` as the formal counterpart of `M(r) ≤ U(r)`, with `U` changed at 10 and 11. Or
  move it to a proof-of row.

**13. NOTE: the "Small ranks" headline bullet does not say these values are Paper VI results.**
- **Where:** `README.md` lines 45–47.
- **Problem:**
  - `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29` are Paper VI's Theorem 1.2(2), and `M(20) ≤ 36` is `H*_17(20)` of
    Paper VI.
  - The proof-route section (lines 197–198) says this; the headline bullet does not.
  - In Lean they are field-wise statements about `ncrk` over infinite `K`, not `Mmax` statements.
- **Suggested:** add "(auxiliary to Theorem 1.2(1); these values are Paper VI's, proved here by a different route)".

**14. NOTE: the vendored-use list does not mention the PaperVI helper lemmas.**
- **Where:** `README.md` lines 106–108.
- **Problem:** `comp_blocks`, `comp_transport` and `finrank_map_eq_rank` (used by `Step2.lean` and `Adapt.lean`)
  are not mentioned. This predates version 2.
- **Suggested:** "… and helper lemmas (for example `comp_blocks`)".

**15. NOTE: two different citations for `M(8) ≤ 13`.**
- **Where:** `Statements.lean:50` and `:82` say "Paper III, Theorem 1.2(1)". `PaperIIIBase.lean:14` and `:43`, and
  `README.md` lines 110–111, say "Paper III, Proposition 3.5".
- **Problem:** both are defensible. Proposition 3.5 (case `r = 8`) proves the bound, and the exact table of
  Theorem 1.2(1) contains `M(8) = 13` (`PaperIII/ExactTable.lean`). Still, the record cites it two ways.
- **Suggested:** use one form throughout, for example "Paper III, Proposition 3.5 (an entry of Theorem 1.2(1))".

**16. NOTE: packaging hygiene of `build_final/`.**
- **Problem:** the raw build output names the build host on the first line of `RESULTS.txt`. Its per-module timing
  files contain absolute paths.
- **Suggested:** do as in version 1: redact the host and ship only `RESULTS.txt` and the `.out` files.

**17. NOTE: the identifier `T2` looks like an internal code.**
- **Where:** `SmallRanks.lean:34`.
- **Problem:** the table's name looks like a `T<number>` code.
- **Suggested:** no action needed now. A descriptive name such as `smallTable` could be used in a later version.

## Confirmed

- **Byte identity:**
  - All 38 `lean/PaperIII/*.lean` files and `lean/AxiomsCheck/PaperIIIAxioms.lean` match the archive members
    `lean/PaperIII/*.lean` and `lean/AxiomsCheck/PaperIIIAxioms.lean`. The archive's only other member is
    `lean/DEPS.txt`, its import graph.
  - These 90 files match the PaperVI record version 1: `PaperVI` (16), `PaperVICheck` (1), `PaperIV` (24),
    `TensorRanksII` (10), `MLNC` (37), and `Bridge/Iface.lean` and `Bridge/Mmax.lean`.
  - `Bridge/Encode.lean` and `Bridge/Main.lean` match the PaperIV record version 1. So do `Bridge/Iface.lean` and
    `Bridge/Mmax.lean`, and every `MLNC`, `TensorRanksII` and `PaperIV` file the two records share.
- **`rfl` identities are genuine:**
  - `PaperIII.crk`, `PaperIII.IsCompression` and `PaperIII.ncrk` (`PaperIII/Defs.lean:28–38`) have the same bodies as
    `TensorRanksII.crk`, `IsCompression` and `ncrk` (`TensorRanksII/NcrkDefs.lean:35–49`). Both use the variable
    context `{K : Type*} [Field K] {m n : Type*} [Fintype n]`.
  - The `PaperIII` definitions are exposed (`@[expose] public section`). So `crk_eq_paperIII` and
    `ncrk_eq_paperIII` (`PaperIIIBase.lean:29–34`) are plain definitional unfoldings.
- **`base5`, `base8`, `crk_le_ncrk'`** (`PaperIIIBase.lean:37`, `:44`, `:51`):
  - `base5 [Infinite K] : Base5 K` and `base8 [Infinite K] : Base8 K`, for `K : Type*`.
  - `crk_le_ncrk'` proves `crk M ≤ ncrk M` over every field, for index types in `Type`.
  - They use `PaperIII.ncrkBound_five_final` and `ncrkBound_eight_final`. Both hold over every infinite field,
    through `alt3Classification`, which is a theorem (`Alt3Class.lean:681`).
  - They also use `PaperIII.crk_le_ncrk`, which holds over every field.
  - `NcrkBound`'s extra `DecidableEq` binders are supplied by `classical`.
- **`SmallRanks.lean`:**
  - The list in `T2` is the documented one.
  - I recomputed `H*_17(0..31)` from `PaperVI/H17.lean:32–37`. `T2` exceeds it by exactly one at ranks 10, 11, 21,
    22 and 23, and equals it elsewhere.
  - `ncrk_le_T2 [Infinite K] {m n : Type} … (h : crk L ≤ 31) : ncrk L ≤ T2 (crk L)`.
  - The base cases each use one bound:
    - `ncrk_le_six_of_crk_eq_four`, from `TensorRanksII`;
    - `base5` and `base8`;
    - `ncrk_le_14`, from `PaperIV`;
    - `ncrk_le_17`, `ncrk_le_20_of_base5` and `ncrk_le_21_of_base5`, from `PaperVI`, each given `base5`.
  - `special_14`, `special_16`, `special_17` and `special_20` use only these: `master_step`, their induction
    hypothesis, `T2_coarse`, `rmin_of_table`, and `crk ≤ ncrk` (through `realized_le`).
  - `ncrk_le_dbl` uses only `master_step` with `r_min = 0`, plus its own hypothesis.
  - `master_step` (`Step2.lean:166`, unchanged) takes no named hypothesis.
  - The only decision procedure is the kernel `decide`.
- **Theorem 1.2(1):**
  - With comments stripped, `LogBound K` (`Statements.lean:221–223`) and `MmaxLogBound` (`:238`) are identical to
    version 1.
  - `logBound [Infinite K] : LogBound K` and `mmaxLogBound : MmaxLogBound` take no hypothesis.
  - `Ulog` is unchanged for `r ≥ 16`. Below 16 it differs from version 1 only at 10 and 11, and it appears only in
    internal lemmas.
  - The paper's induction (Section 4) begins from `H*_17` for `r ≤ 31`. The README discloses that the formal proof
    starts instead from `T2` and the master step.
- **`Final.lean`:**
  - `quarterBound_final`, `mmaxQuarter_final`, `deltaQuarter_final` and `prQuarter_final` have the conclusions of
    version 1's `quarterBound`, `mmaxQuarter`, `deltaQuarter` and `prQuarter`: `DefectBound K (3/4) (1/4)` with
    `[Infinite K]`, `MmaxDefect (3/4) (1/4)`, `DeltaQuarter`, and `PRQuarter F n a b`. `Base5` and `Base8` are
    discharged by `base5` and `base8`; `IsAlgClosed` gives `Infinite`.
  - `prQuarter_holds` proves the same `PRQuarter F n a b` for `F a b : Type`. The restriction is inherited from the
    bridge: `stmt_encode` and `PaperIII_Thm13_holds` are stated for `F a b : Type`.
  - The restriction is stated in the docstring, the README headline, the coverage table, the change list and the
    "Not formalized" list.
  - Its binders shadow the section variables, which is harmless.
  - `PaperIII_Thm13_holds` is proved from `encode`, `mmax_le`, `MLNC.thm_cr_one` and `MLNC.thm_pr_ub`. All are
    theorems.
- **Premise-free claims:**
  - The README calls these headline theorems premise-free: `polyDefect`, `quarterBound_final`, `fifthBound`,
    `logBound`, `ncrk_le_T2`, `master_schur`, `master_abstract`, `laurent_rank`, `mmaxPolyDefect`,
    `mmaxQuarter_final`, `mmaxFifth`, `deltaQuarter_final`, `mmaxLogBound` and `prQuarter_holds`.
  - None of their types contains `Base5`, `Base8`, `H17Base'`, `PaperIII_Thm13` or any other cited-result premise.
  - Their only other hypotheses are instance arguments and the statement's own conditions: `crk L ≤ 31` for
    `ncrk_le_T2`, and the data of Proposition 2.2 for `master_abstract`.
  - No `PaperVII` theorem uses `H17Base'` any more.
- **Comment-only claim:** with comments and docstrings stripped, `Statements.lean`, `PolyExplicit.lean`,
  `PolyGeneral.lean` and `PRBound.lean` are identical to version 1. That includes the last edit of
  `Statements.lean`.
- **Forbidden constructs:**
  - None of `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `@[extern`,
    `opaque`, `set_option`, macro, elab or syntax commands appears in `PaperVII`, `PaperVIICheck`, `PaperIII`,
    `AxiomsCheck` or `Bridge`.
  - Across the whole tree, the only finds are `set_option linter.unusedSectionVars false` in the vendored
    `MLNC/TightSup.lean`, and an `attribute [instance]` for structure fields in the vendored `PaperIII/Generic.lean`.
    Both are benign.
- **Axiom check file:**
  - `AxPaperVII.lean` prints all 157 distinct `theorem` and `lemma` names of the 23 `PaperVII` modules (set equality
    checked), plus 23 main-result lines: 180 lines.
  - Its import `PaperVII.Final` brings in all 23 modules.
- **Build record of the earlier snapshot:**
  - 153/153 modules with exit code 0. The source hashes equal that snapshot. 150 of them equal the final release
    copy.
  - Every library module's compiler output is empty.
  - Every module started after all of its imports had finished.
  - The options match the README, and the olean directory was reused as the README says.
  - `AxPaperVII` (178 lines), `AxPaperVI` (171) and `PaperIIIAxioms` (161) are all within
    `[propext, Classical.choice, Quot.sound]`.
- **README claims checked against the sources:**
  - the module counts: 23 new `PaperVII` modules and the check module; vendored 16 + 1 + 24 + 10 + 37 + 4 + 38 + 1;
    155 in total;
  - the `H17Base'` contents, and `M(10) ≤ 16` as Paper IV;
  - the vendored-use list, apart from item 14;
  - every coverage row's Lean name, file and field assumption;
  - the "Not formalized" list, including Paper III's Lemma 2.1 without `PR_F` being present but not applied;
  - that the Theorem 1.2(2) `Prop`s are unused.
- **Hygiene:** the new and changed Lean files and the two documentation drafts contain no file-system paths, no
  user or host names, no project-management vocabulary and no model or company names. "Premise-free" is used
  consistently.
