# Delta check of the PaperVII Lean 4 companion record after the fixes of the first final audit

## Scope

- Everything that changed since `audits/AUDIT_P7V1_FINAL_1.md`:
  - `lean/PaperVII/Statements.lean`, `lean/PaperVII/PolyGeneral.lean`, `lean/PaperVIICheck/AxPaperVII.lean`;
  - the new module `lean/PaperVII/PRBound.lean`;
  - the `README.md` text and its coverage table.
- I checked the 13 findings of the first audit against the current files, not against the response
  (`audits/AUDIT_P7V1_FINAL_1_RESPONSE.md`).
- I checked Theorem 1.1(3) of the paper and its proof, and Theorem 1.3 of Paper III, for the partition-rank part.
- Vendored modules were read only for definitions: `PaperIV/Thm13PR.lean` (`PaperIII_Thm13`, `Mmax`, `deltaM`) and
  `PaperIV/MultilinDefs.lean` (`Var`, `IsMdMatrix`, `CR`, `MRk`, `PR`).
- The build record was checked: `build_final/`, with `RESULTS.txt`, one `.out` per module, and the
  `#print axioms` output of `AxPaperVII`.
- Method: reading only. Nothing was compiled.

## Verdict

**PASS-with-fixes.** There are no MUST items.
- All three MUST items of the first audit are resolved.
- `prQuarter` faithfully formalizes the finite-field partition-rank bounds of Theorem 1.1(3). Its derivation is the
  paper's: Paper III's Theorem 1.3(2) plus `δ_M(r) ≥ (3/4) r^{1/4}`.
- The edits to the pre-existing Lean files touch only comments and docstrings.
- The build record is clean.

Two documentation items remain:
- The rewritten vendored-use list introduces two new attribution errors.
- The description of the named hypothesis `PaperIII_Thm13` leaves out one of its clauses.

## The 13 earlier findings

| # | Earlier finding | Status | Evidence in the current files |
|---|---|---|---|
| 1 | MUST: axiom check misses `subLin_apply` | resolved | 124 distinct `theorem`/`lemma` names in the 20 modules, and the same 124 printed (set equality checked), plus 15 main results, for 139 lines. |
| 2 | MUST: sources of the named hypotheses | resolved | "Papers III, IV and VI"; `[Tom26d]` with DOI `10.5281/zenodo.25468760`, matching the paper's bibliography; footnote gives `M(10) ≤ 16` as Paper IV, Theorem 1.2(2), matching the `H17Base'` definition. |
| 3 | MUST: `Statements` implies the finite-field PR bound is derived | resolved | It is now derived: `prQuarter` (`lean/PaperVII/PRBound.lean:32`). The docstring (`Statements.lean:44–47`, `52–54`) names it and its hypotheses. |
| 4 | SHOULD: scope of `MmaxDefect`/`MmaxPolyDefect` | resolved | `Statements.lean:38–40` |
| 5 | SHOULD: unproved `Prop`s not marked | resolved | "(stated, not proved)" at `Statements.lean:37`, `42–43`, `218`, `224–225`, `233`, `237`. The `PRQuarter` docstring (`:244`) now says it is proved. |
| 6 | SHOULD: vendored-use list | partly | `ncrk_le_two_mul_sub_popcount` is now attributed correctly, and `ncrk_le_of_rec` is added. The restructured list misattributes two other items (new item S1). |
| 7 | SHOULD: "Premises" column | resolved | `quot_block` "every field", `poly_contra` "real and natural-number arithmetic only", and field conditions on every row with named hypotheses. One combined row is still imprecise (N3). |
| 8 | NOTE: field caveat | resolved | `Statements.lean:56–59` |
| 9 | NOTE: `M(12)` base case | resolved | README "`M(12) ≤ 21` (from `M(12) ≤ 20`, `ncrk_le_20_of_base5`)" matches `PolyExplicit.lean:15`, `:170`. |
| 10 | NOTE: explicit `c(α)` | resolved | Added to the README's "Not formalized" list. |
| 11 | NOTE: Proposition 2.2 deviations | resolved (no change needed) | Already disclosed in the README conventions. |
| 12 | NOTE: `pencil_rank` assumes `[Infinite K]` | resolved (no change needed) | The coverage table reports the hypothesis as stated. |
| 13 | NOTE: hygiene and audit file names | resolved (no change needed) | Hygiene is still clean (see Confirmed). |

## New findings

**S1. SHOULD: two vendored items are attributed to `PaperIV` but live in `TensorRanksII`.**
- Where: `README.md`, § "Contents and provenance", bullet "What the new modules use from the vendored code", sub-item
  "from `PaperIV`".
- Problem: the sub-item lists two things that are not in `PaperIV`.
  - "the rank normal form and transport lemmas (for example `exists_normal_form`)": `exists_normal_form` is declared
    in `lean/TensorRanksII/NcrkTransport.lean:132`. So are the transport lemmas the new modules use (`transport`,
    `crk_transport`, `ncrk_transport`).
  - "`M(4) ≤ 6` (`ncrk_le_six_of_crk_eq_four`)": this lemma is declared in `lean/TensorRanksII/NcrkGBound.lean:169`.
  - `lean/PaperIV/` declares neither of them.
- Fix: move both items to the "from `TensorRanksII`" sub-item, with module names
  (`TensorRanksII.NcrkTransport`, `TensorRanksII.NcrkGBound`). Keep `trSp`, `rank_le_of_generic`, `ncrk_le_of_rec`
  and the `Thm13PR`/`MultilinDefs` items under `PaperIV`.

**S2. SHOULD: the named hypothesis `PaperIII_Thm13` is described as narrower than it is, and the paper uses only part of it.**
- Where:
  - the list of named hypotheses under the coverage table (entry `PaperIII_Thm13 F n a b`);
  - `README.md`, § "Headline results", `prQuarter` bullet ("It also assumes Paper III's Theorem 1.3(1)–(2) … as
    the paper does");
  - `lean/PaperVII/PRBound.lean:12` ("As in the paper, it combines [Tom26c, Theorem 1.3(1)–(2)]").
- Problem:
  - `PaperIII_Thm13` (`lean/PaperIV/Thm13PR.lean:99–105`) is a conjunction. It contains the clause
    `CR M = 1 → PR M = 1` (Paper III, Theorem 1.3(1)) as well as the `r ≥ 2` bounds (Theorem 1.3(2)).
  - The footnote's content description gives only the `r ≥ 2` bounds.
  - The paper cites only Theorem 1.3(2) for these bounds (proof of Theorem 1.1(3): "Substituting … into
    [Tom26c, Theorem 1.3(2)]"). So "as the paper does" over-states the match.
  - `prQuarter` discards the extra clause (`obtain ⟨-, h2⟩`). The premise is therefore strictly stronger than what
    the paper uses. It is still a cited and true result, so nothing becomes vacuous.
- Fix:
  - In the footnote, add "and `PR_F(M) = 1` when `CR(M) = 1` (Theorem 1.3(1))".
  - In the README bullet and at `PRBound.lean:12`, write "the vendored named hypothesis `PaperIII_Thm13` (Paper III,
    Theorem 1.3(1)–(2)); only its `r ≥ 2` part, Theorem 1.3(2), is used, as in the paper".

**N1. NOTE: the opening sentence's scope qualifier no longer covers everything it lists.**
- Where: `README.md`, first paragraph: "… Theorem 1.1(3) (… the partition-rank bounds over finite fields) … for
  linear matrix spaces over infinite fields and for Paper III's `M(r)`."
- Problem: the partition-rank bounds concern `𝓜_d`-matrices over finite fields, which fit neither qualifier.
- Suggested: "…, for linear matrix spaces over infinite fields, for Paper III's `M(r)`, and, for partition rank, for
  `𝓜_d`-matrices over finite fields with `MRk_F(M) = CR(M)`".

**N2. NOTE: the headline bullets omit the "every algebraically closed `K : Type`" quantifier.**
- Where: `README.md`, § "Headline results", the `deltaQuarter` and `prQuarter` bullets; also `Statements.lean:47`.
- Problem: `deltaQuarter` and `prQuarter` assume `Base5` and `Base8` for every algebraically closed `K : Type`, not
  for one field. The coverage table says so, and the `mmaxQuarter` bullet says so, but these bullets do not.
- Suggested: add "(both hypotheses for every algebraically closed `K : Type`)" to these two bullets.

**N3. NOTE: one coverage row still mixes field conditions.**
- Where: the row "Theorem 1.1(2), `2r − (4/5) r^{1/5}` | `fifthBound` …; `mmaxFifth` for `M(r)` | none (infinite `K`)".
- Problem: "infinite `K`" applies only to `fifthBound`. The quarter and log rows were split; this one was not.
- Suggested: split it like the quarter row, with "none" for `mmaxFifth`.

## Confirmed

- **The diff is complete.** The supplied diff of the changed files matches a fresh diff against the pre-fix copies.
  No other `PaperVII` module changed after the first audit.
- **Comment-only edits.** With comments and docstrings stripped, `Statements.lean` and `PolyGeneral.lean` are
  identical to their pre-fix versions. `AxPaperVII.lean` changed only its import (`PaperVII.PRBound`) and added
  print lines.
- **`prQuarter` faithfulness:**
  - `PRQuarter F n a b` (`Statements.lean:245–249`) states, for every `M` with `IsMdMatrix M`, `2 ≤ CR M` and
    `MRk M = CR M`:
    - `d = 2 → PR ≤ 4r − (3/4) r^{1/4}`;
    - `3 ≤ d → PR ≤ 2^d r − (3/4) d r^{1/4}`.
  - The bounds are in `ℝ`, with `(1/4 : ℝ)` a real exponent and no natural-number subtraction. They cover every
    `d ≥ 2`. This matches Theorem 1.1(3), finite-field case, which assumes `MRk_F(M) = r`.
- **The proof follows the paper.**
  - It takes `deltaQuarter (CR M)`.
  - It casts the two natural-number bounds of `PaperIII_Thm13` to `ℝ`, after `Nat.cast_sub`.
  - The side conditions `δ_M(r) ≤ 4r` and `d·δ_M(r) ≤ 2^d r` (from `δ_M ≤ 2r` and `2d ≤ 2^d` for `d ≥ 3`) are
    exactly what make the hypothesis's truncated subtractions agree with the paper's integer statement.
  - `deltaM` itself never truncates, since each `min(r, ·) ≤ r`.
- **No vacuity found.**
  - `PaperIII_Thm13` is a per-instance transcription of Paper III, Theorem 1.3(1)–(2). Its `r = 1` clause and its
    `r ≥ 2` clauses hold under the vendored definitions whenever Paper III's do: PR allows every `S ⊆ [d]`, and
    `PR ≥ 1` for `M ≠ 0`.
  - Instances with no admissible `M` make both the hypothesis and the conclusion vacuous. That is inherent in the
    paper's statement, not an artifact of the encoding.
- **Build:**
  - 111 modules, every `rc=0`.
  - All 111 source hashes in `RESULTS.txt` equal the release sources.
  - Every library `.out` is empty: no errors or warnings.
  - `AxPaperVII` prints 139 lines, all within `[propext, Classical.choice, Quot.sound]` (`subLin_apply` uses a
    subset).
  - The vendored `AxPaperVI` check (171 lines) is also within that set.
- **README and coverage claims checked:**
  - module counts (20 new; 16 + 1 + 24 + 10 + 37 + 2 vendored, 111 in total);
  - the DOIs of Papers III, IV and VI;
  - the `H17Base'` contents and sources;
  - every coverage row's Lean name, file and hypotheses against the signatures;
  - the "Not formalized" list (including infinite-field PR bounds and the explicitness of `c(α)`);
  - the proof-route sentence for the PR bounds;
  - the olean-reuse remark, which is consistent with the build record.
- **Hygiene of the changed files:**
  - no file-system paths, user or host names, project-management vocabulary, or model or company names;
  - "premise-free" is used consistently;
  - no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque` anywhere in the
    20 modules or the check file. The only `decide` calls are the kernel `decide` calls already in
    `PolyExplicit.lean`.
