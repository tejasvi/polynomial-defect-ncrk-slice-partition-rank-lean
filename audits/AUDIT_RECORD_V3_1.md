# Audit 1 of version 3: Paper VII Lean record, version-3 additions (Theorem 1.3, Proposition 1.4)

Independent audit with no prior context, written 2026-12-22 at about 20:37Z. Everything was read-only except this
file. I built nothing, ran no Lean or `lake`, and sent nothing to an external
service.

The checking scripts were short Python programs of my own.

**Inputs.**

- **Paper**: the paper's `main.tex`, version 3 (a candidate of the release version). I checked Theorem 1.3 (l.125–131),
  Proposition 1.4 (l.135–138), Lemma 5.1 and its proof (l.467–481), the criterion paragraph (l.483), the `U(t)` list
  (l.485), the proofs of Proposition 1.4 and Theorem 1.3 (l.487–489 and l.526–534), and Tables 2 and 3 (l.491–638).
- **Lean**: the version-3 Lean sources. I read all seven new modules in full:
  `PaperVII/LogPlusDefs.lean`, `Excl.lean`, `LogPlusTable.lean`, `LogPlusOne.lean`, `Statements3.lean`,
  `LogPlusField.lean` and `PaperVIICheck/AxPaperVII3.lean`. I also read the v2 interfaces they use: `Step2.lean`
  (`StepConcl`, `master_step`), `MasterAbs1.lean` (`Realized`), `SmallRanks.lean` (`smallBound`, `realized_le`,
  `ncrk_le_dbl`), `Statements.lean`, `StatementsField.lean`, `EveryField.lean`, and the statements in
  `PaperVI/NoNamedInput.lean`.
- **Build evidence**: the compiler output of a full build of these sources (START 19:49:39Z, ALLDONE 20:28:23Z),
  and its input files.

## Verdict

**SOUND WITH FIXES.** MUST: 0. SHOULD: 2. NOTE: 12.

The statements match Theorem 1.3 and Proposition 1.4, and they are neither stronger nor weaker than the paper.

**Exclusion check.** It enumerates every tuple `StepConcl` allows, and nothing it assumes is unjustified. Excluding
`ncrk ≥ U(t) + 1` in one step is sound. There is no circularity.

**Table.** It agrees with the paper:

- `Ufin` equals the paper's `U(t)`.
- The 95 ranks that need an exclusion are exactly those of Tables 2 and 3.
- I regenerated all 109 printed rows exactly.
- An independent Python version of `certOK` passes at every `t ≤ 255`.

**Trusted computation.** Only `decide +kernel` is used, with no `sorry`, `native_decide`, `axiom` or `extern`.

**Byte identity.** All of it holds, including the hashes in RESULTS.txt.

**Build.** All 167 files have rc=0 and empty compiler output, except the four axiom-check files; there are four,
not two (N10). All 595 printed axiom sets lie within `[propext, Classical.choice, Quot.sound]`.

**The two SHOULDs.** Both are documentation fixes, and no statement or proof needs to change.

## Findings

### MUST

None.

### SHOULD

**S1. The field caveat is missing from the new statement file.** (`PaperVII/Statements3.lean:10–16`, `:24`,
`:43–45`)

The docstrings call `LogPlusOneBound K` "**Theorem 1.3** over `K`" and `SmallDrops K` "**Proposition 1.4** over
`K`". For a finite `K`, the TensorRanksII `crk` is a maximum over `K`-points, not the paper's generic rank, so these
`Prop`s are not Theorems 1.3 and 1.4 over `K`. v2 states this caveat once, in the module docstring of
`PaperVII/Statements.lean` ("Field caveat: …"). Statements3 only points to that file for the definitions, so a reader
who checks the v3 statements alone will not see it.

Nothing false is proved: `logPlusOneBound` and `smallDrops` assume `[Infinite K]`, and the every-field forms use
`crkBar`.

*Fix*: add one sentence to the module docstring and to the two `def` docstrings, for example: "Matches the paper for
infinite `K`. For finite `K` the TensorRanksII `crk` is a maximum over `K`-points; see the field caveat in
`PaperVII.Statements`. The every-field form is `LogPlusOneBoundField` / `SmallDropsField`."

**S2. The ways the Lean criterion departs from the paper's Lemma 5.1 are undocumented.**
(`PaperVII/Excl.lean:8–16`; alternatively `PaperVII/LogPlusDefs.lean:13–17`)

`exclOK` and `excl_sound` implement a version of Lemma 5.1 that differs from the paper's in seven ways. Each
difference is sound (V2), but a reader comparing the Lean with the paper has to rediscover them:

1. **One-step exclusion.** It excludes `ncrk ≥ r + N` in a single step, where the paper excludes `ncrk = r + N` one
   value at a time. At `r = 40`, the one exclusion `ncrk ≥ 74` replaces the paper's two rows for 75 and 74.
2. **No companion inequality.** It does not use the companion inequality `p* + 2q* ≥ 2r_Q − Δ_Q`. Nor does it use
   "`c = 0` forces `j = r_Q`". So it enumerates a superset of the paper's tuples, which turns out to be equal at the
   ranks used (V3).
3. **Pair test.** The test is `U(c₁₂') + U(·) ≤ q* − j`, while the paper's table criterion is `< q* − j`. The strict
   inequality comes from Proposition 2.2(2): `q₀ < k + p_c + …`, conjunct `g15` of `StepConcl`.
4. **Second member of the pair.** This is `cB = crk B̂' ≤ arg`, not `arg` itself. It is v2's sharper form of
   Proposition 2.2(2): `k + p_c + ncrk B̂'` with `crk B̂' ≤ arg`.
5. **Admissibility of `r_{Q_Q}`.** It adds `1 ≤ r_{Q_Q} ≤ q* − j` and `r_{Q_Q} < j` to the paper's two conditions.
   All three are derived facts.
6. **Monotone `U`.** `U` is assumed monotone below `r`, to pass from `crk R_Q ≤ j − r_{Q_Q}` to
   `a + b ≤ U(j − r_{Q_Q})`. The paper uses the monotonicity of `M` instead. For `Ufin`, monotonicity is proved
   (`Ufin_mono`).
7. **Upper bound on `U`.** `U t ≤ 2t` (with `U 0 = 0`) replaces the paper's `U t ≤ 2t − 1`.

*Fix*: add a short paragraph "Differences from the paper's Lemma 5.1" listing items 1–7 to the docstring of
`Excl.lean`.

### NOTE

**N1. Lemma 5.1 states a weaker inequality than its proof gives** (paper, `main.tex:472` against `:480`; no Lean
change). The statement reads "`U(c₁₂') + U(arg) ≥ q* − j`", but the proof shows `q* < j + U(c₁₂') + U(arg)`, that is
`> q* − j`. The table criterion on l.483 is consistent with the weaker form, and the Lean uses the strict form (S2
item 3). *Fix (paper)*: state `> q* − j`, or remark that the proof gives `>`.

**N2. Lemma 5.1 has a redundant hypothesis, and the exclusion at `r = 40` a redundant step** (paper, `main.tex:468`,
`:483`, `:488`, Table 2 l.517–521).

- The hypothesis "`r − p* > q*`" is automatic: Proposition 2.2's first claim gives `r₀ > q₀` from uniqueness and
  `k ≥ 1`. The Lean never checks it.
- Lemma 5.1's proof uses `ncrk(L) = r + N` only through lower bounds: `ncrk Q ≥ N`, the definition of `m₀`, and
  `Δ_Q` in (3.1). So it holds verbatim for `ncrk(L) ≥ r + N`, and then the single row set for 74 suffices at
  `r = 40`.

*Fix (paper, optional)*: drop the hypothesis, or say that it is automatic.

**N3. The `chain` docstring calls a variable `arg` that is really `cB`** (`PaperVII/Excl.lean:54–56`). It says
"`n_B ≤ U(arg)`" and "`c₁₂', arg ≤ k`", but the variable is `cB = crk B̂'`, which is only `≤ arg` (hypothesis
`g14`). It also says "lines 1–3", while the module docstring (`:14–15`) says "line 3". *Fix*: write
`cB = crk B̂' ≤ arg`, and use one wording in both places, for example "lines 1–3 of the chain, in the form of line 3".

**N4. "Admissible" is used but not defined** (`PaperVII/LogPlusDefs.lean:75–77`, `innerOK`). *Fix*: list the five
conditions tested on line 79: `1 ≤ rQQ`, `rQQ ≤ qs − k`, `qs − k ≤ U rQQ`, `rQQ < k`, `qs − k < U(k − rQQ)`.

**N5. One summary of `certOK` omits the Paper VI inputs** (`PaperVII/LogPlusDefs.lean:16`). It says
"`inh t` (from the version-2 results and doubling)", but `inh` also uses `M(10) ≤ 16` and `M(11) ≤ 17` from the
Paper VI record. `LogPlusTable.lean:15–17` already says this correctly. *Fix*: add "and the Paper VI record".

**N6. The `U28` docstring reads as an exactness claim** (`PaperVII/LogPlusDefs.lean:53`). "(`M(t)` for `t ≤ 13`)"
describes the paper's values, but this record proves only `M(t) ≤ U28[t]`. *Fix*: "(the exact values of `M(t)` for
`t ≤ 13` known from Paper VI; only the upper bounds are used and proved here)".

**N7. Jargon differs from v2** (`PaperVII/LogPlusField.lean:12, 28, 32, 43, 55, 70, 85`). These lines say
"with no named input". v2's README and PaperVII modules write "no named hypothesis" (23 times) or "no named
premise(s)" (19 times), and "no named input" only once. *Fix*: harmonize with v2.

**N8. Some names differ from the paper and from v2.** `T3` and `Ufin` are the paper's `T` and `U`, and `T3` can read
as "`T(3)`". The exponent is called `j` in v3 (`2^j − 1`), `e` in v2 (`Pow2Bound`), and `m` in the paper.
*Fix (optional)*: state the correspondence in the docstrings, as `LogPlusDefs.lean:50` already does for `T3`.

**N9. `Ufin` is coarser than doubling at eight ranks between 128 and 255.** (`PaperVII/LogPlusDefs.lean:63–66`)

`Ufin t = T(t)` for `128 ≤ t ≤ 255`, although doubling gives `T(t) − 1` at `t = 143, 159, 163, 191, 207, 215, 223,
255`. This is harmless and consistent with the paper:

- The paper needs only `U ≤ T` there.
- The certificates for `t ≤ 255` read `Ufin` only at arguments `≤ 127`, apart from their own target.
- The even case for `r ≥ 256` relies on the equality `Ufin k = T3 k` for `k ≥ 128` (`LogPlusOne.lean:158`, which pins
  `q = T(k)`), and that equality holds by definition.

No change is needed. If the table is ever sharpened there, that step must switch to `≤`.

**N10. Not two but four files print axiom lists.** I had expected two non-empty outputs. The v2 files
`AxiomsCheck/PaperIIIAxioms.lean` and `PaperVICheck/AxPaperVI.lean` also print axioms, so four outputs are non-empty.
I checked all four (V6).

**N11. `LogPlusField` understates its universe** (`PaperVII/LogPlusField.lean:13`). The docstring says "over every
infinite field `K : Type`", but `logPlusOneBound` and `smallDrops` hold for `K : Type*`. This is a harmless
understatement. The every-field forms quantify over `F : Type`, as in v2.

**N12. The v3 release files were not audited.** `README.md`, `VERIFICATION.md`, `BUILD_ORDER.txt` and `SHA256SUMS`
for v3 were not part of this audit. They will need the 8 new files (167 in total) and the AxPaperVII3 output.

## What I verified, and how

### V1. Statement fidelity (`Statements3.lean` against main.tex l.125–138 and v2's `StatementsField.lean`)

**Theorem 1.3** (`LogPlusOneBound K`, `MmaxLogPlusOneBound`, `LogPlusOneBoundField`).

- The hypotheses are `14 ≤ r`, `r ≠ 16`, `r ≠ 20` and `r ≠ 28`, the same set as Theorem 1.3.
- The conclusion is `x + Nat.log 2 r + 1 ≤ 2r`, which is `x ≤ 2r − ⌊log₂ r⌋ − 1` with no truncation.
- The every-field form uses `crkBar L = crk(L_{F̄})` with `ncrk L` over `F`. The slice-rank form uses `rankBar T` and
  `PaperIII.sliceRank T`. Both have exactly the shape of v2's `LogBoundField`, plus `+ 1` and the new exceptions.
- "Δ(r) ≥ ⌊log₂ r⌋ + 1 for r ≥ 29" is the same inequality.
- The only conventions are those inherited from v2: `F : Type`, and `[Infinite K]` for the `K`-forms (S1).

**Proposition 1.4** (`SmallDrops K`, `MmaxSmallDrops`, `SmallDropsField`).

- The nine bounds 25→44, 31→56, 33→60, 34→62, 35→63, 36→66, 38→70, 39→71, 40→73.
- The consequences 50→94, 51→95, 62→118.
- `ncrk + j + 3 ≤ 2^{j+1}` for `crk = 2^j − 1` with `j ≥ 5`, which is the paper's `M(2^m − 1) ≤ 2^{m+1} − m − 3` for
  `m ≥ 5`.

All match l.136. Proposition 1.4 makes no slice-rank claim, and none is stated.

**Proofs** (`LogPlusField.lean`). They follow v2's `EveryField.lean` pattern exactly: `ncrk_eq_bc` plus
`logPlusOne_ncrk` over `AlgebraicClosure F`, then `sliceRank_le_and_rankBar`. The `Mmax` forms use `csSup_le'`
over Paper III's algebraically closed `K : Type`. `logPlusOne_ncrk` covers `14 ≤ r ≤ 28` with a `decide` over
`range' 14 15` minus {16, 20, 28}, and `r ≥ 29` with `Ufin_le_T3`.

### V2. Soundness of the exclusion check

**Correspondence of `exclOK` with `StepConcl`.** Every enumerated range and filter is a `StepConcl` conjunct or an
`hU` fact:

| Range or filter in `exclOK` | Source |
|---|---|
| `rQ ∈ [m₀, r/2]` | `s1`, `s2`, and `hmin` with `s3` |
| `rR ∈ [rQ, r − rQ]` | `s1`, `s2` |
| `nQ ∈ [N, U rQ]` | `s5`; `hU` on `s3` |
| `c12 ≤ rQ`, `k ≤ rQ − c12` | `s8` |
| `p ∈ [c12, U c12]` | `realized_le` and `hU` on `s9` |
| `p ≤ nQ` | `s7` |
| `m₀ + 2c12 + rR ≤ r + p` | `s11`, the paper's `p* ≥ 2c − Δ_Q` |
| `k ≤ q* ≤ U k` | `s10` |

The required `1 ≤ k < q*` is exactly the premise of the inner block `s12`. Inside it, `innerOK` runs over
`rQQ ≤ k`:

- Admissibility comes from `g1`, `g2`, `g4` and `g5`, with `cR ≥ 1` from `g3`, `g5` and `U 0 = 0`.
- `a + b ≤ U(k − rQQ)` comes from `g3`, `g4` and monotonicity.
- The pair `(c₁₂', cB)` lies in `[0, k]²` by `g6`, `g11` and `g14`.

**`chain`.** I re-derived it by hand, independently of `omega`:

1. From `g16`: `2σ − b ≤ Δ' + (a + b) − k`.
2. From `g15`, which applies because `b ≤ a + b ≤ U(k − rQQ) < k`: `q* − k < U(c₁₂') + U(cB)`.
3. From `g14`, `g10` and `g7`: `2cB + 2rQQ ≤ 2(k − b) + 2σ + 2c₂₁'` and `c₁₂' + c₂₁' ≤ σ`.

Together these give `g(c₁₂') + g(cB) + (k + 2rQQ + q*) ≤ 2Δ' + 2(a + b) + 2k − 1 < 2U(k − rQQ) + 2k + 2Δ'`, that
is, `g(c₁₂') + g(cB) < S` with `S` exactly as on l.470 ("line 3" of the chain on l.357). Here
`Δ' = r + p − (r_R + m₀ + 2c₁₂) = Δ_Q − (2c − p*)` is the paper's `Δ'`. `innerOK`, `innerOK_spec` and `chain` all
use the same subtraction-free `Sp`/`Sn` encoding.

**Deviations from the paper.** These are listed in S2. All are in the safe direction or are derived facts. The
companion inequality is never needed, because at the Lean's `N` the Lean tuple set equals the paper's (V3).

**One-step exclusion is sound.** `master_step` takes `crk L + N ≤ ncrk L`. `N` enters it only in ways that are
monotone in the right direction:

- the compression family `hNfam`;
- `N ≤ ncrk Q`;
- `hmin`: a smaller `N` gives a smaller `m₀` and a larger `Δ_Q`, which weakens (3.1).

`exclOK` enumerates `q` over all of `[N, U(r_Q)]`. Hence `exclOK Ufin t (Ufin t + 1 − t)` excludes every
`ncrk ≥ Ufin t + 1` at once (`ncrk_le_Ufin_of_cert`), and `le_Ufin` makes the truncated subtraction exact. If no
`m < r` has `U m ≥ N`, then `firstGe` returns `r` and the check is vacuous. That is sound, because `r_Q < r`.

**No circularity.**

- `excl_sound` uses `hU` only at ranks `< r`: `crk M < m₀ ≤ r`; `rQ ≤ r/2`; and `c12`, `k`, `cR`, `rQQ`, `c₁₂'`, `cB`,
  each `≤ k ≤ rQ`. `hmono` and `h2` are stated below `r`.
- `ncrk_le_inh` uses `hIH` only for `2c ≤ t` with `t ≥ 1`. For `t = 0` it uses `base32`.
- The step for `r ≥ 256` uses `ih` only at `crk M < k` and at `c < r`.
- The imported inputs live in v2 files or files of the PaperVI record version 2, none of which imports a new module: `logBound`, `smallBounds`,
  `pow2Bound`, `ncrk_le_smallBound`, `ncrk_le_dbl`, `master_step`, `NoNamedInput`.

**The induction for `r ≥ 256`** (`LogPlusOne.lean:99–221` against l.529–533).

- **Pinning the tuple.** `hmin` with `r_min = k` forces `r_Q = r_R = k`. It then forces `c12 = p = 0`,
  `q* = T(k)` (using `Ufin k = T3 k`) and `j = k`.
- **Lower bounds on `g`.** `even_arith` gives `r_{Q_Q}, k − r_{Q_Q} ≥ 2^{m−2} ≥ 32`, so `g ≥ m − 1` for both. One of
  them is `≥ 2^{m−1}`, with `g ≥ m`.
- **`b < k`.** `even_ukr` gives `U(k − r_{Q_Q}) ≤ k − m + 2 < k`.
- **Contradiction.** `even_final` turns `chain` with `Δ' = 0` into `3L₁ + 2L₂ ≤ 4m − 2`. Against
  `3L₁ + 2L₂ ≥ 5m − 8`, this is impossible for `m ≥ 7`; it is the paper's `7 − m ≤ 0`.
- **Odd case.** This is doubling: `2k + 1 + T(k) = T(2k + 1)`.
- **`Ufin = T` for `t ≥ 128`.** This is exactly what the induction needs (N9).

### V3. The table (independent Python re-implementation)

The script re-implements `lg2`, `T3`, `U28`, `excMask`, `Ufin`, `base32`, `inh`, `firstGe`, `innerOK`, `exclOK` and
`certOK`, with ℕ-truncated subtraction. It also regenerates the paper-style rows from the statement of Lemma 5.1,
with the companion inequality and "`c = 0` forces `j = r_Q`". It parses Tables 2 and 3 out of `main.tex`.

**`Ufin` against the paper's `U(t)`.**

- For `14 ≤ t ≤ 28`, `Ufin` equals the list on l.485.
- For `29 ≤ t ≤ 127`, it equals `T(t)`, minus 1 exactly at the 17 listed ranks.
- For `128 ≤ t ≤ 300`, it equals `T3`.
- The 17 exceptions are exactly the closure under `t ↦ 2t + 1` of the drops at 23, 25, 26, 27, 31, 35, 39 and 40.
- `Ufin` is monotone, `t ≤ Ufin t`, and `Ufin t + 1 ≤ 2t` for `t ≥ 1`.
- On `14 ≤ t ≤ 255`, `Ufin > T` holds only at 16, 20 and 28, each with value `T + 1`. This is l.527, and it is the
  exception set of Theorem 1.3.

**`base32`** (`ncrk_le_base32`). It equals v2's `smallBound` except at six ranks:

| Rank | Value | Source |
|---|---|---|
| 10 | 16 | `ncrk_le_16_final` |
| 11 | 17 | `ncrk_le_17_final` |
| 18 | 31 | `smallBounds` |
| 24 | 43 | `smallBounds` |
| 26 | 46 | `smallBounds` |
| 30 | 55 | `smallBounds` |

`base32[32] = 58` comes from `smallBounds` too.

**`inh`.** It uses only theorems with no named input:

- `ncrk_le_base32`;
- `logBound`;
- `ncrk_le_dbl` with the induction hypothesis;
- `pow2Bound` at `e = 6, 7`;
- NoNamedInput's two theorems, whose statements I read.

**Exclusion ranks.** The ranks `t ≤ 255` with `inh t > Ufin t` number 95. They are exactly the 95 ranks of Tables 2
and 3, with none extra and none missing. `inh − Ufin = 1` at each of them except `r = 40`, where it is 75 against 73.

At every rank, the paper's largest excluded value equals `inh(r)` (its "starting bound"), and its smallest equals
`Ufin + 1`. Table 3 has exactly one excluded value per rank.

**`certOK`.** It holds for every `t ≤ 255` in Python, which confirms the kernel result independently.

**All 109 printed rows (20 in Table 2, 89 in Table 3) were regenerated exactly.** That covers:

- the same set of rows `(r_Q, r_R, Δ_Q)` / `(c, p*, j, q*, Δ')` per excluded value;
- the same admissible `r_{Q_Q}`, with the same `S` and `w`;
- `q* > j` and `r − p* > q*` in every row;
- `U(j − r_{Q_Q}) < j` at every admissible `r_{Q_Q}`;
- `w < q* − j` whenever `S > 0`.

No paper-admissible `r_{Q_Q}` violates the Lean's extra condition `r_{Q_Q} ≤ q* − j`. The claims on l.483 also
hold: `Δ_Q ≤ 1`; `c ≥ 1` occurs only at `r = 35`, with `(1, 1)` and `(2, 3)`; and `q ≠ N` occurs only in the three
rows at 40 and the one at 56.

**Lean against paper tuples.** At the Lean's `N = Ufin t + 1 − t`, the Lean enumeration yields 107 tuples at the 95
ranks, the same set as the paper's rows for those `N`. That is the 109 printed rows minus the two `r = 40` rows for
value 75, which are subsumed. None are extra.

### V4. Trusted computation

The seven new files contain none of `sorry`, `admit`, an `axiom` declaration, `native_decide`, `implemented_by`,
`extern`, `unsafe`, `partial`, `opaque`, `@[csimp]`, `instance` or `attribute`. The only hits for `axiom` are the
`#print axioms` lines.

**Heavy computation.** This is `decide +kernel`, in three places:

- `Ufin_table` (`LogPlusTable.lean:45–46`);
- the four `certOK_*` chunks (`:187–197`);
- `Ufin_le_T3` (`LogPlusOne.lean:50`).

The other `decide`s are small literal facts.

**`set_option maxHeartbeats`.** It appears only scoped with `… in`: 4000000 on the four `certOK_*` theorems, and
1000000 on `ncrk_le_Ufin_aux`. It changes resource limits only, never what the kernel accepts.

The axiom lists in V6 confirm the absence of `sorryAx` and `Lean.ofReduceBool`.

### V5. Byte identity (Python `hashlib`)

- **Against the v2 release.** The version-3 sources have 167 `.lean` files and the `lean/` folder of the version-2 release has 159.
  All 159 shared files are byte-identical. The 8 work-only files are exactly `PaperVI/NoNamedInput.lean` and the 7
  new modules.
- **Release manifest.** `SHA256SUMS` has 337 entries, including the 159 `.lean` files, and all match.
- **`NoNamedInput`.** `PaperVI/NoNamedInput.lean` has sha256
  `f15086f8150d73a1937dc44e1530d45cf6888c788be7b9bfd5764412152f766d`. This equals the Paper VI v2 copy, the given
  hash, and the entry in the `SHA256SUMS` of the PaperVI record version 2.
- **Shared files with Paper VI v2.** All 137 files that the tree shares with the `lean/` folder of that record are identical. This
  includes NoNamedInput's imports `PaperVI/Exact1213`, `PaperVII/PaperIIIBase` and `PaperVII/SmallRanks`, so the
  copied file compiles against the same inputs here as in its own record.
- **Build inputs.**
  - The build input has 167 `.lean` files, equal to the sources, and no other files.
  - Its checksum list has 167 entries, equal to the sources.
  - RESULTS.txt has 167 hash lines, equal to the sources.

### V6. Build and axioms

**Exit codes.** RESULTS.txt has START 19:49:39Z and ALLDONE 20:28:23Z. Every one
of the 167 files has `rc=0`, and every one of the 167 `.time` files says "Exit status: 0".

**Compiler output.** 163 `.out` files are empty. The four non-empty ones are the axiom-check files:

| Output | Size (bytes) |
|---|---|
| `AxiomsCheck_PaperIIIAxioms.out` | 14005 |
| `PaperVICheck_AxPaperVI.out` | 13483 |
| `PaperVIICheck_AxPaperVII.out` | 19876 |
| `PaperVIICheck_AxPaperVII3.out` | 1749 |

**Axiom lists.** Each output has one result per `#print axioms` line of its source, in order: 161, 171, 242 and 21
results, 595 in all. There are no other lines and no warnings. Every axiom set is a subset of
`[propext, Classical.choice, Quot.sound]`. All 21 lines of `AxPaperVII3.out` are the full triple, except
`innerOK_spec`, which is `[propext, Quot.sound]`.

**Build order.** All 198 project import edges were respected: each import finished before its importer started. So
no file can have compiled against a stale olean in the reused olean folder. The only external import root is
Mathlib.

**Toolchain.** Lean v4.35.0 and Mathlib `56a00585`, the same as the release's `lean-toolchain` and `lakefile.toml`.
`LogPlusTable` took 35 s at 5.1 GB maximum RSS.

### V7. Documentation

I read every docstring in the new modules; the findings are S1, S2, N3–N8 and N11.

- The claim at `LogPlusTable.lean:14–15` that "the ranks where an exclusion is needed are exactly those of Tables 2
  and 3" is true (V3).
- All references to the paper's numbering match the paper's main.tex (version 3): Theorem 1.1, Theorem 1.3, Proposition 1.4,
  Proposition 2.2, Lemma 5.1, "Steps 1–3", "Step 3 of Section 3", and Tables 2 and 3.
