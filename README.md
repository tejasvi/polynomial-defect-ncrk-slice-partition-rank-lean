# PaperVII — Lean 4 companion record (version 1)

A Lean 4 / Mathlib formalization of Lemma 2.1, Proposition 2.2, Theorem 1.1(1), the two explicit bounds of
Theorem 1.1(2), Theorem 1.1(3) (the `δ_M` bounds, and the partition-rank bounds over finite fields) and
Theorem 1.2(1) of the paper below. It covers linear matrix spaces over infinite fields, Paper III's `M(r)`, and,
for the partition-rank bounds, `𝓜_d`-matrices over finite fields. All of these results are premise-free (the
partition-rank bounds for `F, a, b : Type`).

> Tejasvi Singh Tomar, *A Polynomial Defect Below 2r for Non-Commutative Rank, Order-3 Tensor Slice Rank, and
> Multilinear Partition Rank* (2026). Zenodo concept `10.5281/zenodo.25496966` (version 2:
> `10.5281/zenodo.25506331`); aiXiv `2612.08221v2`.

Theorem, proposition and lemma numbers refer to that paper. The audits compared the Lean statements with version 1 of
the paper (aiXiv `2612.08221v1`); version 2 corrects two points of proof and rewords two statements (Proposition 2.2
and the "moreover" clause of Theorem 1.1(2)) without changing their content or their numbering.

"[Tom26c]" is Paper III (Zenodo `10.5281/zenodo.25458155`), "[Tom26d]" is Paper IV (`10.5281/zenodo.25468760`) and
"[Tom26f]" is Paper VI (`10.5281/zenodo.25489400`).

License: Apache-2.0 (see `LICENSE`).

## Main points

- **The cited base cases `M(5) ≤ 7` and `M(8) ≤ 13` are proved**, through the vendored Paper III Sections 3–4 Lean
  record, which proves them over every infinite field; its definitions of `crk` and `ncrk` agree with ours by `rfl`
  (`PaperIIIBase.lean`). So the bound `2r − (3/4) r^{1/4}`, its `M(r)` form and `δ_M(r) ≥ (3/4) r^{1/4}` have no named
  premise (`Final.lean`).
- **Theorem 1.2(1) has no named premise.** Its base range `crk ≤ 31` is proved here (`SmallRanks.lean`): the master
  step of this paper (Proposition 2.2) gives `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` and `M(20) ≤ 36` from smaller
  values, and the bound `M(10) ≤ 16` is not used. The paper starts the induction from Paper VI's `H*_17`; the bound
  function below rank `16` differs from the paper's accordingly (`LogArith.lean`).
- **The partition-rank bounds have no named premise** for `F, a, b : Type` (`prQuarter_holds`): two bridge modules of
  the PaperIV Lean record prove Paper III's Theorem 1.3 there (`MLNCBridge.PaperIII_Thm13_holds`). For arbitrary
  universes, `prQuarter_final` takes it as its only named premise, `PaperIII_Thm13`.

## Headline results

**Over every infinite field `K : Type`, with no named premises:**
- **Theorem 1.1(1)**: `polyDefect : PolyDefect`. For every `0 < α < log₂(6/5)` there is `c > 0`, the same for every
  infinite field, with `ncrk L ≤ 2 crk L − c · crk(L)^α` for every space `L` with `crk L ≥ 1`.
- **Theorem 1.1(2)**: `quarterBound_final : DefectBound K (3/4) (1/4)` and `fifthBound : DefectBound K (4/5) (1/5)`,
  that is `ncrk L ≤ 2r − (3/4) r^{1/4}` and `ncrk L ≤ 2r − (4/5) r^{1/5}` for `r = crk L ≥ 1`.
- **Theorem 1.2(1)**: `logBound : LogBound K`, that is `ncrk L ≤ 2r − ⌊log₂ r⌋` for `r = crk L ≥ 16`.
- **Small ranks** (auxiliary to Theorem 1.2(1)): `ncrk_le_smallBound`, that is `ncrk L ≤ smallBound (crk L)` for
  `crk L ≤ 31`, with `smallBound` the table of `SmallRanks.lean`; in particular `M(14) ≤ 24`, `M(16) ≤ 28`,
  `M(17) ≤ 29` and `M(20) ≤ 36`. These values are Paper VI's (Theorem 1.2(2), and `H*_17(20)`), proved here by a
  different route: the induction steps `special_14`, `special_16`, `special_17` and `special_20` derive them from the
  smaller values by the master step.
- **Proposition 2.2**: `master_schur : MasterSchur K`, in the paper's adapted bases, and the basis-free form
  `master_abstract` used in the proofs.

**Over every field `K`, with no named premises:**
- **Lemma 2.1**: `laurent_rank : LaurentRank K`.

**For Paper III's `M(r)` (`Mmax`, a supremum over algebraically closed fields), with no named premises:**
- **Theorem 1.1(1) and the first claim of Theorem 1.1(3)**: `mmaxPolyDefect : MmaxPolyDefect`. For every
  `0 < α < log₂(6/5)` there is `c > 0` with `M(r) ≤ 2r − c r^α` (`r ≥ 1`) and `δ_M(r) ≥ c r^α` (`r ≥ 2`).
- **Theorem 1.1(2)**: `mmaxQuarter_final : MmaxDefect (3/4) (1/4)` and `mmaxFifth : MmaxDefect (4/5) (1/5)`.
- **Theorem 1.1(3), "in particular"**: `deltaQuarter_final : DeltaQuarter`, that is `δ_M(r) ≥ (3/4) r^{1/4}` for
  `r ≥ 2`.
- **Theorem 1.2(1)**: `mmaxLogBound : MmaxLogBound`.

**For `𝓜_d`-matrices over a finite field `F : Type`, with row and column index types `a, b : Type`, with no named
premises:**
- **Theorem 1.1(3), partition-rank bounds** (with `MRk_F(M) = CR(M) = r ≥ 2`): `prQuarter_holds : PRQuarter F n a b`,
  that is `PR_F(M) ≤ 4r − (3/4) r^{1/4}` (`d = 2`) and `PR_F(M) ≤ 2^d r − (3/4) d r^{1/4}` (`d ≥ 3`). As in the
  paper, it combines Paper III's Theorem 1.3 (proved for `F, a, b : Type` by the vendored bridge,
  `MLNCBridge.PaperIII_Thm13_holds`) with `δ_M(r) ≥ (3/4) r^{1/4}`; only the clause for `r ≥ 2` (Theorem 1.3(2)) is
  used. For arbitrary universes, `prQuarter_final` proves the same from the named premise `PaperIII_Thm13`.

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 155: 23 `lean/PaperVII/*.lean` (namespace `PaperVII`), 1 check module `lean/PaperVIICheck/AxPaperVII.lean`, the vendored Paper III record (38 `PaperIII` modules and its check module), the vendored PaperVI record tree (16 `PaperVI` modules, its check module, 24 `PaperIV`, 10 `TensorRanksII`, 37 `MLNC` and 2 `Bridge` modules) and 2 more `Bridge` modules from the PaperIV record |
| Build | full build from source, every module recompiled in dependency order: 155/155 modules compiled; no compiler output (0 errors, 0 warnings) from the 152 library modules (`build_final/`) |
| Axioms | 180/180 `#print axioms` lines of `AxPaperVII` depend only on `[propext, Classical.choice, Quot.sound]` or a subset; they cover the main results and every `PaperVII` theorem and lemma. The vendored checks, rerun in the same build: `AxPaperVI` 171/171, `PaperIIIAxioms` 161/161 |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | audits of an earlier development cut (`audits/AUDIT_SUMMARY.md`, `audits/AUDIT_P7V1_FINAL_*.md`) and of the changes leading to this release (`audits/AUDIT_P7V2_*.md`) |

## Contents and provenance

- `lean/PaperVII/` (23 modules, namespace `PaperVII`): the new formalization. The modules are `Statements`,
  `Laurent`, `MasterAux`, `MasterBlk`, `MasterPt`, `MasterPencil`, `MasterSchur`, `Adapt`, `MasterAbs1`, `MasterAbs`,
  `Step1`, `Step2`, `LogArith`, `LogBound`, `PaperIIIBase`, `SmallRanks`, `LogMain`, `PolyStep`, `PolyMain`,
  `PolyExplicit`, `PolyGeneral`, `PRBound` and `Final`.
- `lean/PaperVIICheck/AxPaperVII.lean`: prints `#print axioms` for the main results and for every `PaperVII`
  theorem and lemma.
- **Vendored unchanged from the PaperVI Lean 4 companion record version 1** (Zenodo `10.5281/zenodo.25494294`,
  concept `10.5281/zenodo.25494293`). All 90 of its `.lean` files are included, each byte-identical to the file of
  the same path in that record (its `BUILD_ORDER.txt` and `lakefile.toml` are replaced by this record's):
  - `lean/PaperVI/` (16 modules) and `lean/PaperVICheck/AxPaperVI.lean`;
  - `lean/PaperIV/` (24 modules), `lean/TensorRanksII/` (10), `lean/MLNC/` (37) and `lean/Bridge/Iface.lean`,
    `lean/Bridge/Mmax.lean`, which that record in turn vendors from the PaperIV Lean record version 1
    (`10.5281/zenodo.25480026`).
- **Vendored unchanged from the PaperIV Lean record version 1** (`10.5281/zenodo.25480026`), directly:
  `lean/Bridge/Encode.lean` and `lean/Bridge/Main.lean`, each byte-identical to the file of the same path in that
  record. They prove Paper III's Theorem 1.3 in the form `PaperIII_Thm13` for `F, a, b : Type`.
- **Vendored unchanged from the Paper III Sections 3–4 Lean record, version 6** (Zenodo `10.5281/zenodo.25500860`;
  Lean `v4.35.0` and the same Mathlib commit as here): all its `.lean` files, `lean/PaperIII/` (38 modules,
  namespace `PaperIII`) and its axiom check `lean/AxiomsCheck/PaperIIIAxioms.lean`, each byte-identical to the file
  of the same path in that record. The 38 `PaperIII` modules use Lean's module system (`module`, `public import`);
  they compile with the same toolchain.
- Hashes are listed in `VERIFICATION.md`.
- **What the new modules use from the vendored code:**
  - from `TensorRanksII`: the `crk` and `ncrk` definitions, the rank normal form and transport lemmas
    (`exists_normal_form`, `crk_transport`; `TensorRanksII.NcrkTransport`), the block lemmas (for example
    `block_core`), `M(4) ≤ 6` (`ncrk_le_six_of_crk_eq_four`; `TensorRanksII.NcrkGBound`) and
    `ncrk_le_two_mul_sub_popcount` (`TensorRanksII.NcrkPopcount`);
  - from `PaperIV`: transposition (`trSp`), the generic-point lemmas (for example `exists_common_generic`,
    `rank_le_of_generic`), the doubling recursion `ncrk_le_of_rec` (`PaperIV.H12`), `M(9) ≤ 14` (`ncrk_le_14`), and
    from `PaperIV.Thm13PR` the definitions `Mmax` and `deltaM`, the lemmas `popc_pos` and `Mmax_zero`, and the
    statement `PaperIII_Thm13` (with the `𝓜_d`-matrix notions `CR`, `MRk`, `PR` of `PaperIV.MultilinDefs`);
  - from `Bridge`: `MLNCBridge.PaperIII_Thm13_holds` (`Bridge.Main`);
  - from `PaperVI`: Lemma 3.1(1) (`univ_comp`), helper lemmas (for example `comp_blocks`, `comp_transport`,
    `finrank_map_eq_rank`),
    `M(11) ≤ 17`, `M(12) ≤ 20` and `M(13) ≤ 21` given `M(5) ≤ 7`
    (`ncrk_le_17`, `ncrk_le_20_of_base5`, `ncrk_le_21_of_base5`), the values of `H*_17` (`H17s`) and the definition
    `Base5`;
  - from `PaperIII`: its definitions of `crk` and `ncrk` (equal to the TensorRanksII ones by `rfl`),
    `ncrkBound_five_final` (`M(5) ≤ 7`, Paper III, Proposition 3.3), `ncrkBound_eight_final` (`M(8) ≤ 13`, Paper III,
    Proposition 3.5, an entry of Theorem 1.2(1)) and `crk_le_ncrk`.

## Building

The recorded build compiled each file directly with `lean` against a prebuilt Mathlib at the commit above.
- Each file was compiled with one thread (`--threads=1`) and the options `-DElab.async=false -DautoImplicit=false
  -DrelaxedAutoImplicit=false`, at most four files at a time.
- Every module was compiled from source, in the dependency order of `lean/BUILD_ORDER.txt`: waves of at most four
  files, each depending only on earlier waves. So each module imported only oleans written earlier in the same run,
  plus the prebuilt Mathlib.
- The final build wrote into an existing olean directory (that of the PaperVI record's build, later also used while
  developing the `PaperVII` modules), overwriting the olean of every module.

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the recorded build did
not go through Lake.

## What is formalized

"Named premise" means a result not formalized here, taken as an explicit premise (a `Prop`-valued definition) of
the theorems that use it. None is left for the headline results. The forms with named premises (`quarterBound`,
`mmaxQuarter`, `deltaQuarter`, `prQuarter`) are also included, and `prQuarter_final` takes `PaperIII_Thm13` for
arbitrary universes.

**Conventions:**
- **Matrix spaces** use the TensorRanksII definitions: `crk` is the maximum rank over the points of the space, and
  `ncrk` is the minimal compression size. Over an infinite field `crk` is the generic rank, so the results are stated
  over every infinite field `K : Type`, where the paper works over `F̄` and transfers to every field by Paper III
  Lemma 2.1, which is not applied here.
- **`M(r)`** is `Mmax r` (`PaperIV.Thm13PR`): the supremum over algebraically closed fields `K : Type`.
  **`δ_M(r)`** is `deltaM r`.
- **`DefectBound K c α`**: `ncrk L ≤ 2 crk L − c · crk(L)^α` for every space `L` over `K` with `crk L ≥ 1`.
- **Lemma 2.1** is stated with `X` in the role of `t⁻¹`: `S = S₀ + X S₁ + O(X²)` with entries in `K⟦X⟧`, and `σ`
  is the rank of `S` over the Laurent series `K⸨X⸩`.
- **Proposition 2.2** (`MasterSchur`) is stated in the paper's adapted bases. The Schur-complement rank `σ` is
  defined through the identity `crk Q₀,₁₂ = (k − b) + σ` of Proposition 2.2(1); the Schur complement over `F̄(t, x)`
  itself is not formalized. In (2), the bound `k + p_c + M(arg)` is proved in the sharper form `k + p_c + ncrk B̂'`
  with `crk B̂' ≤ arg`.

| Paper VII | Lean (namespace `PaperVII`) | Premises (fields) | File |
|---|---|---|---|
| Lemma 2.1 | `laurent_rank` (`LaurentRank K`) | none (every field) | `Laurent` |
| Lemma 2.1, pencil form (used for Proposition 2.2) | `pencil_rank` | none (infinite `K`) | `Laurent` |
| Proposition 2.2, in the paper's adapted bases | `master_schur` (`MasterSchur K`) | none (infinite `K`) | `MasterSchur` |
| Proposition 2.2, basis-free form | `master_abstract` | none (infinite `K`) | `MasterAbs` |
| Proof of Theorem 1.1, Steps 1–3: the quotient block `Q₂₁` | `quot_block` | none (every field) | `Step1` |
| Proof of Theorem 1.1, Steps 1–3: reduction to Proposition 2.2 for `Q₂₁` | `master_step` | none (infinite `K`) | `Step2` |
| Proof of Theorem 1.1, the real-analytic step | `poly_contra` | none (real and natural-number arithmetic only) | `PolyStep` |
| Proof of Theorem 1.1, the induction from the thresholds | `defect_induction` | none (infinite `K`) | `PolyMain` |
| Theorem 1.1(1) | `polyDefect` (`PolyDefect`) | none (infinite `K : Type`; `c` independent of the field) | `PolyGeneral` |
| Theorem 1.1(1) for `M(r)`, and `δ_M(r) ≥ c r^α` of Theorem 1.1(3) | `mmaxPolyDefect` (`MmaxPolyDefect`) | none | `PolyGeneral` |
| Theorem 1.1(2), `2r − (3/4) r^{1/4}` | `quarterBound_final` (`DefectBound K (3/4) (1/4)`) | none (infinite `K`) | `Final` |
| Theorem 1.1(2), `2r − (3/4) r^{1/4}` for `M(r)` | `mmaxQuarter_final` (`MmaxDefect (3/4) (1/4)`) | none | `Final` |
| Theorem 1.1(2), `2r − (4/5) r^{1/5}` | `fifthBound` (`DefectBound K (4/5) (1/5)`) | none (infinite `K`) | `PolyExplicit` |
| Theorem 1.1(2), `2r − (4/5) r^{1/5}` for `M(r)` | `mmaxFifth` (`MmaxDefect (4/5) (1/5)`) | none | `PolyGeneral` |
| Theorem 1.1(2), "moreover": `2r − (4/5) r^{13/50}` | — | not formalized | |
| Theorem 1.1(3), `δ_M(r) ≥ (3/4) r^{1/4}` | `deltaQuarter_final` (`DeltaQuarter`) | none | `Final` |
| Theorem 1.1(3), partition-rank bounds, finite `F` with `MRk_F(M) = CR(M)` | `prQuarter_holds` (`PRQuarter F n a b`) | none (`F, a, b : Type`) | `Final` |
| the same, any universe | `prQuarter_final` | `PaperIII_Thm13 F n a b` | `Final` |
| Theorem 1.1(3), partition-rank bounds, infinite `F` | — | not formalized | |
| Theorem 1.2(1), `M(r) ≤ 2r − ⌊log₂ r⌋` for `r ≥ 16` | `logBound` (`LogBound K`); `ncrk_le_Ulog` is the form `M(r) ≤ U(r)` of its proof, with `U` changed at `10`, `11` | none (infinite `K`) | `LogMain` |
| Theorem 1.2(1) for `M(r)` | `mmaxLogBound` (`MmaxLogBound`) | none | `LogMain` |
| Proof of Theorem 1.2(1), the base range: `M(t) ≤ smallBound(t)` for `t ≤ 31`, including `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` and `M(20) ≤ 36` | `ncrk_le_smallBound` (no named premise; for `crk L ≤ 31`); its induction steps `special_14`, `special_16`, `special_17`, `special_20` take the smaller values as an argument | none (infinite `K`) | `SmallRanks` |
| The cited base cases `M(5) ≤ 7` (Paper III, Proposition 3.3) and `M(8) ≤ 13` (Paper III, Proposition 3.5) | `base5`, `base8` (from the vendored Paper III record) | none (infinite `K`) | `PaperIIIBase` |
| Theorem 1.2(2) | — (`SmallBounds`, `Pow2Bound`, `MmaxSmallBounds`, `MmaxPow2Bound` are stated, not proved) | not formalized | |
| Slice-rank bounds of Theorems 1.1 and 1.2 | — | not formalized | |

The "Premises" column lists named premises and field assumptions. The induction steps `special_14`, `special_16`,
`special_17` and `special_20` also take the induction hypothesis (the smaller values) as an argument, and
`defect_induction` takes a base-range hypothesis and a threshold hypothesis, which `polyDefect`, `quarterBound` and
`fifthBound` supply.

The forms `quarterBound`, `mmaxQuarter`, `deltaQuarter` (`PolyExplicit`, `PolyGeneral`) and `prQuarter` (`PRBound`)
take `M(5) ≤ 7` and `M(8) ≤ 13` as named premises; the `_final` forms discharge them with `base5` and `base8`.

Named premise: only `PaperIII_Thm13 F n a b`, for `prQuarter_final` (and `prQuarter`). It is Paper III,
Theorem 1.3(1)–(2), finite-field case (`PaperIV/Thm13PR.lean`): `CR(M) = 1 ⇒ PR_F(M) = 1`, and
`PR_F(M) ≤ 4r − δ_M(r)` (`d = 2`) and `PR_F(M) ≤ 2^d r − d δ_M(r)` (`d ≥ 3`) when `r = CR(M) ≥ 2` and
`MRk_F(M) = r`. Only the second clause is used. For `F, a, b : Type` it is proved by the vendored bridge
(`MLNCBridge.PaperIII_Thm13_holds`), which gives `prQuarter_holds`.

**Stated in `Statements.lean` but not proved (no theorem uses them):**
- `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds`, `MmaxPow2Bound`: Theorem 1.2(2).

**Not formalized:**
- The slice-rank bounds of Theorems 1.1 and 1.2.
- The "moreover" clause of Theorem 1.1(2), `2r − (4/5) r^{13/50}`.
- The partition-rank bounds of Theorem 1.1(3) over infinite fields.
- Theorem 1.2(2): `M(18) ≤ 31`, `M(24) ≤ 43`, `M(26) ≤ 46`, `M(30) ≤ 55`, `M(32) ≤ 58` and
  `M(2^m) ≤ 2^{m+1} − m − 1`.
- The explicitness of the constant `c(α)` in Theorem 1.1(1): `PolyDefect` asserts only that some `c > 0` exists.
- The transfer of these results to an arbitrary, in particular finite, field. The vendored Paper III record
  formalizes the tool for it (Paper III, Lemma 2.1, without `PR_F`), but it is not applied here.
- The partition-rank bounds for `F`, `a` or `b` in a higher universe without the named premise `PaperIII_Thm13`.

**Proof route (differences from the paper):**
- **Lemma 2.1** is proved through a normal form `F N₀ E = diag(I, 0)`, `F N₁ E = [[A, 0], [C, I]]`
  (`exists_FE`), which makes a minor of size `rank N₀ + rank N̄₁` of `S` a nonzero power series.
- **Proposition 2.2** is proved without forming the Schur complement: the rank bounds come from the pencil form of
  Lemma 2.1 (`pencil_rank`: `rank(N₀ + ε N₁) ≥ rank N₀ + rank N̄₁` for all but finitely many `ε`) applied at a
  common generic point (`master_pt`).
- **Theorem 1.1**:
  - The reduction of the proof (normal form, transposition, the minimal compression `(p*, q*)` with maximal `p*`
    and the application of Proposition 2.2 to `Q₂₁`) is the lemma `master_step`.
  - In the real-analytic step (`poly_contra`), the paper's monotonicity argument in `θ` (`h'(θ) > 0`) is replaced
    by subadditivity of `t ↦ t^α`.
  - Theorem 1.1(1): the thresholds hold at some `u₀ > 0` by continuity at `u = 0`, where they reduce to
    `2^{−α} > 5/6` (`thr_exists`). The constant is `c = R₀^{−α}` with `R₀ ≥ 1/u₀`, and the base range uses only
    `ncrk L ≤ 2 crk L − 1`.
  - Theorem 1.1(2): the thresholds at `u = 3/256` (exponent 1/4) and `u = 1/20` (exponent 1/5) are checked
    numerically by comparing 4th and 5th powers. The base ranges `r ≤ 256` and `r ≤ 32` are covered by doubling
    bounds built on `ncrk_le_of_rec`, instead of the paper's `Δ(t) ≥ 3` for `t ≥ 7`: for exponent 1/4 with base cases
    `M(4) ≤ 6`, `M(5) ≤ 7`, `M(8) ≤ 13` and `M(12) ≤ 21` (from `M(12) ≤ 20`, `ncrk_le_20_of_base5`;
    `ncrk_le_H58`); for exponent 1/5 with the single base case `M(4) ≤ 6` (`ncrk_le_H4`).
  - Theorem 1.1(3): `δ_M(r) ≥ c r^α` follows from `M(t) ≤ 2t − c t^α` and subadditivity of `t ↦ t^α`
    (`deltaM_ge_of_mmax`). The partition-rank bounds combine `PaperIII_Thm13` with `δ_M(r) ≥ (3/4) r^{1/4}`, using
    `δ_M(r) ≤ 2r` so that no natural-number subtraction truncates; only the clause of `PaperIII_Thm13` for
    `r ≥ 2` is used.
- **Theorem 1.2(1)**:
  - The even case reduces, as in the paper, to a case analysis on `m = ⌊log₂ k⌋`; each case is a linear statement
    about the values of the bound function `Ulog` (`case_m4` … `case_big` in `LogBound.lean`).
  - The paper starts the induction from Paper VI's `H*_17(r)` for `r ≤ 31`. Here the base range is the table
    `smallBound` of `SmallRanks.lean`, which agrees with `H*_17` except at `r = 10, 11, 21, 22, 23`, where it is
    larger by one. The value `17` at `10` avoids the bound `M(10) ≤ 16` (Paper IV), which is not used; the value `18`
    at `11` (although `M(11) ≤ 17` is proved) keeps the bound function strictly increasing; the table values at ranks
    `21`, `22`, `23` follow from these by doubling. Below rank `16` the bound function `Ulog` takes the values of `smallBound`, so it equals the paper's
    `U` except at `10` and `11`; the case `m = 4` of the case analysis has one extra subcase (rank `10`).
  - The table is proved by strong induction on the rank: the cited bounds at `r = 4, 5, 8, 9, 11, 12, 13`; the
    master step at `r = 14, 16, 17, 20`, where the integer inequalities of Proposition 2.2 are contradicted by linear
    arithmetic using only coarse bounds on smaller ranks (`2c − n ≥ 1` and `n ≤ 4` for `1 ≤ c ≤ 3`, `2c − n ≥ 2` for
    `c ≥ 4`) together with `crk ≤ ncrk`; and doubling
    (`ncrk L ≤ crk L + M(⌊crk L / 2⌋)`, from the master step) at every other rank. The values at `14`, `16` and `17`
    are Paper VI's Theorem 1.2(2), proved here by this different route.

## Review

The record was reviewed in two stages by independent auditors that did not write the code.
- **An earlier development cut** of this record, before the vendored Paper III record and the modules
  `PaperIIIBase`, `SmallRanks` and `Final` were added: a statement-faithfulness audit during development
  (`audits/AUDIT_SUMMARY.md`), a final audit (`audits/AUDIT_P7V1_FINAL_1.md`, with the response
  `audits/AUDIT_P7V1_FINAL_1_RESPONSE.md`) and a delta check (`audits/AUDIT_P7V1_FINAL_2.md`, with the response
  `audits/AUDIT_P7V1_FINAL_2_RESPONSE.md`).
- **The changes leading to this release:** an audit of the changes (`audits/AUDIT_P7V2_FINAL_1.md`, with the response
  `audits/AUDIT_P7V2_FINAL_1_RESPONSE.md`) and a delta check of the fixed copy (`audits/AUDIT_P7V2_FINAL_2.md`, with
  the response `audits/AUDIT_P7V2_FINAL_2_RESPONSE.md`).

In these reports, "version 1" and "version 2" of the record refer to these two development cuts; this release is the
second.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean
sources against the paper by AI agents that did not write the code.
