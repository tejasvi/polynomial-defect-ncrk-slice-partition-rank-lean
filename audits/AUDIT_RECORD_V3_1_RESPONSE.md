# Response to Audit 1 of version 3 (Theorem 1.3 and Proposition 1.4)

The audit found SOUND WITH FIXES: no MUST finding, two SHOULD findings (documentation) and twelve NOTEs. All are
addressed below. No statement or proof changed; only docstrings of four new modules (`LogPlusDefs`, `Excl`,
`Statements3`, `LogPlusField`) were edited.

The fixed tree was rebuilt from source in dependency order: 167 files, all with exit code 0, no errors and no
warnings from the 163 library modules. The `#print axioms` lines all lie within `[propext, Classical.choice,
Quot.sound]`: 242 of `AxPaperVII`, 21 of `AxPaperVII3`, 171 of the vendored `AxPaperVI` and 161 of the vendored
`PaperIIIAxioms` (`build_final/`).

The audit compared the Lean statements with a candidate of version 3 of the paper. The statements of all theorems,
propositions and lemmas, and Tables 2 and 3, are identical in the final version 3 (whose `main.tex` sha256 is given
in the README); only the wording of the introduction differs.

## SHOULD findings

**S1. The field caveat.** Fixed. The module docstring of `Statements3.lean` and the docstrings of `LogPlusOneBound`
and `SmallDrops` now say that these are the paper's statements for infinite `K`, that for finite `K` the `crk` of
TensorRanksII is a maximum over `K`-points (see the field caveat in `PaperVII.Statements`), and that the forms over
every field are `LogPlusOneBoundField` and `SmallDropsField`.

**S2. Differences from the paper's Lemma 5.1.** Fixed. The module docstring of `Excl.lean` now lists the seven
differences named in the audit: the one-step exclusion of `ncrk ≥ r + N`; the companion inequality
`p* + 2q* ≥ 2r_Q − Δ_Q` and the clause "`c = 0` forces `j = r_Q`" are not used; the pair test `≤ q* − j` with the strict
inequality from Proposition 2.2(2); the second member `cB = crk B̂' ≤ arg`; the derived admissibility conditions on
`r_{Q_Q}`; the monotonicity of `U`; and `U t ≤ 2t` with `U 0 = 0` in place of `U t ≤ 2t − 1`.

## NOTE findings

**N1, N2 (the paper).** No change to this record. They concern the wording of Lemma 5.1 in the paper (it states
`≥ q* − j` where its proof gives `>`; the hypothesis `r − p* > q*` is automatic; at `r = 40` one exclusion suffices).
The README's proof-route section already describes the one-step exclusion used here.

**N3. `chain`.** Fixed: its docstring writes `cB = crk B̂' ≤ arg`, and both docstrings say "lines 1–3 of the chain, in
the form of line 3".

**N4. "Admissible".** Fixed: the docstring of `innerOK` lists the five conditions.

**N5. The summary of `certOK`.** Fixed: it now names the Paper VI record among the sources of the inherited bound.

**N6. `U28`.** Fixed: its docstring says that only the upper bounds are used and proved.

**N7. Wording "no named input".** Kept. The released documentation of this record and of the related records now uses
"named input" for results taken as explicit hypotheses; the version-2 files keep their wording and are unchanged.

**N8. Names.** The docstrings now state that `T3` and `Ufin` are the paper's `T` and `U`, and that the exponent `j`
of `2^j − 1` is the paper's `m`.

**N9. `Ufin` above 127.** No change, as the audit recommends; the README says that `Ufin` is `T(t)` for
`128 ≤ t ≤ 255`.

**N10. Four axiom outputs.** No change needed; the README and `VERIFICATION.md` report all four.

**N11. Universe.** Fixed: the docstring of `LogPlusField.lean` says "over every infinite field `K`".

**N12. Release files.** `README.md`, `VERIFICATION.md`, `lean/BUILD_ORDER.txt` and `SHA256SUMS` are generated for 167
files, list the eight files new in version 3, and report the `AxPaperVII3` output.
