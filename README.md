# feigenbaum-exclusion-lean

Pure-kernel **Lean 4** formalization and exact-integer verification suite accompanying the preprint:

> **Certified Quantitative Algebraic Exclusion for Feigenbaum and Classical Constants in Lean 4**  
> Ruifeng Cao\* and Xidan Song\* (*joint first authors, equal contribution, co-corresponding authors*)  
> Preprint: [hexagon:2612.05635v1](https://hexagonmath.org/2612.05635v1) (`HEX 1.0`, published December 23, 2026)  
> Companion Arb, lattice, Galois, and Witt-ring verification suite: [RuifengCao/feigenbaum-arithmetic-cap](https://github.com/RuifengCao/feigenbaum-arithmetic-cap) (Release `v1.0.0`)

Finite quantitative algebraic exclusion is strictly weaker than irrationality and transcendence. **Irrationality and transcendence remain open problems for both period-doubling Feigenbaum constants** ($\delta \approx 4.6692016$ and $\alpha \approx 2.5029078$). In this formalization, $e+\pi$ and $e\cdot\pi$ serve strictly as self-contained **Tier A** quantitative pipeline benchmarks proved directly from Mathlib definitions with zero external library dependencies (independent of December 2026 unrefereed Schanuel-conjecture and `AlgebraicIndependenceEPi` Lean 4 preprints currently under community specification audit and peer review).

## Trust-Base Separation and Verification Guarantees

- **Toolchain**: `leanprover/lean4:v4.19.0` pinned to Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (see `lean-toolchain` and `lake-manifest.json`).
- **Curated Compiled Core (`265` modules + `Axioms.lean`)**: Contains strictly the `235` zero-trust compiled modules recorded in `results/lean_final_audit.json` (including the `202`-module transitive closure of `Feigenbaum.lean`) plus the `30` zero-trust compiled modules from the bounded-error interface and degree-20 list-blocked calibration (`Feigenbaum.BoundedErrorTriangularData`, `Feigenbaum.BoundedErrorTriangularPolynomial`, and `Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked`). The `14` archived timeout/OOM attempts and uncompiled degree-120 Lean certificate chunks are intentionally excluded from `Feigenbaum/`.
- **Zero Proof Escapes**: `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, and `0` unsafe proof declarations (`Feigenbaum/PiBounds.lean` lines 130 and 143 contain two Mathlib-derived tactic-elaboration `unsafe Meta.evalExpr` witness unpackers whose generated subgoals are discharged by `norm_num1` under `--trust=0`).
- **Standard Axioms Only**: Every audited theorem in [Feigenbaum/Axioms.lean](Feigenbaum/Axioms.lean) depends solely on subsets of `{propext, Classical.choice, Quot.sound}`.

| Trust Tier | Meaning | Included Results |
| :--- | :--- | :--- |
| **Tier A** (unconditional, internal) | Enclosures for $e$ and $\pi$ proved inside Lean 4 from Mathlib definitions | $e+\pi$ and $e\cdot\pi$ through $D=40$ ($\|P\|_2 \le 17{,}433{,}475{,}778$ and $15{,}221{,}894{,}379$; Farey bounds $> 5.3\times 10^{25}$ and $1.7\times 10^{26}$) |
| **Tier C** (conditional on published rigorous enclosure) | Algebraic exclusion checked inside Lean 4 `--trust=0`; rational interval $[x_-, x_+]$ imported as an explicit premise | $\delta$ and $\alpha > 0$ through $D=50$ ($\|P\|_2 \le 375{,}463{,}480$ and $343{,}087{,}727$; reaching $7.46\times 10^{82}$ for $\alpha$ at $D=5$; Farey bounds $> 8.8\times 10^{249}$ and $3.2\times 10^{250}$) |
| **External exact $\mathbb{Z}$ only** (NOT Lean-certified) | Independently verified by arbitrary-precision Python integer scripts; outside the Lean-certified core | Degree-120 candidates for $\delta$ and $\alpha > 0$ ($H=95/100$ uniform, $318/329$ at $Q_{\mathrm{grid}}=4{,}096$) |

## Theorem-to-Module Map

| Claim / Component | Lean 4 Module(s) | Status |
| :--- | :--- | :--- |
| Dyadic rounding arithmetic | `Feigenbaum.Core`, `Feigenbaum.DyadicPrototype` | Lean `--trust=0` |
| Farey denominator lower bounds | `Feigenbaum.Farey`, `Feigenbaum.FareyInstances` | Lean `--trust=0` |
| Tier A $e$ and $\pi$ enclosures | `Exponential*`, `PiBounds`, `Analytic*`, `Pi104`, `Pi512` | Lean `--trust=0` |
| $LDL^{\mathsf T}$ certificate checker | `Feigenbaum.Lattice`, `MatrixData`, `MatrixSoundness` | Lean `--trust=0` |
| Common-scalar dual checker | `Feigenbaum.DualLattice`, `DualData`, `DualUnconditional` | Lean `--trust=0` |
| Triangular dual & radix Horner | `TriangularDualLattice`, `TriangularDualPolynomial`, `IntegerRadix`, `EncodedMatrix`, `HornerMatrix`, `ListBackedMatrix` | Lean `--trust=0` |
| Tier A $D=5,10,20,40$ exclusions | `UnconditionalInstances`, `UnconditionalDegree10`, `UnconditionalDegree20`, `DualUnconditional` | Lean `--trust=0` |
| Tier C $D=5,10,20$ exclusions | `Certificates.{Delta,AlphaPositive}PpublishedD{5,10,20}`, `TriangularDualCertificates.DeltaPpublishedD{5,20}` | Lean `--trust=0` |
| Tier C $D=50$ cached exclusions | `DualCertificates.*D50FiniteBlocksCached`, `TriangularDualCertificates.*D50FiniteCached` | Lean `--trust=0` |
| Bounded-error interface & $D=20$ calibration | `BoundedErrorTriangularData`, `BoundedErrorTriangularPolynomial`, `TriangularDualCertificates.DeltaPpublishedD20ListBlocked` (`28` modules) | Lean `--trust=0` |
| External $D=120$ exact-$\mathbb{Z}$ audit | `scripts/audit_triangular_round5.py`, `certificates*/{delta,alpha_positive}_ppublished_d120.json` | External exact $\mathbb{Z}$ |
| Ancillary paper replay & manifest audit | `results/lean_final_audit.json`, `results/exclusion_results.{json,csv}`, `results/farey_certificates.json`, `results/verify_paper_a_numbers.py` | Python stdlib |

## Repository Layout

```text
Feigenbaum.lean                          Master entrypoint (202-module transitive closure)
Feigenbaum/                              264 Lean 4 library & certificate modules + Axioms.lean
scripts/                                 45 generator/audit scripts + check_no_sorry.py
tests/                                   4 adversarial & regression test modules (50 tests)
results/                                 Sanitized audit JSON/CSV tables & paper replay script
certificates/                            External D=120 basis/inverse JSON certificates
certificates_triangular_dual/            External D=120 triangular dual JSON certificates
certificates_triangular_bounded_error/   External D=120 bounded-error witness summaries
SHA256SUMS.txt                           SHA-256 checksums for all tracked payload files
```

## Reproducing Checks

### 1. Lean 4 kernel checks (requires [elan](https://github.com/leanprover/elan), automatically selects `v4.19.0`)

```bash
lake exe cache get
lake build
lake env lean --trust=0 Feigenbaum/Axioms.lean
```

### 2. Zero-dependency Python checks (Python 3.12+)

```bash
python scripts/check_no_sorry.py
python -m unittest discover -s tests -v
python results/verify_paper_a_numbers.py
python scripts/audit_triangular_round5.py
```

`audit_triangular_round5.py` independently re-verifies all `14,762` entries of `V B' = [I | m]`, all `14,641` entries of `B' C`, and all `121` endpoint and margin inequalities for both external degree-120 candidates (this overwrites `audit_seconds` inside `results/triangular_external_round5_audit.json`).

## Citation

See [CITATION.cff](CITATION.cff).

```bibtex
@software{CaoSong2026FeigenbaumLean,
  author    = {Ruifeng Cao and Xidan Song},
  title     = {feigenbaum-exclusion-lean: Certified Quantitative Algebraic Exclusion for Feigenbaum and Classical Constants in Lean 4},
  version   = {v1.0.0},
  year      = {2026},
  note      = {Companion formalization to Hexagon preprint hexagon:2612.05635v1},
  url       = {https://github.com/RuifengCao/feigenbaum-exclusion-lean}
}
```

## License

MIT License (see [LICENSE](LICENSE)).
