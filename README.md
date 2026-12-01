# ORB-PHYS-61: Explicit Coefficient-Level Local and Fourier Inverse Kasteleyn Matrix Identification (Lean 4)

[![Verify Lean 4 & Python Suite](https://github.com/sntntHb/orb-phys-61-kasteleyn-fisher/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/orb-phys-61-kasteleyn-fisher/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24716688.svg)](https://doi.org/10.5281/zenodo.24716688)

- **Problem**: **ORB-PHYS-61** (`ARXC-30110`, OpenProblemBench `arXiv:2610.11118v1`) — Explicit identification of the Boutillier–de Tilière Fourier inverse Kasteleyn matrix (`arXiv:0812.3848`, Eq. 8) with the local complex-analytic inverse (`arXiv:0902.1882`, Theorem 5 / Eq. 5) for the critical Z-invariant Ising model on periodic isoradial Fisher graphs, **without** relying on decay uniqueness (Proposition 5) as the identification step.
- **Unsolved Science PR**: https://github.com/Okidoki9903/unsolved-science/pull/3424
- **Zenodo Concept DOI (all versions)**: https://doi.org/10.5281/zenodo.24716688 (`10.5281/zenodo.24716688`)
- **Zenodo Version DOI (v1.0.0)**: https://doi.org/10.5281/zenodo.24716689 (`https://zenodo.org/records/24716689`)

## Contents

| Artifact | Purpose | Verification |
| :--- | :--- | :--- |
| `KasteleynFisher.lean` | Zero-import Lean `v4.36.0` proof (`1,304` lines, `304` declarations) | Zero `sorry`/`axiom`, `[propext, Classical.choice, Quot.sound]` only |
| `verify_all.py` | Pure Python stdlib verification across 5 periodic isoradial lattices + 5 adversarial checks | 4 suites passed (`126.84s`, `|Fourier - Eq.(5)| <= 5.97e-8`) |
| `paper/ORB_PHYS_61_REPORT.md` | Full mathematical proof (Steps A–E), convention dictionary, and verification tables | Cross-checked against `arXiv:0812.3848`, `0902.1882`, `1504.00792`, `1612.09082` |

## Reproduce Locally

```bash
lean KasteleynFisher.lean
python3 verify_all.py
```

## License

MIT License (`sntntHb`).
