# BitScale in Lean 4

[![arXiv](https://img.shields.io/badge/arXiv-2612.47681-b31b1b)](https://arxiv.org/abs/2612.47681) [![Lean](https://img.shields.io/badge/Lean-4.37.1-315782)](lean-toolchain) [![Lean verification](https://github.com/LinKunJun/BitScale/actions/workflows/lean.yml/badge.svg)](https://github.com/LinKunJun/BitScale/actions/workflows/lean.yml)

**[How Many Bits Do Shortest Paths Require? Integer weights, real aspect ratios and planar boundary sources](https://arxiv.org/abs/2612.47681)**

Peiyuan Lin · arXiv:2612.47681 · 2026

Start with the [theorem index](THEOREMS.md) to locate a result in the Lean source and check the SHA-256 fingerprint of the manuscript. The [assumptions register](ASSUMPTIONS.md) distinguishes explicit hypotheses from kernel axiom dependencies.

Appendix F.1 uses four matrix identities or inequalities declared as axioms. The assumptions register also lists explicit mathematical inputs for Sections 3 and 4.

## Archived release

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25821062.svg)](https://doi.org/10.5281/zenodo.25821062)

Cite [v1.0.0](https://doi.org/10.5281/zenodo.25821062) to reproduce this snapshot or [the project DOI](https://doi.org/10.5281/zenodo.25821061) to reference all versions.

## Build

Use Lean **4.37.1** and Mathlib **v4.37.1**. The toolchain and Mathlib revision are pinned in this directory. Run the following from the directory containing `lakefile.toml` with Elan, Lake and Git available.

```sh
lake update
lake exe cache get
lake build
```

The dependency download can be large. On a shared system, set `LEAN_NUM_THREADS` to the number of threads allocated to the build. The library root [MainResults](Proofs/MainResults.lean) imports the proof families and prints the axiom dependencies.

## Reproduce the audit

With Python 3.9 or newer, run `python3 verify.py` after obtaining the dependencies. The script checks the exact source set, runs the build and replays the Lean queries. To inspect a downloaded release without compiling, run `python3 verify.py --source-only`. SHA-256 verification assumes the distributed LF line endings.

The snapshot includes 228 Lean files and 492 selected declaration reports. [Raw output](audit/axioms.txt) and [machine-readable records](audit/results.json) are provided. These counts include supporting lemmas. They measure the scope of the audit.

## Layout

- `Proofs/` contains the complete local import closure of the selected modules.
- `Review`, `AnalysisBounds` and `SharedWalk` contain shared definitions or lemmas. Some dependencies use the other manuscript’s namespace.
- `THEOREMS.md` gives the correspondence and differences in formulation.
- `ASSUMPTIONS.md` records classical inputs.

The formal statements specify exactly what was checked. The correspondence to prose is a separate mathematical judgment. This collection covers the results listed in the index.

## License

The code is distributed under the [Apache License 2.0](LICENSE).
