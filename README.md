# gilbreath-conjecture-lean4
Formal verification in Lean 4 and algebraic/lattice invariants for Gilbreath's conjecture

# Algebraic Invariants, Lattice Contraction, and Formal Verification in Gilbreath's Conjecture

[![DOI](https://zenodo.org)](https://doi.org)
[![Lean 4](https://shields.io)](https://github.io)
[![License: MIT](https://shields.io)](LICENSE)

This repository contains the preprint PDF, LaTeX source, and machine-checked **Lean 4** formalization of algebraic and lattice invariants for **Gilbreath's conjecture** on iterated absolute differences of consecutive primes.

## Main Results

1. **Modular Linearization over $\mathbb{F}_2$ and $\mathbb{Z}/4\mathbb{Z}$:**
   - Exact parity projection via Pascal's triangle modulo $2$ and Lucas's theorem at Mersenne heights $k = 2^m - 1$.
   - Interior evolution of the second binary digit $b_k(j)$ ($j \ge 2$) as a linear cellular automaton (Rule 90) over $\mathbb{F}_2$, isolating the single nonlinear boundary defect at $d_k(2)$.
2. **Protective Buffer Erosion & Lattice Contraction:**
   - Sharp erosion bound $m(k+1) \ge m(k) - 1$ for the protective $\{0, 2\}$-buffer length $m(k)$.
   - Discrete $L^1$-dissipation identity $|x - y| = x + y - 2\min(x, y)$ and two-step range bound $\mathcal{T}^2(x, y, z) \le \max(x, y, z) - \min(x, y, z)$.
3. **Formal Verification (`Gilbreath.lean`):**
   - Complete, axiom-free Lean 4 proofs (`sorry`-free) of the $\{1, 0, 2\}$ absorbing invariant, two-step compression on $\{0, 2, 4\}$, $L^1$-dissipation, two-step oscillation bound, and the buffer erosion law.

## Repository Structure

- `Gilbreath.lean` — Lean 4 formal proofs built with `Mathlib`.
- `lakefile.toml` & `lean-toolchain` — Reproducible Lean 4 build configuration.
- `paper.tex` — LaTeX source code of the preprint.
- `Gilbreath_Conjecture.pdf` — Compiled preprint document.

## How to Verify Locally

Ensure you have [elan](https://github.com) installed, then run:

```bash
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{gilbreath_lean4_2027,
  author       = {Denis Burdeyniy},
  title        = {Algebraic Invariants, Lattice Contraction, and Formal Verification in Gilbreath's Conjecture},
  year         = {2027},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25867536},
  url          = {https://doi.org}
}
```
[![Lean Action CI](https://github.com)](https://github.com)).
