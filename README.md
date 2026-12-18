# Lean proofs for Tirole (1985) revisited

[![Lean](https://github.com/alexisakira/tirole-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/tirole-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of all numbered results in two papers
by Ngoc-Sang Pham and Alexis Akira Toda:

* **ECMA**: "[Comment on 'Asset Bubbles and Overlapping Generations'](https://doi.org/10.3982/ECTA24365)",
  *Econometrica* (2026).
* **JET**: "Global Characterization of Equilibria in Tirole's (1985) Model with a Dividend-Paying
  Asset", revision for the *Journal of Economic Theory*, December 2026
  ([arXiv:2501.16560](https://arxiv.org/abs/2501.16560)).

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. [RESULTS.md](RESULTS.md) gives each result in words, its Lean name, and how the
Lean statement differs from the paper where it does (for example, where Lean proves a slightly
more general statement).

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation
(`s` for saving, `x` for asset holdings, `k_t`, `p_t` for detrended capital and asset price). The
model and the definition of equilibrium are in `Tirole/JET/Model.lean`.

## Folder structure

| Path | Content |
|---|---|
| `Tirole/Common/` | Mathematics used by both papers: no-arbitrage and fundamental value, the bubble characterization, concave functions, a fixed point theorem |
| `Tirole/JET/` | The JET paper, built bottom up from the model. File and theorem names are descriptive, not paper numbers, because numbers may change |
| `Tirole/ECMA/` | The ECMA comment. Results are stated on the JET model and reuse the JET results |
| `RESULTS.md` | Each result, its Lean name, and remarks |
| `figures/` | Python code for Figure 1 of the JET paper (not part of the Lean build) |
| `LICENSE` | MIT License |
| `LICENSE` | MIT License |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/tirole-lean tirole
cd C:\lean\tirole
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/tirole-lean
cd tirole-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours. The first `lake build` takes about 10–30 minutes.

The last command prints one line per result, for example

```
OK  JET Theorem 2: trichotomy, trichotomy_exclusive, IsSystemPath.eventually_mem_equilibriumSet
```

A missing proof or a nonstandard axiom gives an error instead.

## Figure 1 of the JET paper

The folder `figures/` contains `fig_examples.py`, which draws Figure 1 of the JET paper
(the equilibrium paths of Examples 3-5), and its output `fig_examples.pdf`. It needs Python 3
with NumPy and Matplotlib:

```
pip install numpy matplotlib
python figures/fig_examples.py
```

This writes `figures/fig_examples.pdf`. With `--usetex`, the labels are typeset by a local
LaTeX installation instead of Matplotlib's built-in Computer Modern fonts.

## Dependencies

* Mathlib, tag v4.35.0.
* Brouwer's fixed point theorem from https://github.com/math-xmum/Brouwer (MIT license),
  pinned to one commit. It is used only in the existence proofs.

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Ngoc-Sang Pham and Alexis Akira Toda.
