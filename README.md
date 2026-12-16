# Lean proofs for Tirole (1985) revisited

This repository contains machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of all numbered results in two
papers by Ngoc-Sang Pham and Alexis Akira Toda:

* **ECMA**: "[Comment on 'Asset Bubbles and Overlapping Generations'](https://doi.org/10.3982/ECTA24365)", *Econometrica* (2026).
* **JET**: "Global Characterization of Equilibria in Tirole's (1985) Model with a
  Dividend-Paying Asset", revision for the *Journal of Economic Theory*, December 2026
  ([arXiv:2501.16560](https://arxiv.org/abs/2501.16560)).

Every result is proved with no `sorry` (missing proof) and uses only the three standard
axioms of Mathlib. The file `PaperResults.lean` lists every result in the order of the
papers, with the Lean theorems that prove it, and checks this.

[RESULTS.md](RESULTS.md) gives each result in words, its Lean name, and how the Lean
statement differs from the paper where it does (for example, where Lean proves a slightly
more general statement).

## Quick check

After installing Lean (see below), run in this folder:

```
lake exe cache get
lake build
lake env lean PaperResults.lean
```

The last command prints one line per result, for example

```
OK  JET Theorem 2: trichotomy, trichotomy_exclusive, IsSystemPath.eventually_mem_equilibriumSet
```

A missing proof or a nonstandard axiom would give an error instead.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's
notation (`s` for saving, `x` for asset holdings, `k_t`, `p_t` for detrended capital and
asset price). The model and the definition of equilibrium are in
`Tirole/JET/Model.lean`.

## Folder structure

| Folder | Content |
|---|---|
| `Tirole/Common/` | Mathematics used by both papers: no-arbitrage and fundamental value, the bubble characterization, concave functions, a fixed point theorem |
| `Tirole/JET/` | The JET paper, built bottom up from the model. File and theorem names are descriptive, not paper numbers, because numbers may change |
| `Tirole/ECMA/` | The ECMA comment. Results are stated on the JET model and reuse the JET results |
| `PaperResults.lean` | Check of every result, in paper order |
| `RESULTS.md` | Each result, its Lean name, and remarks |
| `figures/` | Python code for Figure 1 of the JET paper (not part of the Lean build) |

## How to install Lean and build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
about 7 GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan; open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then, in a new terminal, inside this folder:

```
lake exe cache get    # download precompiled Mathlib (several GB)
lake build            # build the proofs (about 10-30 minutes)
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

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

## License

MIT; see [LICENSE](LICENSE).
