# Results and their Lean proofs

All results below are proved in Lean with no `sorry`, using only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`. `PaperResults.lean` checks this.

JET numbers refer to the December 2026 revision; they may change in the published
version. Lean names do not use paper numbers, so only this file and `PaperResults.lean`
need updating if they do.

## Modeling conventions

These follow the text of the JET paper.

* "Increasing" means weakly increasing; "strictly increasing" means strictly increasing.
* Utility `U_t : ℝ₊₊² → ℝ` is continuous, quasi-concave, and strictly increasing: if
  `(c^y, c^o) ≤ (c^y', c^o')` coordinatewise and they differ, then `U` is strictly larger.
  In two dimensions, this is the same as strictly increasing in each argument.
* `F_t : ℝ₊² → ℝ₊` is homogeneous of degree 1, concave, and continuously differentiable on
  `ℝ₊₊²` with positive partial derivatives.
* An equilibrium is a nonnegative sequence with capital rent `R_t > 0` and wage `w_t > 0`.
  Consumption is positive, and saving lies in the open interval `(0, w)`.
* The stationary assumptions are the paper's: `f'` strictly decreasing; saving `s(w, R)`
  strictly increasing in `w` and increasing in `R`; the Inada condition in Assumption 3 is
  ordinal (no derivatives). No assumption involves second derivatives.

## JET paper

| Result | Lean file / main names | Remarks |
|---|---|---|
| Definition 1 (equilibrium) | `Model` / `Equilibrium`, `Economy.Standing` | |
| Lemma 2.1 (reduced equilibrium conditions) | `Model`, `ReducedSystem` / `ReducedEquilibrium.toEquilibrium`, `Equilibrium.toReduced`, `nonempty_equilibrium_iff` | |
| Proposition 2.2 (existence of equilibrium) | `Existence` / `exists_equilibrium` | Uses Lemmas A.1, A.2 |
| Lemma 2.3 (positive capital, factor prices, bounds) | `Stationary` / `ReducedEquilibrium.K_pos`, `R_eq`, `w_eq`, `k_succ_le`, `p_le`, `k_bdd` | |
| Assumption 3 implies unique saving `s(w, R) ∈ (0, w)` | `OrdinalInada` / `existsUnique_optimalSaving`, `exists_equilibrium_of_ordinalInada` | |
| Lemma 2.4 (separable utility) | `Separable` / `separable_savingAssumption` | |
| Lemma 2.5 (the function `g`) | `EquilibriumSystem` / `SystemContext.mem_gDom_zero`, `exists_g_lt`, `gDom_relOpen`, `continuousOn_g`, `g_strictMono_k`, `g_strictAnti_p`, `mem_gDom_of_le` | `g` strictly monotone (no derivatives) |
| Proposition 2.6 (equilibrium system in `(k_t, p_t)`) | `EquilibriumSystem` / `nonempty_equilibrium_iff_systemPath` | |
| Lemma 2.7 (bubble characterization, Montrucchio) | `Common/BubbleCharacterization` / `fundValue_lt_iff_summable`, `isBubbleless_iff_not_summable` | |
| Proposition 2.8 (equilibrium set; monotonicity) | `EquilibriumSet` / `equilibriumSet_eq_Icc`, `isCompact_equilibriumSet`; `Monotonicity` / `IsSystemPath.mono`, `mono_R`, `mono_w`, `mono_V`, `mono_B` | |
| Corollary 2.9 (unique bubbleless equilibrium) | `EquilibriumSet` / `IsSystemPath.bubbleless_unique` | |
| Lemma 3.1 (Diamond economy) | `Diamond` / `SystemContext.diamondPath_converges`, `diamondPath_converges_pos`, `IsSystemPath.k_le_diamondPath` | |
| Theorem 1 (bubbleless equilibrium) | `BubblelessExistence` / `SystemContext.exists_unique_bubbleless`, `exists_unique_bubbleless_of_growth` | `G_d < R*` is stated as: `D_t ≤ c^t` eventually, for some `0 < c < R*` |
| Lemma 3.2 (impossibility of bubbles I) | `BubbleImpossibility` / `IsSystemPath.isBubbleless_of_not_summable` | |
| Lemma 3.3 (impossibility of bubbles II) | `BubbleImpossibility` / `IsSystemPath.unique_bubbleless_limsup` | |
| Proposition 3.4 (long-run behavior) | `LongRun` / `IsSystemPath.longRun` | `R ≥ G_d` is stated as: `D_t ≤ c^t` eventually, for every `c > R` |
| Corollary 3.5 (unique asymptotically bubbly equilibrium) | `LongRun` / `IsSystemPath.asymptoticallyBubbly_unique` | |
| Theorem 2 (trichotomy) | `Trichotomy` / `trichotomy`, `trichotomy_exclusive` | |
| Theorem 3 (bubble necessity: collapse or bubble, threshold `κ`) | `BubbleNecessity` / `collapse_or_bubble`, `collapse_bubble_threshold` | `f'(k) < G_d` is stated as: `c^t < D_t` infinitely often, for some `c > f'(k)`; `κ ∈ [0, ∞]` |
| Corollary 3.6 (large capital, small dividends) | `ECMA/Theorem1` / `ECMA.theorem_1` | |
| Theorem 4 (capital collapse) | `CapitalCollapseGeneral` / `capital_collapse_equilibrium` | Assumptions 1-2 only, for equilibria as in Definition 1. `CapitalCollapse` / `capital_collapse` is the same result for the equilibrium system |
| Remark after Theorem 4, footnote (`ω(k)/k → 0`) | `CapitalCollapseGeneral` / `capital_collapse_of_wage_ratio` | |
| Examples 1, 2 | `TechnologyExamples` / `cdDep_wageFn`, `cdDep_capital_collapse`, `cdDep_no_overaccumulation`, `cex_example_collapse` | |
| Theorem 5 (continuum of equilibria) | `Continuum` / `continuum`, `SystemContext.stationaryPrice_pos` | |
| Section 4 setup (Cobb-Douglas, log utility) | `CobbDouglas` / `cdSystemContext`, `cd_isSystemPath_iff` | |
| Lemma 4.1 (change of variables) | `CobbDouglas` / `cd_x_of_isSystemPath`, `cd_isSystemPath_of_x`, `cdK_closed`, `cdd_succ`, `cdd_div_cdP` | |
| Lemma 4.2 (convergence of capital) | `CobbDouglas` / `tendsto_cdK`, `tendsto_cdK_zero` | |
| Examples 3, 4, 5 | `CobbDouglas` / `cd_example_collapse`, `cd_example_bubbly`, `cd_example_asymBubbleless` | Includes the claims in the text (Assumption 4, which case of Theorem 2 occurs) |
| Lemma A.1 (continuity of saving) | `Saving` / `IsSavingFunction.continuousOn`, `uniform_tendsto` | |
| Lemma A.2 (truncated economy) | `TruncatedEconomy` / `truncated_exists`; `Common/Brouwer` / `boxZeroTheorem` | Box zero theorem (Poincaré–Miranda) derived from Brouwer's theorem |
| Lemma B.1 (capital converges when `p_t → 0`) | `LongRun` / `IsSystemPath.k_converges` | |
| Lemma B.2 (rising interest rates) | `LongRunCases` / `IsSystemPath.rising_rates` | `R > G` is stated as `R_t > G` for some `t` (`R_t` increases). In Lemmas B.2-B.4, conditions on `R_t` are stated through `k_t` (equivalent, since `f'` is strictly decreasing) |
| Lemma B.3 (interest rate falls to at most `G`) | `LongRunCases` / `IsSystemPath.rate_falls_below_G` | |
| Lemma B.4 (interest rates fall only above `G`) | `LongRunCases` / `IsSystemPath.rates_fall_above_G` | |
| Lemma B.5 (perturbation) | `LongRunCases` / `IsSystemPath.perturbation_bubbly` | |
| Proposition D.1 (bubbly lower endpoint) | `BubblyMinimum` / `bubbly_lower_endpoint` | Uses `x_0 = 1/100` and explicit bounds instead of a Taylor expansion |

## ECMA comment

The results are stated on the JET model (`Tirole/JET/Model.lean`). The counterexample
estimates of Section 3 also have a version on the comment's detrended system
(`Tirole/ECMA/Model.lean`).

| Result | Lean name | Remarks |
|---|---|---|
| Lemma 2.1 | `ECMA.lemma_2_1` | `g` strictly monotone instead of `g_k > 0`, `g_p < 0` |
| Lemma 2.2 | `ECMA.lemma_2_2` | |
| Lemma 2.3 | `ECMA.lemma_2_3` | |
| Example 1 | `logSystemContext` | |
| Lemma 3.1 | `resource_curse` | New, shorter proof of the same statement |
| Proposition 1 | `prop1_i_jet`, `prop1_ii_jet` | |
| Theorem 1 | `ECMA.theorem_1` | New proof without the implicit function theorem or second derivatives; `κ`, `δ` do not depend on dividends; `G_d < G` replaced by `∑ d_t < ∞` |
| Theorem 2 | `ECMA.theorem_2` | Assumes `s(w, R) → ∞` as `w → ∞` and `ω(k) → ∞` directly |
| Examples 2, 3 | `ECMA.example_2`, `ECMA.example_3` | |
| Lemma A.1 | `log_one_sub_gt` | |
| Lemmas A.2-A.5 | `ECMA.lemma_A_2` … `ECMA.lemma_A_5` | |
| Lemma A.6 | not formalized | Used only in the original proof of Theorem 1, which the Lean proof does not need |
