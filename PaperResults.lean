/-
# Check of all formalized results, in the order of the papers

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "result" name₁ name₂ …` names a result of one of the two papers and the
Lean theorems that prove it. For each line, Lean checks that every theorem is fully proved
and uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`,
`Quot.sound`). A `sorry` or any other axiom gives an error.

The output has one line per result, starting with "OK". Any problem shows up as an error.

Numbering:
* JET = Pham and Toda, "Global Characterization of Equilibria in Tirole's (1985) Model with
  a Dividend-Paying Asset", revision of December 2026. The numbers may change in the
  published version; the comment at the end of each line gives the LaTeX label.
* ECMA = Pham and Toda (2026), "Comment on 'Asset Bubbles and Overlapping Generations'",
  Econometrica (published numbering).
-/
import Tirole

open Lean Elab Command Tirole Tirole.JET

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "result" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"


/-! JET Section 2: model and equilibrium -/
#paper "JET Lemma 2.1" ReducedEquilibrium.toEquilibrium Equilibrium.toReduced nonempty_equilibrium_iff -- lem:eq
#paper "JET Proposition 2.2" exists_equilibrium -- prop:exist
#paper "JET Lemma 2.3" ReducedEquilibrium.K_pos ReducedEquilibrium.R_eq ReducedEquilibrium.w_eq ReducedEquilibrium.k_succ_le ReducedEquilibrium.p_le ReducedEquilibrium.k_bdd -- lem:k
#paper "JET Assumption 3 => unique saving" existsUnique_optimalSaving exists_equilibrium_of_ordinalInada -- asmp:s
#paper "JET Lemma 2.4" separable_savingAssumption -- lem:s
#paper "JET Lemma 2.5" SystemContext.mem_gDom_zero SystemContext.exists_g_lt SystemContext.gDom_relOpen SystemContext.continuousOn_g SystemContext.g_strictMono_k SystemContext.g_strictAnti_p SystemContext.mem_gDom_of_le -- lem:g
#paper "JET Proposition 2.6" nonempty_equilibrium_iff_systemPath -- prop:system
#paper "JET Lemma 2.7" fundValue_lt_iff_summable isBubbleless_iff_not_summable -- lem:bubble
#paper "JET Proposition 2.8" equilibriumSet_eq_Icc isCompact_equilibriumSet IsSystemPath.mono IsSystemPath.mono_R IsSystemPath.mono_w IsSystemPath.mono_V IsSystemPath.mono_B -- prop:p0
#paper "JET Corollary 2.9" IsSystemPath.bubbleless_unique -- cor:unique_bubbleless

/-! JET Section 3: main results -/
#paper "JET Lemma 3.1" SystemContext.diamondPath_converges SystemContext.diamondPath_converges_pos IsSystemPath.k_le_diamondPath -- lem:diamond
#paper "JET Theorem 1" SystemContext.exists_unique_bubbleless SystemContext.exists_unique_bubbleless_of_growth -- thm:bubbleless
#paper "JET Lemma 3.2" IsSystemPath.isBubbleless_of_not_summable -- lem:impossible1
#paper "JET Lemma 3.3" IsSystemPath.unique_bubbleless_limsup -- lem:impossible2
#paper "JET Proposition 3.4" IsSystemPath.longRun -- prop:longrun
#paper "JET Corollary 3.5" IsSystemPath.asymptoticallyBubbly_unique -- cor:unique_bubble
#paper "JET Theorem 2" trichotomy trichotomy_exclusive -- thm:eqset
#paper "JET Theorem 3" collapse_or_bubble collapse_bubble_threshold -- thm:necessity
#paper "JET Corollary 3.6" Tirole.ECMA.theorem_1 -- cor:small_dividends
#paper "JET Theorem 4" capital_collapse_equilibrium -- thm:curse
#paper "JET Remark after Theorem 4 (footnote)" capital_collapse_of_wage_ratio -- rem:collapse
#paper "JET Example 1" cdDep_wageFn cdDep_capital_collapse cdDep_no_overaccumulation -- curse_example1
#paper "JET Example 2" cex_example_collapse -- curse_example2
#paper "JET Theorem 5" continuum SystemContext.stationaryPrice_pos -- thm:continuum

/-! JET Section 4: closed-form examples -/
#paper "JET Section 4 (equilibrium system)" cd_isSystemPath_iff -- sec:example
#paper "JET Lemma 4.1" cd_x_of_isSystemPath cd_isSystemPath_of_x cdK_closed cdd_succ cdd_div_cdP -- lem:CD
#paper "JET Lemma 4.2" tendsto_cdK tendsto_cdK_zero -- lem:kx
#paper "JET Example 3" cd_example_collapse -- exmp:k0
#paper "JET Example 4" cd_example_bubbly -- exmp:bubbly
#paper "JET Example 5" cd_example_asymBubbleless -- exmp:asym_bubbleless

/-! JET Appendix A (lemmas for Section 2) -/
#paper "JET Lemma A.1" IsSavingFunction.continuousOn IsSavingFunction.uniform_tendsto -- lem:s_cont
#paper "JET Lemma A.2" truncated_exists boxZeroTheorem -- lem:Teq

/-! JET Appendix B (lemmas for Section 3) -/
#paper "JET Lemma B.1" IsSystemPath.k_converges -- lem:kconverge
#paper "JET Lemma B.2" IsSystemPath.rising_rates -- lem:Rinc
#paper "JET Lemma B.3" IsSystemPath.rate_falls_below_G -- lem:Rdec1
#paper "JET Lemma B.4" IsSystemPath.rates_fall_above_G -- lem:Rdec2
#paper "JET Lemma B.5" IsSystemPath.perturbation_bubbly -- lem:right

/-! JET Online Appendix D -/
#paper "JET Proposition D.1" bubbly_lower_endpoint -- prop:bubbly-minimum

/-! ECMA comment -/
#paper "ECMA Lemma 2.1" Tirole.ECMA.lemma_2_1
#paper "ECMA Lemma 2.2" Tirole.ECMA.lemma_2_2
#paper "ECMA Lemma 2.3" Tirole.ECMA.lemma_2_3
#paper "ECMA Example 1" logSystemContext
#paper "ECMA Lemma 3.1" resource_curse
#paper "ECMA Proposition 1" prop1_i_jet prop1_ii_jet
#paper "ECMA Theorem 1" Tirole.ECMA.theorem_1
#paper "ECMA Theorem 2" Tirole.ECMA.theorem_2
#paper "ECMA Example 2" Tirole.ECMA.example_2
#paper "ECMA Example 3" Tirole.ECMA.example_3
#paper "ECMA Lemma A.1" log_one_sub_gt
#paper "ECMA Lemmas A.2-A.5" Tirole.ECMA.lemma_A_2 Tirole.ECMA.lemma_A_3 Tirole.ECMA.lemma_A_4 Tirole.ECMA.lemma_A_5
