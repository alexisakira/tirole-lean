import Tirole.JET.Saving
import Tirole.JET.OrdinalInada

/-!
# The saving assumption

JET paper, the assumption on preferences used from the "Equilibrium system" section on
(monotone saving). We state it without derivatives:

* `U` is continuous, quasi-concave, strictly increasing (`IsUtility`), and strictly
  quasi-concave;
* the ordinal Inada condition: `s ↦ U(w - s, R s)` is strictly increasing near `0` and
  strictly decreasing near `w`;
* the saving function `s(w, R)` is strictly increasing in `w` and nondecreasing in `R`.

This matches the paper's statement (revised 2026-12-13 to drop derivatives).
-/

open Set

namespace Tirole.JET

variable {U : ℝ → ℝ → ℝ}

/-- Saving is strictly increasing in the wage and nondecreasing in the interest rate. -/
structure IsMonotoneSaving (s : ℝ → ℝ → ℝ) : Prop where
  strictMono_w : ∀ R, 0 < R → StrictMonoOn (fun w => s w R) (Ioi 0)
  mono_R : ∀ w, 0 < w → MonotoneOn (fun R => s w R) (Ioi 0)

/-- **The saving assumption**, for a utility function `U` with saving function `s`. -/
structure SavingAssumption (U : ℝ → ℝ → ℝ) (s : ℝ → ℝ → ℝ) : Prop where
  utility : IsUtility U
  strictQC : IsStrictlyQuasiconcave U
  inada : OrdinalInada U
  saving : IsSavingFunction U s
  monotone : IsMonotoneSaving s

/-- If the saving problem has a unique solution for all `w, R > 0`, a saving function
exists. -/
theorem exists_savingFunction
    (huniq : ∀ w R, 0 < w → 0 < R → ∃! s, IsOptimalSaving U w R s) :
    ∃ s, IsSavingFunction U s := by
  classical
  refine ⟨fun w R => if h : 0 < w ∧ 0 < R then (huniq w R h.1 h.2).exists.choose else 0,
    fun w R hw hR => ?_, fun w R s' hw hR hs' => ?_⟩
  · simp only [And.intro hw hR, and_self, ↓reduceDIte]
    exact (huniq w R hw hR).exists.choose_spec
  · simp only [And.intro hw hR, and_self, ↓reduceDIte]
    exact (huniq w R hw hR).unique hs' (huniq w R hw hR).exists.choose_spec

end Tirole.JET
