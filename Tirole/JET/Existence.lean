import Tirole.JET.TruncatedEconomy
import Tirole.Common.Brouwer
import Tirole.JET.OrdinalInada

/-!
# Existence of equilibrium, final form

Combines `exists_equilibrium_of_boxZero` with the box zero theorem proved from Brouwer's theorem.
-/

open Filter Topology

namespace Tirole.JET

/-- **Existence of equilibrium.** Suppose the standing assumptions of the model section hold, the utility
maximization problem has a unique solution `s_t(w, R) ∈ (0, w)` for all `w, R > 0`
and all `t`, and the Inada condition `lim_{K ↓ 0} F_{t,K}(K, N_t) = ∞` holds for all
`t ≥ 1`. Then for any initial capital `K₀ > 0` and dividends `D_t ≥ 0`, a rational
expectations equilibrium exists. -/
theorem exists_equilibrium {E : Economy} (hE : E.Standing)
    (huniq : ∀ t w R, 0 < w → 0 < R → ∃! s, IsOptimalSaving (E.U t) w R s)
    (hInada : ∀ t, 1 ≤ t → Tendsto (fun K => partialK (E.F t) K (E.N t)) (𝓝[>] 0) atTop)
    {K₀ : ℝ} (hK₀ : 0 < K₀) : Nonempty (Equilibrium E K₀) :=
  exists_equilibrium_of_boxZero hE huniq hInada boxZeroTheorem hK₀

/-- **Existence of equilibrium under the ordinal Inada condition.** If each `U_t`
is strictly quasi-concave and `s ↦ U_t(w - s, R s)` is strictly increasing near `0` and
strictly decreasing near `w`, then the utility maximization problem has a unique
solution, so an equilibrium exists. -/
theorem exists_equilibrium_of_ordinalInada {E : Economy} (hE : E.Standing)
    (hsq : ∀ t, IsStrictlyQuasiconcave (E.U t)) (hIn : ∀ t, OrdinalInada (E.U t))
    (hInada : ∀ t, 1 ≤ t → Tendsto (fun K => partialK (E.F t) K (E.N t)) (𝓝[>] 0) atTop)
    {K₀ : ℝ} (hK₀ : 0 < K₀) : Nonempty (Equilibrium E K₀) :=
  exists_equilibrium hE
    (fun t _ _ hw hR => existsUnique_optimalSaving (hE.utility t).continuousOn (hsq t) (hIn t)
      hw hR)
    hInada hK₀

end Tirole.JET
