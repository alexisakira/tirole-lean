import Tirole.ECMA.Technology
import Tirole.ECMA.Counterexample
import Tirole.JET.Existence

/-!
# Proposition 1 on the JET model, with existence

Pham and Toda (2026), Proposition 1, stated for the JET definition of equilibrium
(`Tirole.JET.Equilibrium`) in the stationary economy with log utility and
`F(K, L) = A K log(1 + L/K)` (`cexJET`).

The detailed estimates live in `Counterexample.lean`, which works with the detrended
system of the comment (`Tirole.Equilibrium`). `toECMA` turns every JET equilibrium into a
solution of that system, so those estimates apply. Existence comes from the JET
existence theorem.

* `prop1_i_jet`: the economy without the asset has the unique steady state
  `k* = βA/G - 1 > 0`, and `f'(k*) < G_d`.
* `prop1_ii_jet`: there is `κ > 0` such that for `0 < K₀ < κ` an equilibrium exists, every
  equilibrium is bubbleless with `(k_t, p_t) → (0, 0)`, and the equilibrium is unique.
-/

open Set Filter Topology Real

namespace Tirole

open Tirole.JET

variable {G β A : ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- The economy of Proposition 1 as a JET stationary economy. -/
noncomputable abbrev cexJET (G β A : ℝ) (D : ℕ → ℝ) : JET.Economy :=
  JET.Economy.stationary (logUtility β) (cexF A) G D

/-- A JET equilibrium (in reduced form) of the economy of Proposition 1 solves the system
of the comment. -/
noncomputable def toECMA (hG : 0 < G) (hA : 0 < A) (hK₀ : 0 < K₀)
    (r : ReducedEquilibrium (cexJET G β A D) K₀) : Tirole.Equilibrium (cexEconomy G β A D) K₀ where
  P := r.P
  R := r.R
  w := r.w
  s := r.s
  K := r.K
  K_zero := r.K_zero
  K_pos := r.K_pos hG (cexF_isStationaryTech hA hG) hK₀
  P_nonneg := r.P_nonneg
  saving := fun t => r.saving t
  rent := fun t => by
    have hk := r.k_pos hG (cexF_isStationaryTech hA hG) hK₀ t
    rw [r.R_eq hG (cexF_isStationaryTech hA hG) hK₀ t, cex_perWorker' hk]
    show _ = deriv (fun k => A * phi k) (r.k t)
    rw [cex_deriv hk]
  wage := fun t => by
    have hk := r.k_pos hG (cexF_isStationaryTech hA hG) hK₀ t
    rw [r.w_eq hG (cexF_isStationaryTech hA hG) hK₀ t, cex_wageFn hk]
    show _ = A * phi (r.k t) - r.k t * deriv (fun k => A * phi k) (r.k t)
    rw [cex_deriv hk, cex_wage hk]
  noArb := r.noArb
  clear := r.clear

/-- **Proposition 1 (i)**, on the JET model. -/
theorem prop1_i_jet (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) {Gd : ℝ} (hGd : 0 < Gd)
    (hA : max (2 * G / β) ((G / β) ^ 2 / Gd) ≤ A) :
    (∀ k, (0 < k ∧ JET.IsOptimalSaving (logUtility β) (wageFn (cexF A) k)
        (perWorker' (cexF A) k) (G * k)) ↔ k = β * A / G - 1) ∧
      0 < β * A / G - 1 ∧ perWorker' (cexF A) (β * A / G - 1) < Gd := by
  obtain ⟨h1, h2, h3⟩ := prop1_i (D := fun _ => 0) hG hβ0 hβ1 hGd hA
  have key : ∀ k, 0 < k → (JET.IsOptimalSaving (logUtility β) (wageFn (cexF A) k)
      (perWorker' (cexF A) k) (G * k) ↔ IsDiamondSteadyState (cexEconomy G β A fun _ => 0) k) := by
    intro k hk
    rw [cex_wageFn hk, cex_perWorker' hk]
    show _ ↔ 0 < k ∧ Tirole.IsOptimalSaving (logUtility β)
      (A * phi k - k * deriv (fun k => A * phi k) k) (deriv (fun k => A * phi k) k) (G * k)
    rw [cex_deriv hk, cex_wage hk]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  refine ⟨fun k => ⟨fun ⟨hk, h⟩ => (h1 k).1 ((key k hk).1 h), fun hk => ?_⟩, h2, ?_⟩
  · have hpos : 0 < k := hk ▸ h2
    exact ⟨hpos, (key k hpos).2 ((h1 k).2 hk)⟩
  · rw [cex_perWorker' h2, ← cex_deriv h2]; exact h3

/-- In a JET equilibrium with positive capital, the capital rent is not redefined. -/
lemma JET.Equilibrium.R_eq_Rred {E : JET.Economy} (hE : E.Standing)
    (e : JET.Equilibrium E K₀) (hK : ∀ t, 0 < e.K t) : e.R = e.Rred := by
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    have hi : 0 < e.i t := by
      have h := e.capital t
      have := hK (t + 1)
      rw [← h] at this
      exact pos_of_mul_pos_right this (hE.N_pos t).le
    exact (e.Rred_eq_of_i_pos hE t hi).symm

/-- **Proposition 1 (ii)**, on the JET model, with existence. There exists `κ > 0` such that,
if `0 < K₀ < κ`, an equilibrium exists, every equilibrium is bubbleless and has
`(k_t, p_t) → (0, 0)`, and any two equilibria have the same asset prices and capital. -/
theorem prop1_ii_jet (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) {Gd D₀ : ℝ}
    (hGd : 0 < Gd) (hGdG : Gd < G) (hD₀ : 0 < D₀) (hD : ∀ t, D₀ * Gd ^ t ≤ D t) :
    ∃ κ > 0, ∀ K₀ : ℝ, 0 < K₀ → K₀ < κ →
      Nonempty (JET.Equilibrium (cexJET G β A D) K₀) ∧
      (∀ e : JET.Equilibrium (cexJET G β A D) K₀,
        IsBubbleless e.R D e.P ∧ Tendsto (fun t => e.K t / G ^ t) atTop (𝓝 0) ∧
          Tendsto (fun t => e.P t / G ^ t) atTop (𝓝 0)) ∧
      (∀ e e' : JET.Equilibrium (cexJET G β A D) K₀, e.P = e'.P ∧ e.K = e'.K) := by
  obtain ⟨κ, hκ, H⟩ := prop1_ii hG hβ0 hβ1 hA hGd hGdG hD₀ hD
  have hDnn : ∀ t, 0 ≤ D t := fun t => (by positivity : 0 ≤ D₀ * Gd ^ t).trans (hD t)
  have htech := cexF_isStationaryTech hA hG
  have hE : (cexJET G β A D).Standing :=
    JET.Economy.stationary_standing hG (logUtility_isUtility hβ0 hβ1) htech.neo hDnn
  refine ⟨κ, hκ, fun K₀ hK₀ hlt => ⟨?_, fun e => ?_, fun e e' => ?_⟩⟩
  · -- existence
    refine exists_equilibrium hE (fun t w R hw hR => ?_) (fun t _ => ?_) hK₀
    · exact ⟨β * w, (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).2 rfl,
        fun y hy => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).1 hy⟩
    · show Tendsto (fun K => partialK (cexF A) K (G ^ t)) (𝓝[>] 0) atTop
      have hGt := pow_pos hG t
      have h1 : Tendsto (fun K : ℝ => K / G ^ t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.div_const (G ^ t)).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun K hK => div_pos hK hGt)
      refine (htech.inada.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with K hK
      exact (htech.neo.partialK_eq_perWorker' hK hGt).symm
  · set r := e.toReduced hE
    have hK : ∀ t, 0 < e.K t := r.K_pos hG htech hK₀
    obtain ⟨hb, hk, hp⟩ := (H K₀ hlt).1 (toECMA hG hA hK₀ r)
    refine ⟨?_, hk, hp⟩
    rw [JET.Equilibrium.R_eq_Rred hE e hK]
    exact hb
  · have h := (H K₀ hlt).2 (toECMA hG hA hK₀ (e.toReduced hE)) (toECMA hG hA hK₀ (e'.toReduced hE))
    exact ⟨congrArg Tirole.Equilibrium.P h, congrArg Tirole.Equilibrium.K h⟩

end Tirole
