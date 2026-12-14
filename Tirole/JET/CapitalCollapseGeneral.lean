import Tirole.JET.CapitalCollapse

/-!
# Capital collapse without assumptions on saving

JET paper, the theorem on capital collapse and the remark after it, stated for equilibria
in the sense of the definition of equilibrium, under Assumptions 1-2 only. Saving need not
be unique or monotone: the proofs use only feasibility (`s_t < w_t`) and no-arbitrage.

Main results:
* `capital_collapse_equilibrium`: the capital-collapse theorem (`ω(k) ≤ C k^α` near `0` with
  `α > 1/2`, and `d_t ≥ d̲ r^t`).
* `capital_collapse_of_wage_ratio`: the claim in the remark after it: if `ω(k)/k → 0` as
  `k → 0`, capital collapses for small initial capital, with no condition on dividends.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

namespace ReducedEquilibrium

variable (hG : 0 < G) (hF : IsStationaryTech F G) (hK₀ : 0 < K₀)
  (r : ReducedEquilibrium (Economy.stationary U F G D) K₀)
include hG hF hK₀

/-- Feasibility: `G k_{t+1} + p_t < ω(k_t)`. -/
lemma feasible (t : ℕ) : G * r.k (t + 1) + r.p t < wageFn F (r.k t) := by
  have hs := (r.saving t).1.2
  rw [r.s_eq hG t, r.w_eq hG hF hK₀ t] at hs
  exact hs

/-- No-arbitrage with `p_{t+1} ≥ 0`: `G d_{t+1} ≤ f'(k_{t+1}) p_t`. -/
lemma dividend_le (t : ℕ) :
    G * detD G D (t + 1) ≤ perWorker' F (r.k (t + 1)) * r.p t := by
  have hna := r.noArb t
  have hR := r.R_eq hG hF hK₀ (t + 1)
  have hRpos := r.R_pos (t + 1)
  have hP1 := r.P_nonneg (t + 1)
  simp only [Economy.stationary] at hna
  have hGt := pow_pos hG t
  -- `D_{t+1} ≤ R_{t+1} P_t`
  have h1 : D (t + 1) ≤ r.R (t + 1) * r.P t := by
    rw [hna, mul_div_cancel₀ _ hRpos.ne']
    linarith
  rw [← hR]
  simp only [detD, ReducedEquilibrium.p]
  rw [pow_succ, ← div_div, mul_div_assoc', mul_div_assoc']
  have e : G * D (t + 1) / G ^ t / G = D (t + 1) / G ^ t := by
    field_simp
  rw [e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 hGt.le

end ReducedEquilibrium

/-- **Capital collapse** (Assumptions 1-2 only). Suppose the wage satisfies
`ω(k) ≤ C k^α` on `(0, ε]` for some `α > 1/2`, and detrended dividends satisfy `d_t ≥ d̲ r^t`
with `d̲ > 0` and `0 < r < 1`. Then there is `κ > 0` such that, if `0 < k_0 ≤ κ`, detrended
capital `k_t = K_t / G^t` converges to `0` in every equilibrium. -/
theorem capital_collapse_equilibrium (hG : 0 < G) (hF : IsStationaryTech F G)
    (hU : IsUtility U) (hD : ∀ t, 0 ≤ D t) {α C ε dl r : ℝ} (hα : 1 / 2 < α) (hε : 0 < ε)
    (hω : ∀ k, 0 < k → k ≤ ε → wageFn F k ≤ C * k ^ α) (hdl : 0 < dl) (hr0 : 0 < r)
    (hr1 : r < 1) (hd : ∀ t, dl * r ^ t ≤ detD G D t) :
    ∃ κ > 0, ∀ {K₀ : ℝ} (e : Equilibrium (Economy.stationary U F G D) K₀), 0 < K₀ → K₀ ≤ κ →
      Tendsto (fun t => e.K t / G ^ t) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hcol⟩ :=
    capital_collapse_of_feasible hG hF.neo hF.strictAnti hα hε hω hdl hr0 hr1
  refine ⟨κ, hκ, fun {K₀} e hK₀ hK => ?_⟩
  set q := e.toReduced (Economy.stationary_standing hG hU hF.neo hD)
  have hk0 : q.k 0 ≤ κ := by
    simp only [ReducedEquilibrium.k, pow_zero, div_one]; rw [q.K_zero]; exact hK
  exact hcol hk0 (q.k_pos hG hF hK₀) (q.p_nonneg hG) hd
    (fun t => (q.feasible hG hF hK₀ t).le) (q.dividend_le hG hF hK₀)

/-- **Capital collapse when `ω(k)/k → 0`** (the remark after the capital-collapse theorem).
If `ω(k)/k → 0` as `k ↓ 0`, there is `κ > 0` such that, if `0 < k_0 ≤ κ`, detrended capital
converges to `0` in every equilibrium, whatever the dividends. Assumptions 1-2 only. -/
theorem capital_collapse_of_wage_ratio (hG : 0 < G) (hF : IsStationaryTech F G)
    (hU : IsUtility U) (hD : ∀ t, 0 ≤ D t)
    (hlim : Tendsto (fun k => wageFn F k / k) (𝓝[>] 0) (𝓝 0)) :
    ∃ κ > 0, ∀ {K₀ : ℝ} (e : Equilibrium (Economy.stationary U F G D) K₀), 0 < K₀ → K₀ ≤ κ →
      Tendsto (fun t => e.K t / G ^ t) atTop (𝓝 0) := by
  -- `ω(k)/k ≤ G/2` on `(0, u)`
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim (gt_mem_nhds (half_pos hG)))
  have hu0 : (0 : ℝ) < u := hu
  have hω : ∀ k, 0 < k → k ≤ u / 2 → wageFn F k ≤ G / 2 * k := by
    intro k hk hku
    have := hsub ⟨hk, by linarith⟩
    simp only [mem_preimage, mem_ofPred_eq] at this
    rw [div_lt_iff₀ hk] at this
    exact this.le
  refine ⟨u / 2, half_pos hu0, fun {K₀} e hK₀ hK => ?_⟩
  set q := e.toReduced (Economy.stationary_standing hG hU hF.neo hD)
  have hk := q.k_pos hG hF hK₀
  -- `k_t ≤ (1/2)^t k_0`
  have comp : ∀ t, q.k t ≤ (1 / 2) ^ t * K₀ := by
    intro t
    induction t with
    | zero => simp only [ReducedEquilibrium.k, pow_zero, div_one, one_mul]; rw [q.K_zero]
    | succ t ih =>
      have hkt : q.k t ≤ u / 2 := by
        have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have h1 := q.feasible hG hF hK₀ t
      have h2 := q.p_nonneg hG t
      have h3 := hω _ (hk t) hkt
      have h4 : G * q.k (t + 1) ≤ G * ((1 / 2) ^ (t + 1) * K₀) := by
        rw [pow_succ]; nlinarith
      exact le_of_mul_le_mul_left h4 hG
  have hlim' : Tendsto (fun t => (1 / 2 : ℝ) ^ t * K₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const K₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun t => (hk t).le) comp

end Tirole.JET
