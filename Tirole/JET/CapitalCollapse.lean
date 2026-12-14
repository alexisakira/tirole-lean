import Tirole.JET.BubbleNecessity

/-!
# Capital collapse

JET paper, the theorem on capital collapse: under conditions on the production function near
`k = 0` and on dividends, capital converges to zero in every equilibrium if initial capital is
small enough, regardless of preferences.

Hypotheses (as in the paper since 2026-12-14): the wage satisfies `ω(k) ≤ C k^α` on `(0, ε]`
for some `α > 1/2`, and detrended dividends satisfy `d_t ≥ d̲ r^t` with `d̲ > 0`, `0 < r < 1`.
An earlier draft assumed `ω(k)/k^α → ω₀ ∈ (0, ∞)` with `1/(1 + log r₂ / log r₁) < α ≤ 1` and
two-sided dividend bounds; that version is `capital_collapse_of_limit`.

The proof compares capital with the geometric sequence `x_t = c ρ^t`. The key estimate
`k f'(k) ≤ M k^{1/2}` near `0` is proved from concavity: `k f'(k) ≤ k f'(2k) + ω(2k)`.
The proof follows the paper.

Main results:
* `perWorker'_le_of_wage_bound`: `k f'(k) ≤ M k^{1/2}` near `0`.
* `capital_collapse_of_feasible`: the core: collapse along any path that satisfies feasibility
  and no-arbitrage (no assumption on preferences).
* `capital_collapse`: the theorem, for the equilibrium system. The version for equilibria
  under Assumptions 1-2 only is in `CapitalCollapseGeneral.lean`.
* `capital_collapse_of_limit`: the earlier, weaker form of the theorem.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

section Bound

variable (hF : IsNeoclassical F) (hanti : StrictAntiOn (perWorker' F) (Ioi 0))
include hF hanti

/-- The wage `ω(k) = f(k) - k f'(k)` is increasing. -/
lemma wageFn_mono_of {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') : wageFn F k ≤ wageFn F k' := by
  have hk' : 0 < k' := hk.trans_le hkk
  have h1 := hF.perWorker_le hk' hk.le
  have h2 := hanti.antitoneOn hk hk' hkk
  simp only [wageFn]
  nlinarith

omit hanti in
/-- Concavity gives `k f'(k) ≤ k f'(2k) + ω(2k)`. -/
lemma mul_perWorker'_le_double {k : ℝ} (hk : 0 < k) :
    k * perWorker' F k ≤ k * perWorker' F (2 * k) + wageFn F (2 * k) := by
  have h2k : 0 < 2 * k := by linarith
  have h1 := hF.perWorker_le h2k hk.le
  have h2 := hF.wageFn_pos hk
  simp only [wageFn] at h2 ⊢
  nlinarith

/-- **Bound on the marginal product near zero.** If `ω(k) ≤ C k^α` on `(0, ε]` with
`α > 1/2`, then `k f'(k) ≤ M k^{1/2}` on `(0, ε]` for some `M > 0`. -/
theorem perWorker'_le_of_wage_bound {α C ε : ℝ} (hα : 1 / 2 < α) (hε : 0 < ε)
    (hω : ∀ k, 0 < k → k ≤ ε → wageFn F k ≤ C * k ^ α) :
    ∃ M, 0 < M ∧ ∀ k, 0 < k → k ≤ ε → k * perWorker' F k ≤ M * k ^ ((1 : ℝ) / 2) := by
  set h : ℝ := 1 / 2 with hh
  set a := α - h with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  set q : ℝ := (2 : ℝ) ^ h with hq_def
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hqq : q * q = 2 := by
    rw [hq_def, ← Real.rpow_add (by norm_num)]; norm_num
  have hC : 0 < C := by
    have h1 := hω ε hε le_rfl
    have h2 := hF.wageFn_pos hε
    have h3 := Real.rpow_pos_of_pos hε α
    by_contra hC; push Not at hC
    nlinarith
  have hε2 : 0 < ε / 2 := half_pos hε
  set A := ε ^ h * perWorker' F (ε / 2) with hA_def
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hε h) (hF.perWorker'_pos hε2)
  set B := 2 * C * ε ^ a / (q - 1) with hB_def
  set M := max A B with hM_def
  have hM : 0 < M := lt_max_of_lt_left hA
  have hMB : 2 * C * ε ^ a ≤ M * (q - 1) := by
    have := le_max_right A B
    rw [hB_def, div_le_iff₀ (by linarith)] at this
    exact this
  -- base case: `k ∈ (ε/2, ε]`
  have base : ∀ k, ε / 2 < k → k ≤ ε → k * perWorker' F k ≤ M * k ^ h := by
    intro k hk1 hk2
    have hk : 0 < k := hε2.trans hk1
    have hf := hanti.antitoneOn hε2 hk hk1.le
    have hkk : k = k ^ h * k ^ h := by
      rw [← Real.rpow_add hk]; norm_num
    have hkh : k ^ h ≤ ε ^ h := Real.rpow_le_rpow hk.le hk2 (by norm_num)
    have hkh0 := Real.rpow_pos_of_pos hk h
    have hfp := hF.perWorker'_pos hk
    calc k * perWorker' F k ≤ k * perWorker' F (ε / 2) := mul_le_mul_of_nonneg_left hf hk.le
      _ = k ^ h * (k ^ h * perWorker' F (ε / 2)) := by
          conv_lhs => rw [hkk]
          ring
      _ ≤ k ^ h * A := by
          apply mul_le_mul_of_nonneg_left _ hkh0.le
          exact mul_le_mul_of_nonneg_right hkh (hF.perWorker'_pos hε2).le
      _ ≤ M * k ^ h := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left A B) hkh0.le
  -- induction over dyadic scales
  have step : ∀ m : ℕ, ∀ k, ε / 2 ^ (m + 1) < k → k ≤ ε → k * perWorker' F k ≤ M * k ^ h := by
    intro m
    induction m with
    | zero => intro k hk1 hk2; exact base k (by simpa using hk1) hk2
    | succ m ih =>
      intro k hk1 hk2
      by_cases hbig : ε / 2 < k
      · exact base k hbig hk2
      push Not at hbig
      have hpow : (0 : ℝ) < 2 ^ (m + 1) := by positivity
      have hk : 0 < k := lt_of_le_of_lt (by positivity) hk1
      have h2k1 : ε / 2 ^ (m + 1) < 2 * k := by
        rw [pow_succ] at hk1
        rw [div_lt_iff₀ hpow]
        rw [div_lt_iff₀ (by positivity)] at hk1
        linarith
      have ih2 := ih (2 * k) h2k1 (by linarith)
      have hconc := mul_perWorker'_le_double hF hk
      have hω2 := hω (2 * k) (by linarith) (by linarith)
      -- `(2k)^h = q k^h` and `(2k)^α ≤ ε^a q k^h`
      have h2kh : (2 * k) ^ h = q * k ^ h := Real.mul_rpow (by norm_num) hk.le
      have h2kα : (2 * k) ^ α ≤ ε ^ a * (q * k ^ h) := by
        have : (2 * k) ^ α = (2 * k) ^ a * (2 * k) ^ h := by
          rw [← Real.rpow_add (by linarith)]; congr 1; rw [ha_def]; ring
        rw [this, h2kh]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) ha.le)
          (by positivity)
      have hkh0 := Real.rpow_pos_of_pos hk h
      have hεa := Real.rpow_pos_of_pos hε a
      -- combine
      have e1 : k * perWorker' F (2 * k) ≤ M * q * k ^ h / 2 := by
        have : 2 * k * perWorker' F (2 * k) ≤ M * (q * k ^ h) := h2kh ▸ ih2
        nlinarith
      have e2 : wageFn F (2 * k) ≤ C * (ε ^ a * (q * k ^ h)) :=
        hω2.trans (mul_le_mul_of_nonneg_left h2kα hC.le)
      have e3 : q * (C * ε ^ a) ≤ M * (q * (q - 1)) / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hMB (by linarith : (0 : ℝ) ≤ q)]
      have e4 : M * q / 2 + q * (C * ε ^ a) ≤ M := by
        have : M * (q * (q - 1)) / 2 = M - M * q / 2 := by
          have : q * (q - 1) = 2 - q := by nlinarith [hqq]
          rw [this]; ring
        linarith
      calc k * perWorker' F k ≤ k * perWorker' F (2 * k) + wageFn F (2 * k) := hconc
        _ ≤ M * q * k ^ h / 2 + C * (ε ^ a * (q * k ^ h)) := add_le_add e1 e2
        _ = (M * q / 2 + q * (C * ε ^ a)) * k ^ h := by ring
        _ ≤ M * k ^ h := mul_le_mul_of_nonneg_right e4 hkh0.le
  refine ⟨M, hM, fun k hk hkε => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε / k) (by norm_num : (1 : ℝ) < 2)
  refine step n k ?_ hkε
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hk] at hn
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  nlinarith

omit hanti in
/-- **Geometric comparison sequence.** Under the bound `k f'(k) ≤ M k^{1/2}` and
`ω(k) ≤ C k^α` on `(0, ε]` with `α > 1/2`, there are `0 < c ≤ ε` and `ρ ∈ (0, 1)` such that
`x_t = c ρ^t` satisfies `f'(x_{t+1}) ω(x_t) ≤ G d̲ r^{t+1}` for all `t`. -/
theorem exists_geometric_bound (hG : 0 < G) {α C ε M dl r : ℝ} (hα : 1 / 2 < α) (hε : 0 < ε)
    (hM : 0 < M) (hC : 0 < C)
    (hf : ∀ k, 0 < k → k ≤ ε → k * perWorker' F k ≤ M * k ^ ((1 : ℝ) / 2))
    (hω : ∀ k, 0 < k → k ≤ ε → wageFn F k ≤ C * k ^ α) (hdl : 0 < dl) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ c ρ, 0 < c ∧ c ≤ ε ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ t : ℕ, perWorker' F (c * ρ ^ (t + 1)) * wageFn F (c * ρ ^ t) ≤ G * (dl * r ^ (t + 1)) := by
  set h : ℝ := 1 / 2 with hh
  set a := α - h with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  set ρ := r ^ (1 / a) with hρ_def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
  have hρa : ρ ^ a = r := by
    rw [hρ_def, ← Real.rpow_mul hr0.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hρh := Real.rpow_pos_of_pos hρ0 h
  set K := G * dl * r * ρ / (M * C * ρ ^ h) with hK_def
  have hK : 0 < K := by positivity
  set c := min ε (K ^ (1 / a)) with hc_def
  have hc0 : 0 < c := lt_min hε (Real.rpow_pos_of_pos hK _)
  have hcε : c ≤ ε := min_le_left _ _
  have hca : c ^ a ≤ K := by
    have h1 : c ^ a ≤ (K ^ (1 / a)) ^ a := Real.rpow_le_rpow hc0.le (min_le_right _ _) ha.le
    rwa [← Real.rpow_mul hK.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one] at h1
  have hcaK : M * C * ρ ^ h * c ^ a ≤ G * dl * r * ρ := by
    have := mul_le_mul_of_nonneg_left hca (by positivity : (0 : ℝ) ≤ M * C * ρ ^ h)
    rwa [hK_def, mul_div_cancel₀ _ (by positivity)] at this
  refine ⟨c, ρ, hc0, hcε, hρ0, hρ1, fun t => ?_⟩
  set y := c * ρ ^ t with hy_def
  have hy0 : 0 < y := by positivity
  have hyε : y ≤ ε := by
    have : ρ ^ t ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    calc y ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0.le
      _ ≤ ε := by rw [mul_one]; exact hcε
  have hz : c * ρ ^ (t + 1) = ρ * y := by rw [hy_def, pow_succ]; ring
  rw [hz]
  have hz0 : 0 < ρ * y := mul_pos hρ0 hy0
  have hzε : ρ * y ≤ ε := by nlinarith
  have hfz := hf (ρ * y) hz0 hzε
  have hωy := hω y hy0 hyε
  have hyh0 := Real.rpow_pos_of_pos hy0 h
  -- exponent identities
  have e1 : (ρ * y) ^ h = ρ ^ h * y ^ h := Real.mul_rpow hρ0.le hy0.le
  have e2 : y ^ α = y ^ a * y ^ h := by
    rw [← Real.rpow_add hy0]; congr 1; rw [ha_def]; ring
  have e3 : y = y ^ h * y ^ h := by rw [← Real.rpow_add hy0]; norm_num
  have e4 : y ^ a = c ^ a * r ^ t := by
    rw [hy_def, Real.mul_rpow hc0.le (by positivity), ← Real.rpow_pow_comm hρ0.le, hρa]
  have hya0 := Real.rpow_pos_of_pos hy0 a
  have hfp := hF.perWorker'_pos hz0
  have hωp := hF.wageFn_pos hy0
  -- multiply the goal by `ρ y > 0`
  refine le_of_mul_le_mul_right ?_ hz0
  calc perWorker' F (ρ * y) * wageFn F y * (ρ * y)
      = (ρ * y * perWorker' F (ρ * y)) * wageFn F y := by ring
    _ ≤ (M * (ρ * y) ^ h) * (C * y ^ α) :=
        mul_le_mul hfz hωy hωp.le (by positivity)
    _ = M * C * ρ ^ h * y ^ a * (y ^ h * y ^ h) := by rw [e1, e2]; ring
    _ = M * C * ρ ^ h * c ^ a * r ^ t * y := by rw [← e3, e4]; ring
    _ ≤ G * dl * r * ρ * r ^ t * y := by
        apply mul_le_mul_of_nonneg_right _ hy0.le
        exact mul_le_mul_of_nonneg_right hcaK (by positivity)
    _ = G * (dl * r ^ (t + 1)) * (ρ * y) := by ring

end Bound

/-- **Capital collapse along feasible paths.** This is the core of the proof. Suppose the
wage satisfies `ω(k) ≤ C k^α` on `(0, ε]` for some `α > 1/2`. Then there is `κ > 0` such
that `k_t → 0` for every positive sequence `k_t` with `k_0 ≤ κ` that satisfies, together with
some `p_t ≥ 0` and `d_t ≥ d̲ r^t`, feasibility `G k_{t+1} + p_t ≤ ω(k_t)` and the consequence
`G d_{t+1} ≤ f'(k_{t+1}) p_t` of no-arbitrage. No assumption on preferences is used. -/
theorem capital_collapse_of_feasible (hG : 0 < G) (hF : IsNeoclassical F)
    (hanti : StrictAntiOn (perWorker' F) (Ioi 0)) {α C ε dl r : ℝ} (hα : 1 / 2 < α)
    (hε : 0 < ε) (hω : ∀ k, 0 < k → k ≤ ε → wageFn F k ≤ C * k ^ α) (hdl : 0 < dl)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ κ > 0, ∀ {k p d : ℕ → ℝ}, k 0 ≤ κ → (∀ t, 0 < k t) → (∀ t, 0 ≤ p t) →
      (∀ t, dl * r ^ t ≤ d t) → (∀ t, G * k (t + 1) + p t ≤ wageFn F (k t)) →
      (∀ t, G * d (t + 1) ≤ perWorker' F (k (t + 1)) * p t) → Tendsto k atTop (𝓝 0) := by
  have hC : 0 < C := by
    have h1 := hω ε hε le_rfl
    have h2 := hF.wageFn_pos hε
    have h3 := Real.rpow_pos_of_pos hε α
    by_contra hC; push Not at hC
    nlinarith
  obtain ⟨M, hM, hf⟩ := perWorker'_le_of_wage_bound hF hanti hα hε hω
  obtain ⟨c, ρ, hc0, -, hρ0, hρ1, hx⟩ :=
    exists_geometric_bound hF hG hα hε hM hC hf hω hdl hr0 hr1
  refine ⟨c, hc0, fun {k p d} hK hk hp hd feas noarb => ?_⟩
  -- comparison: `k_t ≤ c ρ^t`
  have comp : ∀ t, k t ≤ c * ρ ^ t := by
    intro t
    induction t with
    | zero => simpa using hK
    | succ t ih =>
      by_contra hlt
      push Not at hlt
      have hx0 : 0 < c * ρ ^ (t + 1) := by positivity
      have hR := hanti hx0 (hk (t + 1)) hlt
      have hw := wageFn_mono_of hF hanti (hk t) ih
      have hwx := hF.wageFn_pos (by positivity : (0 : ℝ) < c * ρ ^ t)
      have hpw : p t ≤ wageFn F (k t) := by
        have := feas t; have := hk (t + 1); nlinarith
      have hRk := hF.perWorker'_pos (hk (t + 1))
      have e1 : G * (dl * r ^ (t + 1)) ≤ G * d (t + 1) :=
        mul_le_mul_of_nonneg_left (hd (t + 1)) hG.le
      have e2 : perWorker' F (k (t + 1)) * p t ≤ perWorker' F (k (t + 1)) * wageFn F (c * ρ ^ t) :=
        mul_le_mul_of_nonneg_left (hpw.trans hw) hRk.le
      have e3 : perWorker' F (k (t + 1)) * wageFn F (c * ρ ^ t) <
          perWorker' F (c * ρ ^ (t + 1)) * wageFn F (c * ρ ^ t) :=
        mul_lt_mul_of_pos_right hR hwx
      linarith [noarb t, hx t]
  have hlim : Tendsto (fun t => c * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun t => (hk t).le) comp

/-- **Capital collapse**, for the equilibrium system (Assumptions 1-3). Suppose the
wage satisfies `ω(k) ≤ C k^α` on `(0, ε]` for some `α > 1/2`, and detrended dividends satisfy
`d_t ≥ d̲ r^t` with `d̲ > 0` and `0 < r < 1`. Then there is `κ > 0` such that `k_t → 0` in every
equilibrium with `k_0 ≤ κ`. The version with Assumptions 1-2 only is
`capital_collapse_equilibrium`. -/
theorem capital_collapse (hc : SystemContext U F G s) {α C ε dl r : ℝ} (hα : 1 / 2 < α)
    (hε : 0 < ε) (hω : ∀ k, 0 < k → k ≤ ε → wageFn F k ≤ C * k ^ α) (hdl : 0 < dl)
    (hr0 : 0 < r) (hr1 : r < 1) (hd : ∀ t, dl * r ^ t ≤ detD G D t) :
    ∃ κ > 0, ∀ {K₀ : ℝ} {k p : ℕ → ℝ}, K₀ ≤ κ → IsSystemPath F G s D K₀ k p →
      Tendsto k atTop (𝓝 0) := by
  have hG := hc.hG
  have hF := hc.tech.neo
  obtain ⟨κ, hκ, hcol⟩ :=
    capital_collapse_of_feasible hG hF hc.tech.strictAnti hα hε hω hdl hr0 hr1
  refine ⟨κ, hκ, fun {K₀ k p} hK h => ?_⟩
  -- feasibility: `G k_{t+1} + p_t < ω(k_t)`
  have feas : ∀ t, G * k (t + 1) + p t ≤ wageFn F (k t) := by
    intro t
    have hr := hc.resid_g (h.mem t)
    rw [← h.k_succ t] at hr
    simp only [gResid] at hr
    have := hc.s_lt (hF.wageFn_pos (h.k_pos t)) (hF.perWorker'_pos (h.k_pos (t + 1)))
    linarith
  -- no-arbitrage with `p_{t+1} ≥ 0`: `G d_{t+1} ≤ f'(k_{t+1}) p_t`
  have noarb : ∀ t, G * detD G D (t + 1) ≤ perWorker' F (k (t + 1)) * p t := by
    intro t
    have h1 := h.p_nonneg (t + 1)
    rw [h.p_succ t] at h1
    simp only [detD]
    have h2 : D (t + 1) / G ^ (t + 1) ≤ perWorker' F (k (t + 1)) * p t / G := by linarith
    rw [le_div_iff₀ hG] at h2
    linarith
  exact hcol (by rw [h.k_zero]; exact hK) h.k_pos h.p_nonneg hd feas noarb

/-- **Capital collapse**, earlier form of the theorem. Suppose Assumptions 1-4 hold,
`d̲ r₁^t ≤ d_t ≤ d̄ r₂^t` with `0 < d̲` and `0 < r₁ ≤ r₂ < 1`, and `ω(k)/k^α → ω₀ ∈ (0, ∞)` as
`k → 0` for some `1/(1 + log r₂ / log r₁) < α ≤ 1`. Then there is `κ_c > 0` such that
`k_t → 0` in every equilibrium with `k_0 < κ_c`. -/
theorem capital_collapse_of_limit (hc : SystemContext U F G s) {α ω₀ dl du r₁ r₂ : ℝ}
    (hdl : 0 < dl) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hd : ∀ t, dl * r₁ ^ t ≤ detD G D t ∧ detD G D t ≤ du * r₂ ^ t)
    (hω₀ : 0 < ω₀) (hlim : Tendsto (fun k => wageFn F k / k ^ α) (𝓝[>] 0) (𝓝 ω₀))
    (hα : 1 / (1 + Real.log r₂ / Real.log r₁) < α) :
    ∃ κ > 0, ∀ {K₀ : ℝ} {k p : ℕ → ℝ}, K₀ < κ → IsSystemPath F G s D K₀ k p →
      Tendsto k atTop (𝓝 0) := by
  -- `α > 1/2`
  have hα' : 1 / 2 < α := by
    have hl1 : Real.log r₁ < 0 := Real.log_neg hr₁ (hr₁₂.trans_lt hr₂)
    have hl2 : Real.log r₂ < 0 := Real.log_neg (hr₁.trans_le hr₁₂) hr₂
    have hl12 : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr₁ hr₁₂
    have hL1 : Real.log r₂ / Real.log r₁ ≤ 1 := (div_le_one_of_neg hl1).2 hl12
    have hL0 : 0 < Real.log r₂ / Real.log r₁ := div_pos_of_neg_of_neg hl2 hl1
    have : 1 / 2 ≤ 1 / (1 + Real.log r₂ / Real.log r₁) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  -- `ω(k) ≤ 2 ω₀ k^α` near `0`
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim (gt_mem_nhds (by linarith : ω₀ < 2 * ω₀)))
  have hu0 : (0 : ℝ) < u := hu
  have hω : ∀ k, 0 < k → k ≤ u / 2 → wageFn F k ≤ 2 * ω₀ * k ^ α := by
    intro k hk hku
    have := hsub ⟨hk, by linarith⟩
    simp only [mem_preimage, mem_ofPred_eq] at this
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hk α)] at this
    exact this.le
  obtain ⟨κ, hκ, hcol⟩ := capital_collapse hc hα' (half_pos hu0) hω hdl hr₁ (hr₁₂.trans_lt hr₂)
    fun t => (hd t).1
  exact ⟨κ, hκ, fun hK h => hcol hK.le h⟩

end Tirole.JET
