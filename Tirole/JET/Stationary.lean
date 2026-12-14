import Tirole.JET.Production
import Tirole.JET.ReducedSystem

/-!
# The stationary economy and bounds on detrended capital and the asset price

JET paper, section "Equilibrium system".

* Stationarity: `U_t = U`, `F_t = F`, and `N_t = G^t` with `G > 0` (so `N_{-1} = 1/G`).
* Technology (`IsStationaryTech`): `F` is neoclassical and `f(k) = F(k, 1)` satisfies
  `f'(0) = ∞`, `f'(∞) < G`, and `f'` is strictly decreasing (as in the paper, revised
  2026-12-13). We state `f'(∞) < G` as "`f'(k₁) < G` for some `k₁ > 0`". Since `f'` is
  decreasing, the two are equivalent.

Main result (`ReducedEquilibrium.bounds`, the "interior and bounded" lemma of the paper):
in equilibrium, `k_t > 0`, `R_t = f'(k_t)`, `w_t = f(k_t) - k_t f'(k_t) > 0`,
`G k_{t+1} + p_t < f(k_t)` (so `k_{t+1} ≤ f(k_t)/G` and `p_t ≤ f(k_t)`), and `k_t` is
bounded. Here `k_t = K_t/N_t` and `p_t = P_t/N_t`.
-/

open Set Filter Topology

namespace Tirole.JET

/-- The stationary economy with utility `U`, technology `F`, population growth `G`, and
dividends `D`. -/
noncomputable def Economy.stationary (U F : ℝ → ℝ → ℝ) (G : ℝ) (D : ℕ → ℝ) : Economy where
  Ninit := G⁻¹
  N := fun t => G ^ t
  U := fun _ => U
  F := fun _ => F
  D := D

/-- Per-worker output `f(k) = F(k, 1)`. -/
def perWorker (F : ℝ → ℝ → ℝ) (k : ℝ) : ℝ := F k 1

/-- Its derivative `f'(k) = F_K(k, 1)`. -/
noncomputable def perWorker' (F : ℝ → ℝ → ℝ) (k : ℝ) : ℝ := partialK F k 1

/-- The wage function `ω(k) = f(k) - k f'(k)`. -/
noncomputable def wageFn (F : ℝ → ℝ → ℝ) (k : ℝ) : ℝ := perWorker F k - k * perWorker' F k

/-- The technology assumption of the stationary economy. -/
structure IsStationaryTech (F : ℝ → ℝ → ℝ) (G : ℝ) : Prop where
  neo : IsNeoclassical F
  /-- `f'(0) = ∞`. -/
  inada : Tendsto (perWorker' F) (𝓝[>] 0) atTop
  /-- `f'(∞) < G`. -/
  lt_G : ∃ k₁, 0 < k₁ ∧ perWorker' F k₁ < G
  /-- `f'' < 0`. -/
  strictAnti : StrictAntiOn (perWorker' F) (Ioi 0)

lemma Economy.stationary_standing {U F : ℝ → ℝ → ℝ} {G : ℝ} {D : ℕ → ℝ} (hG : 0 < G)
    (hU : IsUtility U) (hF : IsNeoclassical F) (hD : ∀ t, 0 ≤ D t) :
    (Economy.stationary U F G D).Standing where
  Ninit_pos := inv_pos.2 hG
  N_pos := fun t => pow_pos hG t
  utility := fun _ => hU
  production := fun _ => hF
  D_nonneg := hD

section Tech

variable {F : ℝ → ℝ → ℝ} {G : ℝ}

lemma IsNeoclassical.partialK_eq_perWorker' (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : partialK F K L = perWorker' F (K / L) := by
  have := hF.partialK_smul (a := L) (K := K / L) (L := 1) hL (div_pos hK hL) one_pos
  rw [mul_div_cancel₀ K hL.ne', mul_one] at this
  exact this

lemma IsNeoclassical.eq_mul_perWorker (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 ≤ K)
    (hL : 0 < L) : F K L = L * perWorker F (K / L) := by
  have := hF.homogeneous L (K / L) 1 hL.le (div_nonneg hK hL.le) zero_le_one
  rw [mul_div_cancel₀ K hL.ne', mul_one] at this
  exact this

lemma IsNeoclassical.partialL_eq_wageFn (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : partialL F K L = wageFn F (K / L) := by
  have he := hF.euler hK hL
  rw [hF.eq_mul_perWorker hK.le hL, hF.partialK_eq_perWorker' hK hL] at he
  simp only [wageFn]
  field_simp
  linarith

lemma IsNeoclassical.perWorker'_pos (hF : IsNeoclassical F) {k : ℝ} (hk : 0 < k) :
    0 < perWorker' F k := hF.partialK_pos k 1 hk one_pos

lemma IsNeoclassical.wageFn_pos (hF : IsNeoclassical F) {k : ℝ} (hk : 0 < k) :
    0 < wageFn F k := by
  have := hF.partialL_eq_wageFn hk one_pos
  rw [div_one] at this
  rw [← this]; exact hF.partialL_pos k 1 hk one_pos

lemma IsNeoclassical.wageFn_le (hF : IsNeoclassical F) {k : ℝ} (hk : 0 < k) :
    wageFn F k ≤ perWorker F k := by
  have := hF.perWorker'_pos hk
  simp only [wageFn]; nlinarith

/-- Concavity of `f`: `f(k) ≤ f(k₁) + f'(k₁)(k - k₁)`. -/
lemma IsNeoclassical.perWorker_le (hF : IsNeoclassical F) {k₁ k : ℝ} (hk₁ : 0 < k₁)
    (hk : 0 ≤ k) : perWorker F k ≤ perWorker F k₁ + perWorker' F k₁ * (k - k₁) :=
  hF.le_add_partialK hk₁ one_pos hk

end Tech

/-! ## Bounds in equilibrium -/

section Bounds

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

namespace ReducedEquilibrium

/-- Detrended capital `k_t = K_t / G^t`. -/
noncomputable def k (r : ReducedEquilibrium (Economy.stationary U F G D) K₀) (t : ℕ) : ℝ :=
  r.K t / G ^ t

/-- Detrended asset price `p_t = P_t / G^t`. -/
noncomputable def p (r : ReducedEquilibrium (Economy.stationary U F G D) K₀) (t : ℕ) : ℝ :=
  r.P t / G ^ t

variable (hG : 0 < G) (hF : IsStationaryTech F G) (hK₀ : 0 < K₀)
  (r : ReducedEquilibrium (Economy.stationary U F G D) K₀)

include hG hF hK₀ in
/-- Capital is positive at every date. -/
theorem K_pos (t : ℕ) : 0 < r.K t := by
  cases t with
  | zero => rw [r.K_zero]; exact hK₀
  | succ t =>
    rcases (r.K_nonneg (t + 1)).lt_or_eq with h | h
    · exact h
    exfalso
    set L := G ^ (t + 1) with hLdef
    have hL : 0 < L := pow_pos hG _
    obtain ⟨_, _, hmax⟩ := r.profitMax (t + 1)
    simp only [Economy.stationary] at hmax
    rw [← h] at hmax
    set R := r.R (t + 1)
    -- `f'(k) > R` for some small `k > 0`.
    obtain ⟨k, hkR, hk⟩ :=
      ((hF.inada.eventually (eventually_gt_atTop R)).and self_mem_nhdsWithin).exists
    have hk : 0 < k := hk
    have hK' : 0 < k * L := mul_pos hk hL
    have h1 := hmax (k * L) L hK'.le hL.le
    have h2 := hF.neo.le_add_partialK hK' hL (le_refl (0 : ℝ))
    rw [hF.neo.partialK_eq_perWorker' hK' hL, mul_div_cancel_right₀ k hL.ne'] at h2
    simp only [profit] at h1
    nlinarith

include hG in
lemma K_eq (t : ℕ) : r.K t = G ^ t * r.k t := by
  simp only [k]; field_simp [(pow_pos hG t).ne']

include hG hF hK₀ in
lemma k_pos (t : ℕ) : 0 < r.k t := div_pos (r.K_pos hG hF hK₀ t) (pow_pos hG t)

include hG hF hK₀ in
/-- `R_t = f'(k_t)`. -/
theorem R_eq (t : ℕ) : r.R t = perWorker' F (r.k t) := by
  have h := r.profitMax t
  simp only [Economy.stationary] at h
  have hK := r.K_pos hG hF hK₀ t
  rw [(hF.neo.foc hK (pow_pos hG t) h).1, hF.neo.partialK_eq_perWorker' hK (pow_pos hG t)]
  rfl

include hG hF hK₀ in
/-- `w_t = f(k_t) - k_t f'(k_t)`. -/
theorem w_eq (t : ℕ) : r.w t = wageFn F (r.k t) := by
  have h := r.profitMax t
  simp only [Economy.stationary] at h
  have hK := r.K_pos hG hF hK₀ t
  rw [(hF.neo.foc hK (pow_pos hG t) h).2, hF.neo.partialL_eq_wageFn hK (pow_pos hG t)]
  rfl

include hG in
/-- Detrended saving market clearing: `s_t = G k_{t+1} + p_t`. -/
lemma s_eq (t : ℕ) : r.s t = G * r.k (t + 1) + r.p t := by
  have h := r.clear t
  simp only [Economy.stationary] at h
  have hGt := pow_pos hG t
  simp only [k, p]
  rw [pow_succ]
  field_simp
  linarith

include hG hF hK₀ in
/-- `G k_{t+1} + p_t < w_t ≤ f(k_t)`. -/
theorem budget_lt (t : ℕ) : G * r.k (t + 1) + r.p t < perWorker F (r.k t) := by
  have hs := (r.saving t).1.2
  rw [r.s_eq hG t, r.w_eq hG hF hK₀ t] at hs
  exact hs.trans_le (hF.neo.wageFn_le (r.k_pos hG hF hK₀ t))

include hG in
lemma p_nonneg (t : ℕ) : 0 ≤ r.p t := div_nonneg (r.P_nonneg t) (pow_pos hG t).le

include hG hF hK₀ in
/-- `k_{t+1} ≤ f(k_t) / G`. -/
theorem k_succ_le (t : ℕ) : r.k (t + 1) ≤ perWorker F (r.k t) / G := by
  rw [le_div_iff₀ hG]
  have := r.budget_lt hG hF hK₀ t
  have := r.p_nonneg hG t
  linarith

include hG hF hK₀ in
/-- `p_t ≤ f(k_t)`. -/
theorem p_le (t : ℕ) : r.p t ≤ perWorker F (r.k t) := by
  have := r.budget_lt hG hF hK₀ t
  have := r.k_pos hG hF hK₀ (t + 1)
  nlinarith

include hG hF hK₀ in
/-- Detrended capital is bounded. -/
theorem k_bdd : ∃ M, ∀ t, r.k t ≤ M := by
  obtain ⟨k₁, hk₁, hlt⟩ := hF.lt_G
  set a := perWorker' F k₁ with ha
  have ha0 : 0 < a := hF.neo.perWorker'_pos hk₁
  set b := max (perWorker F k₁ - a * k₁) 0 with hb
  set M := max (r.k 0) (b / (G - a)) with hM
  have hGa : 0 < G - a := by linarith
  refine ⟨M, fun t => ?_⟩
  induction t with
  | zero => exact le_max_left _ _
  | succ t ih =>
    have h1 := r.k_succ_le hG hF hK₀ t
    have h2 := hF.neo.perWorker_le hk₁ (r.k_pos hG hF hK₀ t).le
    have hbM : b ≤ (G - a) * M := by
      have := le_max_right (r.k 0) (b / (G - a))
      rw [div_le_iff₀ hGa] at this; linarith
    have h3 : perWorker F (r.k t) ≤ a * r.k t + b := by
      have := le_max_left (perWorker F k₁ - a * k₁) 0; nlinarith
    rw [le_div_iff₀ hG] at h1
    have : G * r.k (t + 1) ≤ G * M := by nlinarith
    exact le_of_mul_le_mul_left this hG

end ReducedEquilibrium

end Bounds

end Tirole.JET
