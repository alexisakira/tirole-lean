import Tirole.JET.EquilibriumSet
import Tirole.JET.Diamond
import Tirole.JET.BubbleImpossibility

/-!
# Long-run behavior of equilibria

JET paper, the proposition on the long-run behavior of equilibrium, its supporting lemmas in
the appendix, and the corollary on the uniqueness of the asymptotically bubbly equilibrium.

Notation along a path `(k_t, p_t)`: `R_t = f'(k_t)` (`pathR`), detrended dividends
`d_t = D_t / G^t` (`detD`), the detrended fundamental value `v_t = V_t / G^t` (`pathV`) and the
detrended bubble `b_t = p_t - v_t` (`pathB`). Assumption 4 of the paper is
`Summable (detD G D)`.

"Asymptotically bubbly" means `liminf b_t > 0`. Since `b_t` is bounded, we state it as: there
is `ε > 0` with `b_t ≥ ε` for all large `t` (`IsAsymptoticallyBubbly`). In the conclusions we
prove the stronger statements `b_t → 0` (asymptotically bubbleless) and `b_t → p > 0`.

The condition `R ≥ G_d` is stated without `limsup` as: `D_t ≤ c^t` for all large `t`, for every
`c > R`.

Main results:
* `IsSystemPath.k_converges`: if `p_t → 0`, then `k_t → k ∈ {0} ∪ 𝒦*` (appendix lemma).
* `IsSystemPath.outcome_of_antitone`, `outcome_of_fall_le`, `outcome_of_fall_gt`: the three
  appendix lemmas (`R_t` increasing; `R_t` falls to `≤ G`; `R_t` falls but stays `> G`).
* `IsSystemPath.longRun`: the proposition on long-run behavior (`LongRunOutcome`).
* `IsSystemPath.asymptoticallyBubbly_unique`: the corollary on the uniqueness of the
  asymptotically bubbly equilibrium; it has `p_0 = max 𝒫₀`.
-/

open Set Filter Topology Finset

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- Detrended dividends `d_t = D_t / G^t`. -/
noncomputable def detD (G : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℝ := D t / G ^ t

/-- The detrended fundamental value `v_t = V_t / G^t`. -/
noncomputable def pathV (F : ℝ → ℝ → ℝ) (G : ℝ) (D : ℕ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  fundValue (pathR F k) D t / G ^ t

/-- The detrended bubble `b_t = p_t - v_t`. -/
noncomputable def pathB (F : ℝ → ℝ → ℝ) (G : ℝ) (D : ℕ → ℝ) (k p : ℕ → ℝ) (t : ℕ) : ℝ :=
  p t - pathV F G D k t

/-- Asymptotically bubbly: `b_t ≥ ε` for all large `t`, for some `ε > 0`
(equivalently `liminf b_t > 0`). -/
def IsAsymptoticallyBubbly (F : ℝ → ℝ → ℝ) (G : ℝ) (D : ℕ → ℝ) (k p : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ pathB F G D k p t

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc

lemma pathB_eq (t : ℕ) :
    pathB F G D k p t = (pathP G p t - fundValue (pathR F k) D t) / G ^ t := by
  have := pow_pos hc.hG t
  simp only [pathB, pathV, pathP]
  field_simp

include hD

lemma pathV_nonneg (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : 0 ≤ pathV F G D k t :=
  div_nonneg (fundValue_nonneg (pathR_pos hc h) hD t) (pow_pos hc.hG t).le

lemma pathB_nonneg (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : 0 ≤ pathB F G D k p t := by
  rw [pathB_eq hc]
  exact div_nonneg (sub_nonneg.2 (fundValue_le (pathR_pos hc h) hD (noArbitrage hc h)
    (pathP_nonneg hc h) t)) (pow_pos hc.hG t).le

lemma pathB_le (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : pathB F G D k p t ≤ p t := by
  have := pathV_nonneg hc hD h t
  simp only [pathB]; linarith

/-- The detrended bubble grows at rate `R_{t+1} / G`. -/
lemma pathB_succ (h : IsSystemPath F G s D K₀ k p) (t : ℕ) :
    pathB F G D k p (t + 1) = pathR F k (t + 1) / G * pathB F G D k p t := by
  have hR := pathR_pos hc h
  have hs := summable_pvTerm hR hD (noArbitrage hc h) (pathP_nonneg hc h)
  have e1 := fundValue_succ hR t (hs t) (hs (t + 1))
  have e2 := noArbitrage hc h t
  have hG := hc.hG
  have hRt := hR (t + 1)
  rw [eq_div_iff hRt.ne'] at e1 e2
  have key : pathP G p (t + 1) - fundValue (pathR F k) D (t + 1) =
      pathR F k (t + 1) * (pathP G p t - fundValue (pathR F k) D t) := by
    linear_combination e1 - e2
  rw [pathB_eq hc, pathB_eq hc, key, pow_succ]
  field_simp

/-- The equilibrium is bubbleless exactly when `b_0 = 0`. -/
lemma isBubbleless_iff (h : IsSystemPath F G s D K₀ k p) :
    IsBubbleless (pathR F k) D (pathP G p) ↔ pathB F G D k p 0 = 0 := by
  constructor
  · intro hb
    rw [pathB_eq hc, fundValue_eq_of_isBubbleless hb 0, sub_self, zero_div]
  · intro h0
    refine isBubbleless_of_fundValue_zero (pathR_pos hc h) hD (noArbitrage hc h)
      (pathP_nonneg hc h) ?_
    rw [pathB_eq hc] at h0
    simp only [pow_zero, div_one] at h0
    linarith

omit hD in
/-- In a bubbleless equilibrium, `p_t = v_t`. -/
lemma p_eq_pathV (hb : IsBubbleless (pathR F k) D (pathP G p)) (t : ℕ) : p t = pathV F G D k t := by
  have := fundValue_eq_of_isBubbleless hb t
  have hG := pow_pos hc.hG t
  simp only [pathV, this, pathP]
  field_simp

/-- If the equilibrium is not bubbleless, then `b_t > 0` for all `t`. -/
lemma pathB_pos (h : IsSystemPath F G s D K₀ k p)
    (hb : ¬ IsBubbleless (pathR F k) D (pathP G p)) (t : ℕ) : 0 < pathB F G D k p t := by
  have h0 : 0 < pathB F G D k p 0 :=
    lt_of_le_of_ne (pathB_nonneg hc hD h 0) (fun e => hb ((isBubbleless_iff hc hD h).2 e.symm))
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [pathB_succ hc hD h]
    exact mul_pos (div_pos (pathR_pos hc h _) hc.hG) ih

omit hD in
/-- `p_t` is bounded. -/
lemma p_bdd (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) : ∃ M, ∀ t, p t ≤ M := by
  obtain ⟨M, hM⟩ := pathP_le hc hK₀ h
  refine ⟨M, fun t => ?_⟩
  have h1 := hM t
  simp only [pathP] at h1
  have := pow_pos hc.hG t
  nlinarith

omit hD in
/-- `k_t` is bounded. -/
lemma k_bdd' (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) : ∃ M, ∀ t, k t ≤ M := by
  set r := ReducedEquilibrium.ofSystemPath hc h
  obtain ⟨M, hM⟩ := r.k_bdd hc.hG hc.tech hK₀
  exact ⟨M, fun t => by have := hM t; rwa [ReducedEquilibrium.ofSystemPath_k] at this⟩

omit hD in
/-- `v_t = ∑_s d_{t+s+1} G^{s+1} / (R_{t+1} ⋯ R_{t+s+1})`, term by term. -/
lemma pvTerm_div_eq (h : IsSystemPath F G s D K₀ k p) (t j : ℕ) :
    pvTerm (pathR F k) D t j / G ^ t =
      detD G D (t + j + 1) * (G ^ (j + 1) / disc (pathR F k) t (j + 1)) := by
  have hd := disc_pos (pathR_pos hc h) t (j + 1)
  have hG := hc.hG
  simp only [pvTerm, detD]
  rw [show t + j + 1 = t + (j + 1) by ring, pow_add]
  field_simp

/-- Shared step for the two bounds `v_t → 0`: if `G^{j+1} / (R_{t+1} ⋯ R_{t+j+1}) ≤ C`
for all large `t` and all `j`, and `∑ d_t < ∞`, then `v_t → 0`. -/
lemma tendsto_pathV_zero_of_bound (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) {C : ℝ} {t₀ : ℕ}
    (hb : ∀ t ≥ t₀, ∀ j, G ^ (j + 1) / disc (pathR F k) t (j + 1) ≤ C) :
    Tendsto (pathV F G D k) atTop (𝓝 0) := by
  have hdn : ∀ t, 0 ≤ detD G D t := fun t => div_nonneg (hD t) (pow_pos hc.hG t).le
  have hR := pathR_pos hc h
  have hs := summable_pvTerm hR hD (noArbitrage hc h) (pathP_nonneg hc h)
  set tail : ℕ → ℝ := fun n => ∑' j, detD G D (j + n)
  have htail : Tendsto (fun t => C * tail (t + 1)) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add (detD G D)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun t => pathV_nonneg hc hD h t) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hsd : Summable (fun j => detD G D (j + (t + 1))) := (summable_nat_add_iff (t + 1)).2 hd
  have hle : ∀ j, pvTerm (pathR F k) D t j / G ^ t ≤ C * detD G D (j + (t + 1)) := by
    intro j
    rw [pvTerm_div_eq hc h, show j + (t + 1) = t + j + 1 by ring, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb t ht j) (hdn _)
  have hsum : Summable (fun j => pvTerm (pathR F k) D t j / G ^ t) := (hs t).div_const _
  calc pathV F G D k t = ∑' j, pvTerm (pathR F k) D t j / G ^ t := by
        simp only [pathV, fundValue]; rw [tsum_div_const]
    _ ≤ ∑' j, C * detD G D (j + (t + 1)) := hsum.tsum_le_tsum hle (hsd.mul_left C)
    _ = C * tail (t + 1) := by rw [tsum_mul_left]

/-- **`v_t → 0` when interest rates stay above `G`** (eq. (vt_ub) of the paper). -/
lemma tendsto_pathV_zero_of_R_ge (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) {t₀ : ℕ} (hR : ∀ t ≥ t₀, G ≤ pathR F k t) :
    Tendsto (pathV F G D k) atTop (𝓝 0) := by
  refine tendsto_pathV_zero_of_bound hc hD h hd (C := 1) (t₀ := t₀) fun t ht j => ?_
  have hd' := disc_pos (pathR_pos hc h) t (j + 1)
  rw [div_le_one hd']
  have : ∏ _i ∈ range (j + 1), G ≤ disc (pathR F k) t (j + 1) :=
    prod_le_prod₀ (fun _ _ => hc.hG.le) fun i _ => hR _ (by omega)
  simpa using this

omit hD in
/-- `G^n p_{t+n} ≤ R_{t+1} ⋯ R_{t+n} p_t`. -/
lemma pow_mul_p_le (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p) (t n : ℕ) :
    G ^ n * p (t + n) ≤ disc (pathR F k) t n * p t := by
  have hG := hc.hG
  induction n with
  | zero => simp [disc]
  | succ n ih =>
    have e := h.p_succ (t + n)
    have hd := div_nonneg (hD (t + n + 1)) (pow_pos hG (t + n + 1)).le
    have hR := pathR_pos hc h (t + n + 1)
    have h1 : G * p (t + n + 1) ≤ pathR F k (t + n + 1) * p (t + n) := by
      rw [e]; simp only [pathR]
      rw [mul_sub, mul_div_cancel₀ _ hG.ne']
      nlinarith
    rw [show t + (n + 1) = t + n + 1 by ring, pow_succ, disc_succ]
    have hpn := h.p_nonneg (t + n + 1)
    calc G ^ n * G * p (t + n + 1) = G ^ n * (G * p (t + n + 1)) := by ring
      _ ≤ G ^ n * (pathR F k (t + n + 1) * p (t + n)) :=
          mul_le_mul_of_nonneg_left h1 (pow_pos hG n).le
      _ = pathR F k (t + n + 1) * (G ^ n * p (t + n)) := by ring
      _ ≤ pathR F k (t + n + 1) * (disc (pathR F k) t n * p t) :=
          mul_le_mul_of_nonneg_left ih hR.le
      _ = _ := by ring

/-- **`v_t → 0` when prices stay above `p̲ > 0`.** -/
lemma tendsto_pathV_zero_of_p_ge (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) {pl : ℝ} (hpl : 0 < pl) {t₀ : ℕ} (hp : ∀ t ≥ t₀, pl ≤ p t) :
    Tendsto (pathV F G D k) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := p_bdd hc hK₀ h
  have hM0 : 0 ≤ M := (h.p_nonneg 0).trans (hM 0)
  refine tendsto_pathV_zero_of_bound hc hD h hd (C := M / pl) (t₀ := t₀)
    fun t ht j => ?_
  have hd' := disc_pos (pathR_pos hc h) t (j + 1)
  have h1 := pow_mul_p_le hc hD h t (j + 1)
  have h2 := hp (t + (j + 1)) (by omega)
  have h3 := hM t
  rw [div_le_div_iff₀ hd' hpl]
  have hGp := pow_pos hc.hG (j + 1)
  nlinarith

omit hD in
/-- If `k_t → k̄ > 0` and `p_t → p̄`, then `(k̄, p̄) ∈ dom g` and `k̄ = g(k̄, p̄)`. -/
lemma limit_fixed (h : IsSystemPath F G s D K₀ k p) {kl pl : ℝ}
    (hk : Tendsto k atTop (𝓝 kl)) (hkl : 0 < kl) (hp : Tendsto p atTop (𝓝 pl)) :
    (kl, pl) ∈ gDom F G s ∧ kl = gFun F G s kl pl := by
  have hG := hc.hG
  have hpl : 0 ≤ pl := ge_of_tendsto' hp h.p_nonneg
  have hres : ∀ t, s (wageFn F (k t)) (perWorker' F (k (t + 1))) = G * k (t + 1) + p t := by
    intro t
    have := hc.resid_g (h.mem t)
    rw [← h.k_succ] at this
    simp only [gResid] at this
    linarith
  have hk1 : Tendsto (fun t => k (t + 1)) atTop (𝓝 kl) := (tendsto_add_atTop_iff_nat 1).2 hk
  have hw : Tendsto (fun t => wageFn F (k t)) atTop (𝓝 (wageFn F kl)) :=
    (hc.wageFn_continuousOn.continuousAt (Ioi_mem_nhds hkl)).tendsto.comp hk
  have hR : Tendsto (fun t => perWorker' F (k (t + 1))) atTop (𝓝 (perWorker' F kl)) :=
    (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds hkl)).tendsto.comp hk1
  have hsat : ContinuousAt (fun q : ℝ × ℝ => s q.1 q.2) (wageFn F kl, perWorker' F kl) :=
    (hc.saving.continuousOn hc.utility).continuousAt (prod_mem_nhds
      (Ioi_mem_nhds (hc.tech.neo.wageFn_pos hkl)) (Ioi_mem_nhds (hc.tech.neo.perWorker'_pos hkl)))
  have h1 : Tendsto (fun t => s (wageFn F (k t)) (perWorker' F (k (t + 1)))) atTop
      (𝓝 (s (wageFn F kl) (perWorker' F kl))) := hsat.tendsto.comp (hw.prodMk_nhds hR)
  have h2 : Tendsto (fun t => G * k (t + 1) + p t) atTop (𝓝 (G * kl + pl)) :=
    (hk1.const_mul G).add hp
  have e := tendsto_nhds_unique (h1.congr hres) h2
  refine hc.eq_g hkl hpl hkl ?_
  simp only [gResid]
  linarith

omit hD in
/-- If `k_t → k̄ > 0`, then `R_t → f'(k̄)`. -/
lemma tendsto_pathR {kl : ℝ}
    (hk : Tendsto k atTop (𝓝 kl)) (hkl : 0 < kl) :
    Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl)) :=
  (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds hkl)).tendsto.comp hk

omit hD in
/-- If `k_t → 0`, then `R_t → ∞`. -/
lemma tendsto_pathR_atTop (h : IsSystemPath F G s D K₀ k p) (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (pathR F k) atTop atTop :=
  hc.tech.inada.comp (tendsto_nhdsWithin_iff.2 ⟨hk, Eventually.of_forall h.k_pos⟩)

omit hD in
/-- **Capital converges when the price vanishes.** If `p_t → 0`, then `k_t → k̄` with
`k̄ = 0` or `k̄ ∈ 𝒦*`. -/
theorem k_converges (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hp0 : Tendsto p atTop (𝓝 0)) :
    ∃ kl, Tendsto k atTop (𝓝 kl) ∧ (kl = 0 ∨ kl ∈ steadyStates F G s) := by
  obtain ⟨Mk, hMk⟩ := k_bdd' hc hK₀ h
  -- dichotomy: for each `c > 0`, eventually `k_t > c` or eventually `k_t ≤ c`
  have dich : ∀ c, 0 < c → (∀ᶠ t in atTop, c < k t) ∨ (∀ᶠ t in atTop, k t ≤ c) := by
    intro c hc0
    by_cases hg : c < gFun F G s c 0
    · -- find `η > 0` with `(c, η) ∈ dom g` and `g(c, η) > c`
      obtain ⟨η, hη, hηmem, hηg⟩ : ∃ η > 0, (c, η) ∈ gDom F G s ∧ c < gFun F G s c η := by
        have hmem0 := hc.mem_gDom_zero (F := F) hc0
        obtain ⟨V, hV, hVsub⟩ := hc.gDom_relOpen hmem0
        have hcont := hc.continuousOn_g (c, 0) hmem0
        have hev : ∀ᶠ z in 𝓝[gDom F G s] ((c, 0) : ℝ × ℝ), c < gFun F G s z.1 z.2 :=
          hcont.eventually (lt_mem_nhds hg)
        obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin.1 hev |> fun ⟨u, hu, hcu, hsub⟩ =>
          (⟨u, hu.mem_nhds hcu, hsub⟩ : ∃ W ∈ 𝓝 ((c, 0) : ℝ × ℝ), W ∩ gDom F G s ⊆
            {z | c < gFun F G s z.1 z.2})
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hW)
        have hpt : ((c, ε / 2) : ℝ × ℝ) ∈ Metric.ball ((c, 0) : ℝ × ℝ) ε := by
          rw [Metric.mem_ball, Prod.dist_eq]
          simp only [dist_self, Real.dist_eq, sub_zero]
          rw [abs_of_pos (half_pos hε)]
          simp only [max_lt_iff]
          exact ⟨hε, half_lt_self hε⟩
        have hin := hball hpt
        have hdom : ((c, ε / 2) : ℝ × ℝ) ∈ gDom F G s :=
          hVsub ⟨hin.1, hc0, (half_pos hε).le⟩
        exact ⟨ε / 2, half_pos hε, hdom, hWsub ⟨hin.2, hdom⟩⟩
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hp0.eventually (gt_mem_nhds hη))
      by_cases hfreq : ∃ t ≥ T, c < k t
      · left
        obtain ⟨t₁, ht₁, hk₁⟩ := hfreq
        have : ∀ n, c < k (t₁ + n) := by
          intro n
          induction n with
          | zero => exact hk₁
          | succ n ih =>
            rw [← add_assoc, h.k_succ]
            exact hηg.trans_le (hc.g_le_of_le hηmem ih.le (h.p_nonneg _)
              (hT _ (by omega)).le)
        exact eventually_atTop.2 ⟨t₁, fun t ht => by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht; exact this n⟩
      · right
        push Not at hfreq
        exact eventually_atTop.2 ⟨T, hfreq⟩
    · push Not at hg
      by_cases hex : ∃ t, k t ≤ c
      · right
        obtain ⟨t₁, hk₁⟩ := hex
        have : ∀ n, k (t₁ + n) ≤ c := by
          intro n
          induction n with
          | zero => exact hk₁
          | succ n ih =>
            rw [← add_assoc, h.k_succ]
            exact (hc.g_le_of_le (h.mem _) ih le_rfl (h.p_nonneg _)).trans hg
        exact eventually_atTop.2 ⟨t₁, fun t ht => by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht; exact this n⟩
      · left
        push Not at hex
        exact Eventually.of_forall hex
  -- `liminf = limsup`
  have hbA : IsBoundedUnder (· ≤ ·) atTop k := isBoundedUnder_of ⟨Mk, hMk⟩
  have hbB : IsBoundedUnder (· ≥ ·) atTop k := isBoundedUnder_of ⟨0, fun t => (h.k_pos t).le⟩
  set a := liminf k atTop
  set b := limsup k atTop
  have hab : a ≤ b := liminf_le_limsup hbA hbB
  have ha0 : 0 ≤ a := le_liminf_of_le hbA.isCoboundedUnder_ge
    (Eventually.of_forall fun t => (h.k_pos t).le)
  have heq : a = b := by
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    rcases dich ((a + b) / 2) (by linarith) with h1 | h1
    · have : (a + b) / 2 ≤ a := le_liminf_of_le hbA.isCoboundedUnder_ge (h1.mono fun t ht => ht.le)
      linarith
    · have : b ≤ (a + b) / 2 := limsup_le_of_le hbB.isCoboundedUnder_le h1
      linarith
  have hk : Tendsto k atTop (𝓝 a) := tendsto_of_liminf_eq_limsup rfl heq.symm hbA hbB
  refine ⟨a, hk, ?_⟩
  rcases ha0.lt_or_eq with hpos | h0
  · right
    exact ⟨hpos, (limit_fixed hc h hk hpos hp0).2.symm⟩
  · left; exact h0.symm

omit hD in
/-- **`R ≥ G_d`.** If `k_t → k̄ > 0`, then for every `c > f'(k̄)`, `D_t ≤ c^t` for all large
`t`. (Otherwise the fundamental value would be infinite.) -/
theorem eventually_D_le (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p) {kl : ℝ}
    (hk : Tendsto k atTop (𝓝 kl)) (hkl : 0 < kl) {c : ℝ} (hc' : perWorker' F kl < c) :
    ∀ᶠ t in atTop, D t ≤ c ^ t := by
  have hRl := hc.tech.neo.perWorker'_pos hkl
  have hc0 : 0 < c := hRl.trans hc'
  set c' := (perWorker' F kl + c) / 2
  have hc'0 : 0 < c' := by simp only [c']; linarith
  have hcc' : c' < c := by simp only [c']; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_pathR hc hk hkl).eventually (gt_mem_nhds (show perWorker' F kl < c' by
      simp only [c']; linarith)))
  have hR := pathR_pos hc h
  have hs := summable_pvTerm hR hD (noArbitrage hc h) (pathP_nonneg hc h) T
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hc0 T)))
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨t, ht, hDt⟩ := (frequently_atTop.1 hne) (T + N + 1)
  push Not at hDt
  obtain ⟨j, rfl⟩ : ∃ j, t = T + j + 1 := ⟨t - T - 1, by omega⟩
  have hjN : N ≤ j := by omega
  have hdisc : disc (pathR F k) T (j + 1) ≤ c' ^ (j + 1) := by
    have : disc (pathR F k) T (j + 1) ≤ ∏ _i ∈ range (j + 1), c' :=
      prod_le_prod₀ (fun i _ => (hR _).le) fun i _ => (hT _ (by omega)).le
    simpa using this
  have hdp := disc_pos hR T (j + 1)
  have h1 : c ^ (T + j + 1) / c' ^ (j + 1) ≤ pvTerm (pathR F k) D T j := by
    simp only [pvTerm]
    calc c ^ (T + j + 1) / c' ^ (j + 1) ≤ D (T + j + 1) / c' ^ (j + 1) :=
          div_le_div_of_nonneg_right hDt.le (pow_pos hc'0 _).le
      _ ≤ D (T + j + 1) / disc (pathR F k) T (j + 1) :=
          div_le_div_of_nonneg_left (hD _) hdp hdisc
  have h2 : c ^ T ≤ c ^ (T + j + 1) / c' ^ (j + 1) := by
    rw [show T + j + 1 = T + (j + 1) by ring, pow_add, mul_div_assoc, ← div_pow]
    have : 1 ≤ (c / c') ^ (j + 1) := one_le_pow₀ ((one_le_div hc'0).2 hcc'.le)
    nlinarith [pow_pos hc0 T]
  have := hN j hjN
  linarith

omit hD in
/-- There is a unique `k_G > 0` with `f'(k_G) = G`. -/
lemma exists_kG : ∃ kG, 0 < kG ∧ perWorker' F kG = G := by
  obtain ⟨k₁, hk₁, hlt⟩ := hc.tech.lt_G
  obtain ⟨a, ha, haG⟩ : ∃ a, (0 < a ∧ a < k₁) ∧ G < perWorker' F a := by
    have h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 k₁ := Ioo_mem_nhdsGT hk₁
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 < x ∧ x < k₁) ∧ G < perWorker' F x :=
      h0.and (hc.tech.inada.eventually (eventually_gt_atTop G))
    exact hev.exists
  have hcont : ContinuousOn (perWorker' F) (Icc a k₁) :=
    hc.perWorker'_continuousOn.mono fun x hx => ha.1.trans_le hx.1
  obtain ⟨x, hx, hxG⟩ := intermediate_value_Icc' ha.2.le hcont ⟨hlt.le, haG.le⟩
  exact ⟨x, ha.1.trans_le hx.1, hxG⟩

omit hD in
/-- If `R_t → G`, then `k_t → k_G`. -/
lemma tendsto_k_of_pathR (h : IsSystemPath F G s D K₀ k p) {kG : ℝ} (hkG : 0 < kG)
    (hfG : perWorker' F kG = G) (hR : Tendsto (pathR F k) atTop (𝓝 G)) :
    Tendsto k atTop (𝓝 kG) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min ε (kG / 2)
  have he : 0 < e := lt_min hε (half_pos hkG)
  have he2 : e ≤ kG / 2 := min_le_right _ _
  have hlo : 0 < kG - e := by linarith
  have h1 : perWorker' F (kG + e) < G := by
    rw [← hfG]; exact hc.tech.strictAnti hkG (show (0 : ℝ) < kG + e by linarith) (by linarith)
  have h2 : G < perWorker' F (kG - e) := by
    rw [← hfG]; exact hc.tech.strictAnti (show (0 : ℝ) < kG - e from hlo) hkG (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually (Ioo_mem_nhds h1 h2))
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨hR1, hR2⟩ := hN t ht
  have hkt := h.k_pos t
  have up : k t < kG + e := by
    by_contra hc'
    push Not at hc'
    have := hc.tech.strictAnti.antitoneOn (show (0 : ℝ) < kG + e by linarith) hkt hc'
    simp only [pathR] at hR1
    linarith
  have lo : kG - e < k t := by
    by_contra hc'
    push Not at hc'
    have := hc.tech.strictAnti.antitoneOn hkt hlo hc'
    simp only [pathR] at hR2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε (kG / 2)]

end IsSystemPath

/-- The three possible long-run outcomes of the proposition on long-run behavior. -/
def LongRunOutcome (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (k p : ℕ → ℝ) :
    Prop :=
  -- (i) bubbleless, `(k_t, p_t, R_t) → (k, 0, R)` with `k ∈ {0} ∪ 𝒦*`, `R = f'(k) ≥ G`
  (IsBubbleless (pathR F k) D (pathP G p) ∧ Tendsto p atTop (𝓝 0) ∧
     ((Tendsto k atTop (𝓝 0) ∧ Tendsto (pathR F k) atTop atTop) ∨
      ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
        Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl)) ∧ G ≤ perWorker' F kl)) ∨
  -- (ii) asymptotically bubbleless, `→ (k, 0, R)` with `k ∈ 𝒦*`, `R = f'(k) ∈ [G_d, G]`
  (Tendsto (pathB F G D k p) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
     ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
       Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl)) ∧ perWorker' F kl ≤ G ∧
       ∀ c > perWorker' F kl, ∀ᶠ t in atTop, D t ≤ c ^ t) ∨
  -- (iii) asymptotically bubbly, `→ (k, p, G)` with `k = g(k, p)`, `p > 0`, `f'(k) = G`
  (∃ kl pl, 0 < kl ∧ 0 < pl ∧ Tendsto k atTop (𝓝 kl) ∧ Tendsto p atTop (𝓝 pl) ∧
     Tendsto (pathB F G D k p) atTop (𝓝 pl) ∧ Tendsto (pathR F k) atTop (𝓝 G) ∧
     (kl, pl) ∈ gDom F G s ∧ kl = gFun F G s kl pl ∧ perWorker' F kl = G)

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc hD

omit hD in
lemma outcome_i (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hb : IsBubbleless (pathR F k) D (pathP G p)) (hp0 : Tendsto p atTop (𝓝 0))
    (hRge : ∀ᶠ t in atTop, G ≤ pathR F k t) : LongRunOutcome F G s D k p := by
  left
  refine ⟨hb, hp0, ?_⟩
  obtain ⟨kl, hk, hkl⟩ := k_converges hc hK₀ h hp0
  rcases hkl with h0 | hmem
  · subst h0
    exact Or.inl ⟨hk, tendsto_pathR_atTop hc h hk⟩
  · have hR := tendsto_pathR hc hk hmem.1
    exact Or.inr ⟨kl, hmem, hk, hR, ge_of_tendsto hR hRge⟩

lemma outcome_ii (h : IsSystemPath F G s D K₀ k p) (hp0 : Tendsto p atTop (𝓝 0)) {kl : ℝ}
    (hk : Tendsto k atTop (𝓝 kl)) (hkl : 0 < kl) (hRle : perWorker' F kl ≤ G) :
    LongRunOutcome F G s D k p := by
  right; left
  have hb : Tendsto (pathB F G D k p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp0
      (pathB_nonneg hc hD h) (pathB_le hc hD h)
  refine ⟨hb, hp0, kl, ⟨hkl, (limit_fixed hc h hk hkl hp0).2.symm⟩, hk,
    tendsto_pathR hc hk hkl, hRle, fun c hc' => eventually_D_le hc hD h hk hkl hc'⟩

omit hD in
lemma outcome_iii (h : IsSystemPath F G s D K₀ k p) {kl pl : ℝ} (hk : Tendsto k atTop (𝓝 kl))
    (hkl : 0 < kl) (hp : Tendsto p atTop (𝓝 pl)) (hpl : 0 < pl)
    (hb : Tendsto (pathB F G D k p) atTop (𝓝 pl)) (hR : Tendsto (pathR F k) atTop (𝓝 G)) :
    LongRunOutcome F G s D k p := by
  right; right
  have hfix := limit_fixed hc h hk hkl hp
  exact ⟨kl, pl, hkl, hpl, hk, hp, hb, hR, hfix.1, hfix.2,
    tendsto_nhds_unique (tendsto_pathR hc hk hkl) hR⟩

/-- `p_{t+1} ≤ p_t` when `R_{t+1} ≤ G`. -/
lemma p_succ_le (h : IsSystemPath F G s D K₀ k p) {t : ℕ} (hR : pathR F k (t + 1) ≤ G) :
    p (t + 1) ≤ p t := by
  have hG := hc.hG
  rw [h.p_succ t]
  have h1 : perWorker' F (k (t + 1)) * p t / G ≤ p t := by
    rw [div_le_iff₀ hG]
    have := mul_le_mul_of_nonneg_right hR (h.p_nonneg t)
    simp only [pathR] at this
    linarith
  have h2 := div_nonneg (hD (t + 1)) (pow_pos hG (t + 1)).le
  linarith

omit hD in
/-- `R_t p_{t-1} = G (p_t + d_t)`. -/
lemma pathR_mul_p (h : IsSystemPath F G s D K₀ k p) (t : ℕ) :
    pathR F k (t + 1) * p t = G * (p (t + 1) + detD G D (t + 1)) := by
  have hG := hc.hG
  rw [h.p_succ t]
  simp only [pathR, detD]
  field_simp
  ring

/-- **Case 1: interest rates increase** (`k_t` decreases). -/
theorem outcome_of_antitone (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) (hanti : ∀ t, k (t + 1) ≤ k t) : LongRunOutcome F G s D k p := by
  have hG := hc.hG
  have hka : Antitone k := antitone_nat_of_succ_le hanti
  have hkB : BddBelow (range k) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (h.k_pos t).le⟩
  have hk := tendsto_atTop_ciInf hka hkB
  set kl := ⨅ t, k t
  by_cases hA : ∃ t₀, G < pathR F k t₀
  · obtain ⟨t₀, ht₀⟩ := hA
    have hRge : ∀ t ≥ t₀, perWorker' F (k t₀) ≤ pathR F k t := fun t ht =>
      hc.tech.strictAnti.antitoneOn (h.k_pos t) (h.k_pos t₀) (hka ht)
    have hb := isBubbleless hc hD hK₀ h (kh := k t₀) ht₀
      (eventually_atTop.2 ⟨t₀, fun t ht => hka ht⟩)
    have hv := tendsto_pathV_zero_of_R_ge hc hD h hd (t₀ := t₀) fun t ht =>
      ht₀.le.trans (hRge t ht)
    have hp0 : Tendsto p atTop (𝓝 0) := hv.congr fun t => (p_eq_pathV hc hb t).symm
    exact outcome_i hc hK₀ h hb hp0
      (eventually_atTop.2 ⟨t₀, fun t ht => ht₀.le.trans (hRge t ht)⟩)
  · push Not at hA
    have hpa : Antitone p := antitone_nat_of_succ_le fun t => p_succ_le hc hD h (hA _)
    have hpB : BddBelow (range p) := ⟨0, by rintro _ ⟨t, rfl⟩; exact h.p_nonneg t⟩
    have hp := tendsto_atTop_ciInf hpa hpB
    set pl := ⨅ t, p t
    have hpl0 : 0 ≤ pl := le_ciInf h.p_nonneg
    have hkl : 0 < kl := by
      have hkl0 : 0 ≤ kl := le_ciInf fun t => (h.k_pos t).le
      rcases hkl0.lt_or_eq with hpos | h0
      · exact hpos
      exfalso
      have := (tendsto_pathR_atTop hc h (h0 ▸ hk)).eventually (eventually_gt_atTop G)
      obtain ⟨t, ht⟩ := this.exists
      linarith [hA t]
    have hRl := tendsto_pathR hc hk hkl
    rcases hpl0.lt_or_eq with hplpos | hpl0'
    · -- asymptotically bubbly
      have hpge : ∀ t, pl ≤ p t := fun t => ciInf_le hpB t
      have hv := tendsto_pathV_zero_of_p_ge hc hD hK₀ h hd hplpos (t₀ := 0) fun t _ => hpge t
      have hb : Tendsto (pathB F G D k p) atTop (𝓝 pl) := by
        have h1 := hp.sub hv
        rw [sub_zero] at h1
        exact h1
      -- `f'(k) = G`
      have hfG : perWorker' F kl = G := by
        have h1 : Tendsto (fun t => pathR F k (t + 1) * p t) atTop (𝓝 (perWorker' F kl * pl)) :=
          (((tendsto_add_atTop_iff_nat 1).2 hRl)).mul hp
        have h2 : Tendsto (fun t => G * (p (t + 1) + detD G D (t + 1))) atTop
            (𝓝 (G * (pl + 0))) :=
          (((tendsto_add_atTop_iff_nat 1).2 hp).add
            ((tendsto_add_atTop_iff_nat 1).2 hd.tendsto_atTop_zero)).const_mul G
        have e := tendsto_nhds_unique (h1.congr fun t => pathR_mul_p hc h t) h2
        rw [add_zero] at e
        exact mul_right_cancel₀ hplpos.ne' e
      exact outcome_iii hc h hk hkl hp hplpos hb (hfG ▸ hRl)
    · -- asymptotically bubbleless
      rw [← hpl0'] at hp
      exact outcome_ii hc hD h hp hk hkl (le_of_tendsto hRl (Eventually.of_forall hA))

/-- **Case 2: the interest rate falls to `R_t ≤ G` at some date.** -/
theorem outcome_of_fall_le (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) {t₁ : ℕ}
    (hk₁ : k t₁ < k (t₁ + 1)) (hR₁ : pathR F k (t₁ + 1) ≤ G) : LongRunOutcome F G s D k p := by
  have hG := hc.hG
  have claim : ∀ n, k (t₁ + n) < k (t₁ + n + 1) ∧ pathR F k (t₁ + n + 1) ≤ G := by
    intro n
    induction n with
    | zero => exact ⟨hk₁, hR₁⟩
    | succ n ih =>
      set t := t₁ + n with ht
      rw [show t₁ + (n + 1) = t + 1 by ring]
      have hp' := p_succ_le hc hD h ih.2
      obtain ⟨hmem, -⟩ := hc.mem_gDom_of_le (h.mem t) ih.1.le (h.p_nonneg t) le_rfl
      have hlt := hc.g_strictMono_k (h.mem t) hmem ih.1
      have hle := hc.g_le_of_le hmem le_rfl (h.p_nonneg (t + 1)) hp'
      have hk2 : k (t + 1) < k (t + 1 + 1) := by
        rw [h.k_succ (t + 1)]
        calc k (t + 1) = gFun F G s (k t) (p t) := h.k_succ t
          _ < _ := hlt
          _ ≤ _ := hle
      refine ⟨hk2, ?_⟩
      exact (hc.tech.strictAnti (h.k_pos _) (h.k_pos _) hk2).le.trans ih.2
  -- capital increases from `t₁`
  have hmono : Monotone fun n => k (n + t₁) := monotone_nat_of_le_succ fun n => by
    have := (claim n).1
    rw [show n + 1 + t₁ = t₁ + n + 1 by ring, show n + t₁ = t₁ + n by ring]
    exact this.le
  have hmono' : ∀ t ≥ t₁, ∀ t' ≥ t, k t ≤ k t' := fun t ht t' ht' => by
    have := hmono (show t - t₁ ≤ t' - t₁ by omega)
    simp only at this
    rwa [Nat.sub_add_cancel ht, Nat.sub_add_cancel (ht.trans ht')] at this
  obtain ⟨Mk, hMk⟩ := k_bdd' hc hK₀ h
  have hk' := tendsto_atTop_ciSup hmono ⟨Mk, by rintro _ ⟨n, rfl⟩; exact hMk _⟩
  set kl := ⨆ n, k (n + t₁)
  have hk : Tendsto k atTop (𝓝 kl) := (tendsto_add_atTop_iff_nat t₁).1 hk'
  have hkl : 0 < kl := (h.k_pos (0 + t₁)).trans_le
    (le_ciSup (f := fun n => k (n + t₁)) ⟨Mk, by rintro _ ⟨n, rfl⟩; exact hMk _⟩ 0)
  -- `R_t ≤ c < G` from `t₁ + 2` on
  set c := pathR F k (t₁ + 2)
  have hcG : c < G := by
    have h1 := (claim 1).1
    have h2 := (claim 0).2
    simp only [add_zero] at h1 h2
    have := hc.tech.strictAnti (h.k_pos _) (h.k_pos _) h1
    simp only [c, pathR]
    rw [show t₁ + 2 = t₁ + 1 + 1 by ring]
    simp only [pathR] at h2
    linarith
  have hc0 : 0 < c := pathR_pos hc h _
  have hRc : ∀ t ≥ t₁ + 2, pathR F k t ≤ c := fun t ht =>
    hc.tech.strictAnti.antitoneOn (h.k_pos _) (h.k_pos _) (hmono' _ (by omega) t ht)
  -- `p_t → 0` geometrically
  have hgeo : ∀ n, p (t₁ + 1 + n) ≤ (c / G) ^ n * p (t₁ + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show t₁ + 1 + (n + 1) = t₁ + 1 + n + 1 by ring, h.p_succ]
      have hR := hRc (t₁ + 1 + n + 1) (by omega)
      have hpn := h.p_nonneg (t₁ + 1 + n)
      have h2 := div_nonneg (hD (t₁ + 1 + n + 1)) (pow_pos hG (t₁ + 1 + n + 1)).le
      have h3 : perWorker' F (k (t₁ + 1 + n + 1)) * p (t₁ + 1 + n) / G ≤
          c / G * p (t₁ + 1 + n) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR hpn) hG.le
      have h4 : c / G * p (t₁ + 1 + n) ≤ c / G * ((c / G) ^ n * p (t₁ + 1)) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg hc0.le hG.le)
      have e : c / G * ((c / G) ^ n * p (t₁ + 1)) = (c / G) ^ (n + 1) * p (t₁ + 1) := by ring
      linarith
  have hp0' : Tendsto (fun n => p (n + (t₁ + 1))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => (c / G) ^ n * p (t₁ + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc0.le hG.le)
        ((div_lt_one hG).2 hcG)).mul_const (p (t₁ + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun n => h.p_nonneg _) fun n => ?_
    simpa [add_comm] using hgeo n
  have hp0 : Tendsto p atTop (𝓝 0) := (tendsto_add_atTop_iff_nat (t₁ + 1)).1 hp0'
  exact outcome_ii hc hD h hp0 hk hkl (le_of_tendsto (tendsto_pathR hc hk hkl)
    (eventually_atTop.2 ⟨t₁ + 2, fun t ht => (hRc t ht).trans hcG.le⟩))

/-- **Case 3: the interest rate falls at some date, and it stays above `G` whenever it falls.** -/
theorem outcome_of_fall_gt (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) {t₀ : ℕ} (hk₀ : k t₀ < k (t₀ + 1))
    (hgt : ∀ t, k t < k (t + 1) → G < pathR F k (t + 1)) : LongRunOutcome F G s D k p := by
  have hG := hc.hG
  have hRgt : ∀ n, G < pathR F k (t₀ + 1 + n) := by
    intro n
    induction n with
    | zero => exact hgt t₀ hk₀
    | succ n ih =>
      rw [← add_assoc]
      by_cases hlt : k (t₀ + 1 + n) < k (t₀ + 1 + n + 1)
      · exact hgt _ hlt
      · push Not at hlt
        exact ih.trans_le (hc.tech.strictAnti.antitoneOn (h.k_pos _) (h.k_pos _) hlt)
  have hRge : ∀ t ≥ t₀ + 1, G ≤ pathR F k t := fun t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (hRgt n).le
  have hv := tendsto_pathV_zero_of_R_ge hc hD h hd hRge
  by_cases hb : IsBubbleless (pathR F k) D (pathP G p)
  · have hp0 : Tendsto p atTop (𝓝 0) := hv.congr fun t => (p_eq_pathV hc hb t).symm
    exact outcome_i hc hK₀ h hb hp0 (eventually_atTop.2 ⟨t₀ + 1, hRge⟩)
  · have hbpos := pathB_pos hc hD h hb
    -- the bubble grows from `t₀` on and is bounded
    have hbmono : Monotone fun n => pathB F G D k p (n + t₀) := monotone_nat_of_le_succ fun n => by
      rw [show n + 1 + t₀ = n + t₀ + 1 by ring, pathB_succ hc hD h]
      have h1 := hRge (n + t₀ + 1) (by omega)
      have h2 : 1 ≤ pathR F k (n + t₀ + 1) / G := (one_le_div hG).2 h1
      have := hbpos (n + t₀)
      nlinarith
    obtain ⟨M, hM⟩ := p_bdd hc hK₀ h
    have hbB : BddAbove (range fun n => pathB F G D k p (n + t₀)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact (pathB_le hc hD h _).trans (hM _)⟩
    have hb' := tendsto_atTop_ciSup hbmono hbB
    set bl := ⨆ n, pathB F G D k p (n + t₀)
    have hbt : Tendsto (pathB F G D k p) atTop (𝓝 bl) := (tendsto_add_atTop_iff_nat t₀).1 hb'
    have hbl : 0 < bl := (hbpos (0 + t₀)).trans_le (le_ciSup hbB 0)
    have hp : Tendsto p atTop (𝓝 bl) := by
      have := hv.add hbt
      simp only [zero_add] at this
      refine this.congr fun t => ?_
      simp only [pathB]; ring
    -- `R_t → G`
    have hR : Tendsto (pathR F k) atTop (𝓝 G) := by
      have h1 : Tendsto (fun t => G * pathB F G D k p (t + 1) / pathB F G D k p t) atTop
          (𝓝 (G * bl / bl)) :=
        (((tendsto_add_atTop_iff_nat 1).2 hbt).const_mul G).div hbt hbl.ne'
      rw [mul_div_assoc, div_self hbl.ne', mul_one] at h1
      refine (tendsto_add_atTop_iff_nat 1).1 (h1.congr fun t => ?_)
      rw [pathB_succ hc hD h]
      have := hbpos t
      field_simp
    obtain ⟨kG, hkG, hfG⟩ := exists_kG hc
    have hk := tendsto_k_of_pathR hc h hkG hfG hR
    exact outcome_iii hc h hk hkG hp hbl hbt hR

/-- **Long-run behavior of equilibrium.** Under Assumptions 1-4 (`∑ d_t < ∞`), every
equilibrium has one of the three long-run outcomes in `LongRunOutcome`. -/
theorem longRun (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) (hd : Summable (detD G D)) :
    LongRunOutcome F G s D k p := by
  by_cases hA : ∀ t, k (t + 1) ≤ k t
  · exact outcome_of_antitone hc hD hK₀ h hd hA
  push Not at hA
  obtain ⟨t₀, ht₀⟩ := hA
  by_cases hB : ∃ t, k t < k (t + 1) ∧ pathR F k (t + 1) ≤ G
  · obtain ⟨t₁, hk₁, hR₁⟩ := hB
    exact outcome_of_fall_le hc hD hK₀ h hk₁ hR₁
  · push Not at hB
    exact outcome_of_fall_gt hc hD hK₀ h hd ht₀ hB

/-- An asymptotically bubbly equilibrium has the third outcome. -/
theorem limit_of_asymptoticallyBubbly (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) (hab : IsAsymptoticallyBubbly F G D k p) :
    ∃ kl pl, 0 < kl ∧ 0 < pl ∧ Tendsto k atTop (𝓝 kl) ∧ Tendsto p atTop (𝓝 pl) ∧
      (kl, pl) ∈ gDom F G s ∧ kl = gFun F G s kl pl ∧ perWorker' F kl = G := by
  obtain ⟨ε, hε, hev⟩ := hab
  rcases longRun hc hD hK₀ h hd with ⟨hb, -, -⟩ | ⟨hb0, -⟩ | ⟨kl, pl, hkl, hpl, hk, hp, -, -, hm, he, hf⟩
  · exfalso
    obtain ⟨t, ht⟩ := hev.exists
    have : pathB F G D k p t = 0 := by
      simp only [pathB, p_eq_pathV hc hb t, sub_self]
    linarith
  · exfalso
    obtain ⟨t, ht1, ht2⟩ := (hev.and (hb0.eventually (gt_mem_nhds hε))).exists
    linarith
  · exact ⟨kl, pl, hkl, hpl, hk, hp, hm, he, hf⟩

/-- Two asymptotically bubbly equilibria cannot have `p_0 < p_0'`. -/
lemma not_lt_of_asymptoticallyBubbly (hK₀ : 0 < K₀) (hd : Summable (detD G D))
    {k' p' : ℕ → ℝ} (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (hab : IsAsymptoticallyBubbly F G D k p) (hab' : IsAsymptoticallyBubbly F G D k' p') :
    ¬ p 0 < p' 0 := by
  intro hlt
  have hG := hc.hG
  obtain ⟨kl, pl, hkl, hpl, -, hp, hm, he, hf⟩ := limit_of_asymptoticallyBubbly hc hD hK₀ h hd hab
  obtain ⟨kl', pl', hkl', hpl', -, hp', hm', he', hf'⟩ :=
    limit_of_asymptoticallyBubbly hc hD hK₀ h' hd hab'
  -- the limits agree
  have hkk : kl = kl' := hc.tech.strictAnti.injOn hkl hkl' (hf.trans hf'.symm)
  subst hkk
  have hpp : pl = pl' := by
    rcases lt_trichotomy pl pl' with hlt' | heq | hgt'
    · have := hc.g_strictAnti_p hm hm' hlt'
      linarith
    · exact heq
    · have := hc.g_strictAnti_p hm' hm hgt'
      linarith
  subst hpp
  -- prices are positive
  have hppos : ∀ t, 0 < p t := by
    intro t
    rcases (h.p_nonneg t).lt_or_eq with hpos | h0
    · exact hpos
    exfalso
    have hz : ∀ n, p (n + t) = 0 := fun n => by
      rw [add_comm]; exact (p_zero_absorbing hc hD h h0.symm n).1
    have : Tendsto (fun n => p (n + t)) atTop (𝓝 pl) := (tendsto_add_atTop_iff_nat t).2 hp
    rw [show (fun n => p (n + t)) = fun _ => 0 from funext hz] at this
    exact hpl.ne' (tendsto_nhds_unique this tendsto_const_nhds)
  have hmono := (mono hc h h' hlt).1
  -- `p_t' / p_t` is nondecreasing: `p_0' p_t ≤ p_t' p_0`
  have step : ∀ t, p' t * p (t + 1) ≤ p' (t + 1) * p t := by
    intro t
    have hRR : perWorker' F (k (t + 1)) ≤ perWorker' F (k' (t + 1)) :=
      hc.tech.strictAnti.antitoneOn (h'.k_pos _) (h.k_pos _) (hmono (t + 1)).1
    have e1 := h.p_succ t
    have e2 := h'.p_succ t
    set dd := D (t + 1) / G ^ (t + 1)
    have hdd : 0 ≤ dd := div_nonneg (hD _) (pow_pos hG _).le
    have g1 : G * p (t + 1) = perWorker' F (k (t + 1)) * p t - G * dd := by
      rw [e1]; field_simp
    have g2 : G * p' (t + 1) = perWorker' F (k' (t + 1)) * p' t - G * dd := by
      rw [e2]; field_simp
    have hpt := (hmono t).2
    have key : G * (p' (t + 1) * p t - p' t * p (t + 1)) =
        (perWorker' F (k' (t + 1)) - perWorker' F (k (t + 1))) * p' t * p t +
          G * dd * (p' t - p t) := by
      linear_combination p t * g2 - p' t * g1
    have hR' : 0 ≤ (perWorker' F (k' (t + 1)) - perWorker' F (k (t + 1))) * p' t * p t :=
      mul_nonneg (mul_nonneg (by linarith) (h'.p_nonneg t)) (h.p_nonneg t)
    have hR'' : 0 ≤ G * dd * (p' t - p t) :=
      mul_nonneg (mul_nonneg hG.le hdd) (by linarith)
    have : 0 ≤ G * (p' (t + 1) * p t - p' t * p (t + 1)) := by rw [key]; linarith
    have := (mul_nonneg_iff_of_pos_left hG).1 this
    linarith
  have ratio : ∀ t, p' 0 * p t ≤ p' t * p 0 := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have h1 := mul_le_mul_of_nonneg_right ih (h.p_nonneg (t + 1))
      have h2 := mul_le_mul_of_nonneg_right (step t) (h.p_nonneg 0)
      have h3 : p' 0 * p (t + 1) * p t ≤ p' (t + 1) * p 0 * p t := by nlinarith
      exact le_of_mul_le_mul_right h3 (hppos t)
  have hlim := le_of_tendsto_of_tendsto' (hp.const_mul (p' 0)) (hp'.mul_const (p 0)) ratio
  have : p' 0 ≤ p 0 := by
    have := mul_comm pl (p 0) ▸ hlim
    exact le_of_mul_le_mul_right (by linarith [mul_comm (p' 0) pl]) hpl
  linarith

/-- **Uniqueness of the asymptotically bubbly equilibrium.** An asymptotically bubbly
equilibrium has `p_0 = max 𝒫₀`, and every asymptotically bubbly equilibrium equals it. -/
theorem asymptoticallyBubbly_unique (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) (hab : IsAsymptoticallyBubbly F G D k p) :
    IsGreatest (equilibriumSet F G s D K₀) (p 0) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → IsAsymptoticallyBubbly F G D k' p' →
        k' = k ∧ p' = p := by
  refine ⟨⟨⟨k, p, h, rfl⟩, ?_⟩, fun k' p' h' hab' => ?_⟩
  · rintro q ⟨k', p', h', rfl⟩
    by_contra hlt
    replace hlt := not_le.1 hlt
    -- the higher-price equilibrium has a larger bubble, so it is asymptotically bubbly too
    have hab' : IsAsymptoticallyBubbly F G D k' p' := by
      obtain ⟨ε, hε, hev⟩ := hab
      refine ⟨ε, hε, hev.mono fun t ht => ht.trans ?_⟩
      have := mono_B hc hD h h' hlt t
      rw [pathB_eq hc, pathB_eq hc]
      exact (div_lt_div_of_pos_right this (pow_pos hc.hG t)).le
    exact not_lt_of_asymptoticallyBubbly hc hD hK₀ hd h h' hab hab' hlt
  · rcases lt_trichotomy (p 0) (p' 0) with hlt | heq | hgt
    · exact absurd hlt (not_lt_of_asymptoticallyBubbly hc hD hK₀ hd h h' hab hab')
    · exact eq_of_p_zero h' h heq.symm
    · exact absurd hgt (not_lt_of_asymptoticallyBubbly hc hD hK₀ hd h' h hab' hab)

end IsSystemPath

end Tirole.JET
