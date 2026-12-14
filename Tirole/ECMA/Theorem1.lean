import Tirole.ECMA.Lemmas
import Tirole.JET.BubbleNecessity

/-!
# Lemmas A.2-A.5 and Theorems 1 and 2 of Pham and Toda (2026)

These results are stated on the JET model, under the assumptions of the JET paper
(`SystemContext`). Lemmas A.2-A.5 are special cases of JET results:

* Lemma A.2 (long-run behavior): `IsSystemPath.longRun`.
* Lemma A.3 (uniqueness of bubbleless and asymptotically bubbly equilibria):
  `IsSystemPath.bubbleless_unique`, `IsSystemPath.asymptoticallyBubbly_unique`.
* Lemma A.4 (uniqueness of equilibrium): `collapse_or_bubble'`.
* Lemma A.5 (larger initial capital keeps bubble necessity): `bubbleNecessity_mono`.

As in the JET formalization, `R < G_d` is `RateBelowGd D R`, and `G_d < G` is replaced by the
weaker `∑ d_t < ∞`.

**Theorem 1** has a new proof that uses neither the implicit function theorem nor
Lemma A.6, and so needs no second derivatives of `U` or `f`. By Lemma A.4, the unique
equilibrium either has capital collapse (`k_t → 0`, bubbleless) or is asymptotically bubbly.
Capital collapse is impossible when `k_0 ≥ κ` and `d_t ≤ δ` for `t ≥ 1`. Here `κ < k*` is any
capital stock with `g(κ, 0) > κ` (it exists because `g(k*, 0) > g(k*, p*) = k*`). Take the last
date `t₀` with `k_{t₀} ≥ κ`. After `t₀`, `k_t < κ`, so `R_t > f'(κ) > G`, and the bubbleless
price is small: `p_{t₀} = v_{t₀} ≤ δ G/(f'(κ) - G) = p̄`. Then
`k_{t₀+1} = g(k_{t₀}, p_{t₀}) ≥ g(κ, p̄) > κ`, a contradiction. The constants `κ` and `δ` depend
only on `U`, `F`, `G`, not on the dividends. The pieces are `exists_barrier`, `not_collapse`,
and `bubbleNecessity_limit`.

**Theorem 2** reuses these pieces. For arbitrary dividends, `d_t ≤ δ` only after some date
`T`. If `s(w, R) → ∞` as `w → ∞` and `ω(k) → ∞`, a large `k_0` keeps `k_t ≥ κ` up to `T`
(`exists_step`), and `not_collapse` applies with `t₁ = T`.
-/

open Set Filter Topology Finset

namespace Tirole.ECMA

open Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- **Lemma A.2 (long-run behavior of equilibrium).** Every equilibrium is (a) bubbleless with
`p_t → 0` and `R_t ≥ G` eventually, (b) asymptotically bubbleless and converging to `(k, 0, R)`
with `k ∈ 𝒦*` and `R = f'(k) ∈ [G_d, G]`, or (c) asymptotically bubbly and converging to
`(k, p, G)` with `k = g(k, p)`, `p > 0`. (`LongRunOutcome` states the JET version, which is
slightly sharper.) -/
theorem lemma_A_2 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D)) {k p : ℕ → ℝ} (h : IsSystemPath F G s D K₀ k p) :
    LongRunOutcome F G s D k p :=
  IsSystemPath.longRun hc hD hK₀ h hd

/-- **Lemma A.3 (uniqueness of bubbleless and asymptotically bubbly equilibria).** -/
theorem lemma_A_3 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D)) :
    (∀ k p k' p', IsSystemPath F G s D K₀ k p → IsSystemPath F G s D K₀ k' p' →
      IsBubbleless (pathR F k) D (pathP G p) → IsBubbleless (pathR F k') D (pathP G p') →
      k' = k ∧ p' = p) ∧
    (∀ k p k' p', IsSystemPath F G s D K₀ k p → IsSystemPath F G s D K₀ k' p' →
      IsAsymptoticallyBubbly F G D k p → IsAsymptoticallyBubbly F G D k' p' →
      k' = k ∧ p' = p) :=
  ⟨fun _ _ k' p' h h' hb hb' => (IsSystemPath.bubbleless_unique hc hD h hb).2 k' p' h' hb',
    fun _ _ k' p' h h' hab hab' =>
      (IsSystemPath.asymptoticallyBubbly_unique hc hD hK₀ h hd hab).2 k' p' h' hab'⟩

/-- **Lemma A.4 (uniqueness of equilibrium).** If `f'(k) < G_d` for all `k ∈ 𝒦*`, the
equilibrium is unique, and it is either bubbleless with `(k_t, p_t, R_t) → (0, 0, ∞)` or
asymptotically bubbly. (The JET version identifies the bubbleless case as capital
collapse.) -/
theorem lemma_A_4 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D))
    (hnec : ∀ k ∈ steadyStates F G s, RateBelowGd D (perWorker' F k)) :
    CapitalCollapse F G s D K₀ ∨ BubbleNecessity F G s D K₀ :=
  collapse_or_bubble' hc hD hK₀ hd hnec

/-- **Lemma A.5.** Under the hypotheses of Lemma A.4, if the equilibrium from `k_0` is
asymptotically bubbly, so is the equilibrium from any `k_0' > k_0`. -/
theorem lemma_A_5 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t)
    (hd : Summable (detD G D))
    (hnec : ∀ k ∈ steadyStates F G s, RateBelowGd D (perWorker' F k)) {K₀' : ℝ}
    (hK₀ : 0 < K₀) (hlt : K₀ < K₀') (hBN : BubbleNecessity F G s D K₀) :
    BubbleNecessity F G s D K₀' :=
  bubbleNecessity_mono hc hD hd hnec hK₀ hlt hBN

/-- The price of a bubbleless equilibrium is small when dividends are small and interest
rates exceed `R̂ > G` from date `t₀ + 1` on: `p_{t₀} ≤ δ G/(R̂ - G)`. -/
lemma p_le_of_bubbleless (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
    (h : IsSystemPath F G s D K₀ k p) (hb : IsBubbleless (pathR F k) D (pathP G p))
    {δ Rh : ℝ} (hRh : G < Rh) {t₀ : ℕ} (hdδ : ∀ j, detD G D (t₀ + j + 1) ≤ δ)
    (hR : ∀ j, Rh ≤ pathR F k (t₀ + j + 1)) : p t₀ ≤ δ * G / (Rh - G) := by
  have hG := hc.hG
  have hRh0 : 0 < Rh := hG.trans hRh
  set r := G / Rh with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hRh0).2 hRh
  have hRpos := IsSystemPath.pathR_pos hc h
  have hs := summable_pvTerm hRpos hD (IsSystemPath.noArbitrage hc h)
    (IsSystemPath.pathP_nonneg hc h) t₀
  have hgeo : Summable (fun j : ℕ => δ * r ^ (j + 1)) := by
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (δ * r)
    refine this.congr fun j => ?_
    ring
  have hle : ∀ j, pvTerm (pathR F k) D t₀ j / G ^ t₀ ≤ δ * r ^ (j + 1) := by
    intro j
    rw [IsSystemPath.pvTerm_div_eq hc h]
    have hdisc : Rh ^ (j + 1) ≤ disc (pathR F k) t₀ (j + 1) := by
      have : ∏ _i ∈ range (j + 1), Rh ≤ disc (pathR F k) t₀ (j + 1) :=
        prod_le_prod₀ (fun _ _ => hRh0.le) fun i _ => hR i
      simpa using this
    have h1 : G ^ (j + 1) / disc (pathR F k) t₀ (j + 1) ≤ r ^ (j + 1) := by
      rw [hr, div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdisc
    have h2 := hdδ j
    have h3 : 0 ≤ detD G D (t₀ + j + 1) := div_nonneg (hD _) (pow_pos hG _).le
    have h4 : 0 ≤ G ^ (j + 1) / disc (pathR F k) t₀ (j + 1) :=
      div_nonneg (by positivity) (disc_pos hRpos _ _).le
    calc detD G D (t₀ + j + 1) * (G ^ (j + 1) / disc (pathR F k) t₀ (j + 1))
        ≤ δ * (G ^ (j + 1) / disc (pathR F k) t₀ (j + 1)) := mul_le_mul_of_nonneg_right h2 h4
      _ ≤ δ * r ^ (j + 1) := mul_le_mul_of_nonneg_left h1 (h3.trans h2)
  have htsum : ∑' j : ℕ, δ * r ^ (j + 1) = δ * G / (Rh - G) := by
    rw [show (fun j : ℕ => δ * r ^ (j + 1)) = fun j => δ * r * r ^ j by
      funext j; ring, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, hr]
    have : Rh - G ≠ 0 := by linarith
    field_simp
  calc p t₀ = pathV F G D k t₀ := IsSystemPath.p_eq_pathV hc hb t₀
    _ = ∑' j, pvTerm (pathR F k) D t₀ j / G ^ t₀ := by
        simp only [pathV, fundValue]; rw [tsum_div_const]
    _ ≤ ∑' j : ℕ, δ * r ^ (j + 1) := (hs.div_const _).tsum_le_tsum hle hgeo
    _ = δ * G / (Rh - G) := htsum

/-- **The barrier below `k*`.** There are `κ ∈ (0, k*)` and `p̄ > 0` with
`(κ, p̄) ∈ dom g`, `g(κ, p̄) > κ`, and `f'(κ) > G`. -/
lemma exists_barrier (hc : SystemContext U F G s) {kstar pstar : ℝ} (hks : 0 < kstar)
    (hps : 0 < pstar) (hmem : (kstar, pstar) ∈ gDom F G s)
    (hfix : kstar = gFun F G s kstar pstar) (hGstar : perWorker' F kstar = G) :
    ∃ κ ∈ Ioo 0 kstar, ∃ pb > 0, (κ, pb) ∈ gDom F G s ∧ κ < gFun F G s κ pb ∧
      G < perWorker' F κ := by
  have hgk : kstar < gFun F G s kstar 0 := by
    have := hc.g_strictAnti_p (hc.mem_gDom_zero hks) hmem hps
    linarith
  have hcont : ContinuousAt (fun k => gFun F G s k 0 - k) kstar :=
    ((hc.continuousOn_g_zero.continuousAt (Ioi_mem_nhds hks)).sub continuousAt_id)
  have hev : ∀ᶠ k in 𝓝[<] kstar, 0 < gFun F G s k 0 - k :=
    nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨κ, hκg, hκ⟩ := (hev.and (Ioo_mem_nhdsLT hks)).exists
  have hκ0 : 0 < κ := hκ.1
  have hRh : G < perWorker' F κ := by
    rw [← hGstar]; exact hc.tech.strictAnti hκ0 hks hκ.2
  have hmem0 := hc.mem_gDom_zero (F := F) (s := s) hκ0
  obtain ⟨V, hV, hVsub⟩ := hc.gDom_relOpen hmem0
  have htend : Tendsto (fun q : ℝ => ((κ, q) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[gDom F G s] (κ, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun q : ℝ => ((κ, q) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (κ, 0)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      filter_upwards [this hV, self_mem_nhdsWithin] with q hq hq0
      exact hVsub ⟨hq, hκ0, mem_Ici.2 (le_of_lt (mem_Ioi.1 hq0))⟩
  have hgcont := ((hc.continuousOn_g _ hmem0).tendsto.comp htend)
  have hev2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), κ < gFun F G s κ q :=
    hgcont.eventually (lt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), (κ, q) ∈ gDom F G s :=
    tendsto_nhdsWithin_iff.1 htend |>.2
  obtain ⟨pb, ⟨hpbg, hpbm⟩, hpb0⟩ := ((hev2.and hev3).and self_mem_nhdsWithin).exists
  exact ⟨κ, hκ, pb, hpb0, hpbm, hpbg, hRh⟩

/-- **No capital collapse above the barrier.** Let `κ`, `p̄` be as in `exists_barrier` and
`δ = p̄ (f'(κ) - G)/G`. A bubbleless equilibrium with `k_t → 0` cannot have `k_{t₁} ≥ κ` for a
date `t₁` after which `d_t ≤ δ`. -/
lemma not_collapse (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {κ pb : ℝ} (hκ0 : 0 < κ)
    (hpbm : (κ, pb) ∈ gDom F G s) (hpbg : κ < gFun F G s κ pb) (hRh : G < perWorker' F κ)
    {k p : ℕ → ℝ} (h : IsSystemPath F G s D K₀ k p)
    (hb : IsBubbleless (pathR F k) D (pathP G p)) (hk0 : Tendsto k atTop (𝓝 0)) {t₁ : ℕ}
    (ht₁ : κ ≤ k t₁)
    (hdδ : ∀ t, t₁ < t → detD G D t ≤ pb * (perWorker' F κ - G) / G) : False := by
  have hG := hc.hG
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk0.eventually (gt_mem_nhds hκ0))
  have ht₁N : t₁ ≤ N := by
    by_contra hlt; push Not at hlt
    have := hN t₁ hlt.le; linarith
  set t₀ := Nat.findGreatest (fun t => κ ≤ k t) N with ht₀_def
  have ht₀ : κ ≤ k t₀ := Nat.findGreatest_spec (P := fun t => κ ≤ k t) ht₁N ht₁
  have ht₁₀ : t₁ ≤ t₀ := Nat.le_findGreatest ht₁N ht₁
  have hafter : ∀ t, t₀ < t → k t < κ := by
    intro t ht
    by_cases htN : t ≤ N
    · have := Nat.findGreatest_is_greatest ht htN
      push Not at this; exact this
    · exact hN t (by omega)
  have hR : ∀ j, perWorker' F κ ≤ pathR F k (t₀ + j + 1) := fun j =>
    (hc.tech.strictAnti (h.k_pos _) hκ0 (hafter _ (by omega))).le
  have hpt₀ := p_le_of_bubbleless hc hD h hb hRh (fun j => hdδ _ (by omega)) hR
  have e : pb * (perWorker' F κ - G) / G * G / (perWorker' F κ - G) = pb := by
    have : perWorker' F κ - G ≠ 0 := by linarith
    field_simp
  rw [e] at hpt₀
  have h1 := hc.g_le_of_le hpbm ht₀ (h.p_nonneg t₀) hpt₀
  rw [← h.k_succ t₀] at h1
  have h2 := hafter (t₀ + 1) (by omega)
  linarith

/-- In the bubble necessity case, the unique equilibrium converges to the bubbly steady state
`(k*, p*)`. -/
lemma bubbleNecessity_limit (hc : SystemContext U F G s) {kstar pstar : ℝ} (hks : 0 < kstar)
    (hmem : (kstar, pstar) ∈ gDom F G s) (hfix : kstar = gFun F G s kstar pstar)
    (hGstar : perWorker' F kstar = G) (hBN : BubbleNecessity F G s D K₀) :
    ∃ k p, IsSystemPath F G s D K₀ k p ∧
      (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∧
      IsAsymptoticallyBubbly F G D k p ∧
      Tendsto k atTop (𝓝 kstar) ∧ Tendsto p atTop (𝓝 pstar) := by
  obtain ⟨k, p, h, hu, hab, kl, pl, hkl, hpl, hk, hp, -, -, hf⟩ := hBN
  have hkl' : kl = kstar := hc.tech.strictAnti.injOn hkl hks (hf.trans hGstar.symm)
  subst hkl'
  obtain ⟨hlm, hlfix⟩ := IsSystemPath.limit_fixed hc h hk hkl hp
  have hpl' : pl = pstar := by
    rcases lt_trichotomy pl pstar with hlt | heq | hgt
    · have := hc.g_strictAnti_p hlm hmem hlt; linarith
    · exact heq
    · have := hc.g_strictAnti_p hmem hlm hgt; linarith
  subst hpl'
  exact ⟨k, p, h, hu, hab, hk, hp⟩

/-- **Theorem 1 (bubble necessity with small dividends).** Suppose the assumptions of the
JET model hold and there is a bubbly steady state `(k*, p*)`: `k*, p* > 0`, `k* = g(k*, p*)`,
`f'(k*) = G`. Then there are `κ ∈ (0, k*)` and `δ > 0` such that the following holds for all
dividends `D_t ≥ 0` with `∑ d_t < ∞` and `f'(k) < G_d` for all `k ∈ 𝒦*`: if `k_0 ≥ κ` and
`d_t ≤ δ` for all `t ≥ 1`, there is a unique equilibrium, which is asymptotically bubbly and
converges to `(k*, p*)`.

No second derivatives are needed; see the module docstring for the proof. -/
theorem theorem_1 (hc : SystemContext U F G s) {kstar pstar : ℝ} (hks : 0 < kstar)
    (hps : 0 < pstar) (hmem : (kstar, pstar) ∈ gDom F G s)
    (hfix : kstar = gFun F G s kstar pstar) (hGstar : perWorker' F kstar = G) :
    ∃ κ ∈ Ioo 0 kstar, ∃ δ > 0, ∀ (D : ℕ → ℝ) (K₀ : ℝ), (∀ t, 0 ≤ D t) →
      Summable (detD G D) → (∀ k ∈ steadyStates F G s, RateBelowGd D (perWorker' F k)) →
      κ ≤ K₀ → (∀ t, 1 ≤ t → detD G D t ≤ δ) →
      ∃ k p, IsSystemPath F G s D K₀ k p ∧
        (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∧
        IsAsymptoticallyBubbly F G D k p ∧
        Tendsto k atTop (𝓝 kstar) ∧ Tendsto p atTop (𝓝 pstar) := by
  have hG := hc.hG
  obtain ⟨κ, hκ, pb, hpb0, hpbm, hpbg, hRh⟩ := exists_barrier hc hks hps hmem hfix hGstar
  refine ⟨κ, hκ, pb * (perWorker' F κ - G) / G, by have := sub_pos.2 hRh; positivity, ?_⟩
  intro D K₀ hD hd hnec hK hdδ
  have hK₀ : 0 < K₀ := hκ.1.trans_le hK
  rcases collapse_or_bubble' hc hD hK₀ hd hnec with ⟨k, p, h, -, hb, hk0, -⟩ | hBN
  · exact (not_collapse hc hD hκ.1 hpbm hpbg hRh h hb hk0 (t₁ := 0) (by rw [h.k_zero]; exact hK)
      fun t ht => hdδ t ht).elim
  · exact bubbleNecessity_limit hc hks hmem hfix hGstar hBN

/-- One step forward: for every `κ'`, there is `W` such that `k_t ≥ W` implies
`k_{t+1} > κ'` in every equilibrium. It uses `s(w, R) → ∞` as `w → ∞` and `ω(k) → ∞` as
`k → ∞`. If `k_{t+1} ≤ κ'`, then `R_{t+1} ≥ f'(κ')`, so the price `p_t` is bounded by
`G (ω(κ') + ∑ d)/f'(κ')`, while saving `s(ω(k_t), R_{t+1}) ≥ s(ω(k_t), f'(κ'))` is large. -/
lemma exists_step (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hd : Summable (detD G D))
    (hs : ∀ R, 0 < R → Tendsto (fun w => s w R) atTop atTop)
    (hω : Tendsto (wageFn F) atTop atTop) (κ' : ℝ) :
    ∃ W, ∀ K₀ (k p : ℕ → ℝ), IsSystemPath F G s D K₀ k p → ∀ t, W ≤ k t → κ' < k (t + 1) := by
  have hG := hc.hG
  rcases le_or_gt κ' 0 with hκ' | hκ'
  · exact ⟨0, fun _ k p h t _ => hκ'.trans_lt (h.k_pos _)⟩
  set Rk := perWorker' F κ' with hRk
  have hRk0 : 0 < Rk := hc.tech.neo.perWorker'_pos hκ'
  set B := G * (wageFn F κ' + ∑' j, detD G D j) / Rk with hB
  obtain ⟨W, hW⟩ := eventually_atTop.1
    (((hs Rk hRk0).comp hω).eventually_gt_atTop (G * κ' + B))
  refine ⟨W, fun K₀ k p h t ht => ?_⟩
  by_contra hle
  push Not at hle
  have hdn : ∀ j, 0 ≤ detD G D j := fun j => div_nonneg (hD j) (pow_pos hG j).le
  -- saving at `t`
  have hres : ∀ t, G * k (t + 1) + p t = s (wageFn F (k t)) (perWorker' F (k (t + 1))) := by
    intro t
    have hr := hc.resid_g (h.mem t)
    rw [← h.k_succ t] at hr
    simp only [gResid] at hr
    linarith
  have hk1 := h.k_pos (t + 1)
  have hs1 : s (wageFn F (k t)) Rk ≤ s (wageFn F (k t)) (perWorker' F (k (t + 1))) :=
    hc.s_perWorker'_anti (hc.tech.neo.wageFn_pos (h.k_pos t)) hk1 hle
  -- `p_{t+1} < ω(k_{t+1}) ≤ ω(κ')`
  have hp1 : p (t + 1) < wageFn F κ' := by
    have e := hres (t + 1)
    have := hc.s_lt (hc.tech.neo.wageFn_pos hk1) (hc.tech.neo.perWorker'_pos (h.k_pos (t + 2)))
    have := h.k_pos (t + 2)
    have hw := hc.wageFn_strictMono.monotoneOn hk1 hκ' hle
    nlinarith
  -- `f'(κ') p_t ≤ G (p_{t+1} + d_{t+1})`
  have hRle : Rk ≤ perWorker' F (k (t + 1)) := hc.tech.strictAnti.antitoneOn hk1 hκ' hle
  have hpt : Rk * p t ≤ G * (wageFn F κ' + ∑' j, detD G D j) := by
    have e := h.p_succ t
    have hdt : detD G D (t + 1) ≤ ∑' j, detD G D j := hd.le_tsum (t + 1) fun j _ => hdn j
    have e' : perWorker' F (k (t + 1)) * p t = G * (p (t + 1) + detD G D (t + 1)) := by
      rw [e]; simp only [detD]; field_simp; ring
    have := mul_le_mul_of_nonneg_right hRle (h.p_nonneg t)
    nlinarith
  have hpB : p t ≤ B := by
    rw [hB, le_div_iff₀ hRk0]; linarith
  have := hW (k t) ht
  simp only [Function.comp] at this
  have := hres t
  nlinarith

/-- **Theorem 2 (bubble necessity with arbitrary dividends).** Let everything be as in
Theorem 1, and suppose `ω(k) → ∞` as `k → ∞` and `s(w, R) → ∞` as `w → ∞` for every `R > 0`.
Then there is `κ > 0` such that for every `k_0 ≥ κ` there is a unique equilibrium, which is
asymptotically bubbly and converges to `(k*, p*)`.

The comment assumes that `ω` has range `(0, ∞)` and that `U_1/U_2 → 0` as `c^y → ∞`, and
derives `s(w, R) → ∞` from the first-order condition. We assume `s(w, R) → ∞` directly. The
proof also differs: instead of going backward from date `T` with the inverse of
`k ↦ s(ω(k), R)`, we go forward. A large `k_0` keeps `k_t ≥ κ` up to the date `T` after which
`d_t ≤ δ` (`exists_step`), and then `not_collapse` applies. -/
theorem theorem_2 (hc : SystemContext U F G s) {kstar pstar : ℝ} (hks : 0 < kstar)
    (hps : 0 < pstar) (hmem : (kstar, pstar) ∈ gDom F G s)
    (hfix : kstar = gFun F G s kstar pstar) (hGstar : perWorker' F kstar = G)
    (hs : ∀ R, 0 < R → Tendsto (fun w => s w R) atTop atTop)
    (hω : Tendsto (wageFn F) atTop atTop) (hD : ∀ t, 0 ≤ D t) (hd : Summable (detD G D))
    (hnec : ∀ k ∈ steadyStates F G s, RateBelowGd D (perWorker' F k)) :
    ∃ κ > 0, ∀ K₀, κ ≤ K₀ →
      ∃ k p, IsSystemPath F G s D K₀ k p ∧
        (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∧
        IsAsymptoticallyBubbly F G D k p ∧
        Tendsto k atTop (𝓝 kstar) ∧ Tendsto p atTop (𝓝 pstar) := by
  have hG := hc.hG
  obtain ⟨κ, hκ, pb, hpb0, hpbm, hpbg, hRh⟩ := exists_barrier hc hks hps hmem hfix hGstar
  have hκ0 := hκ.1
  set δ := pb * (perWorker' F κ - G) / G with hδ
  have hδ0 : 0 < δ := by have := sub_pos.2 hRh; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.tendsto_atTop_zero.eventually (gt_mem_nhds hδ0))
  choose W hW using exists_step hc hD hd hs hω
  -- thresholds `θ_0 = κ`, `θ_{n+1} = max κ (W θ_n)`
  let θ : ℕ → ℝ := fun n => Nat.rec κ (fun _ x => max κ (W x)) n
  have hθ0 : θ 0 = κ := rfl
  have hθs : ∀ n, θ (n + 1) = max κ (W (θ n)) := fun n => rfl
  have hθκ : ∀ n, κ ≤ θ n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => rw [hθs]; exact le_max_left _ _
  refine ⟨θ T, hκ0.trans_le (hθκ T), fun K₀ hK => ?_⟩
  have hK₀ : 0 < K₀ := (hκ0.trans_le (hθκ T)).trans_le hK
  rcases collapse_or_bubble' hc hD hK₀ hd hnec with ⟨k, p, h, -, hb, hk0, -⟩ | hBN
  · exfalso
    have hup : ∀ n, n ≤ T → θ (T - n) ≤ k n := by
      intro n
      induction n with
      | zero => intro _; rw [h.k_zero]; simpa using hK
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have e : T - n = T - (n + 1) + 1 := by omega
        rw [e, hθs] at h1
        exact (hW (θ (T - (n + 1))) K₀ k p h n ((le_max_right _ _).trans h1)).le
    have hkT : κ ≤ k T := by have := hup T le_rfl; simpa [hθ0] using this
    exact not_collapse hc hD hκ0 hpbm hpbg hRh h hb hk0 hkT fun t ht => (hT t ht.le).le
  · exact bubbleNecessity_limit hc hks hmem hfix hGstar hBN

end Tirole.ECMA
