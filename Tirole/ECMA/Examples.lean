import Tirole.ECMA.Theorem1
import Tirole.ECMA.ResourceCurse
import Tirole.JET.TechnologyExamples
import Tirole.JET.Continuum

/-!
# Examples 2 and 3 of Pham and Toda (2026)

Both examples use the economy of Proposition 1: log utility, so `s(w, R) = β w`, and
`F(K, L) = A K log(1 + L/K)`, so `ω(k) = A k/(1 + k)`. They are stated on the JET model.

* `example_2` (importance of the initial condition): with `D_t = D G_d^t` and `D` small, there
  is a threshold `κ ∈ (0, k_b*)`: capital collapses if `k_0 < κ`, and the equilibrium is
  asymptotically bubbly and converges to `(k_b*, p_b*)` if `k_0 > κ`. The equilibrium is
  unique for every `k_0`.
* `example_3` (large dividends imply the resource curse): for any `k_0 > 0`, if
  `D_t ≥ D G_d^t` with `D` large enough, every equilibrium has `k_t ≤ k_0 r^t/(t+1)`
  (`r = G_d/G`), so `k_t → 0`.

The comment proves Example 2 with Theorem 3 of Pham and Toda (working paper). We use the
JET threshold theorem `collapse_bubble_threshold`, Theorem 1, and Proposition 1.
-/

open Set Filter Topology Real

namespace Tirole.ECMA

open Tirole.JET

variable {G β A Gd : ℝ}

/-- `D_t = D₀ G_d^t` with `D₀ > 0` has `R < G_d` whenever `R < G_d`. -/
lemma rateBelowGd_geom {D₀ R : ℝ} (hD₀ : 0 < D₀) (hR : 0 < R) (hRG : R < Gd) :
    RateBelowGd (fun t => D₀ * Gd ^ t) R := by
  have hGd : 0 < Gd := hR.trans hRG
  set c := (R + Gd) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcG : c < Gd := by rw [hc]; linarith
  refine ⟨c, by rw [hc]; linarith, Eventually.frequently ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hc0 hGd).le
    ((div_lt_one hGd).2 hcG)).eventually (gt_mem_nhds hD₀)
  filter_upwards [h] with t ht
  have hGt := pow_pos hGd t
  rw [div_pow, div_lt_iff₀ hGt] at ht
  exact ht

lemma summable_detD_geom (hG : 0 < G) (hGd : 0 < Gd) (hGdG : Gd < G) (D₀ : ℝ) :
    Summable (detD G fun t => D₀ * Gd ^ t) := by
  have e : detD G (fun t => D₀ * Gd ^ t) = fun t => D₀ * (Gd / G) ^ t := by
    funext t; simp only [detD, div_pow]; ring
  rw [e]
  exact (summable_geometric_of_lt_one (div_pos hGd hG).le ((div_lt_one hG).2 hGdG)).mul_left D₀

/-- **Example 2 (importance of the initial condition).** Consider the economy of
Proposition 1 with `D_t = D G_d^t`. There is a bubbly steady state `(k_b*, p_b*)` with
`f'(k_b*) = G` and `k_b* < k_f* = βA/G - 1`. If `D > 0` is small enough, there is
`κ ∈ (0, k_b*)` such that for every `k_0 > 0` the equilibrium is unique, capital collapses
if `k_0 < κ`, and the equilibrium is asymptotically bubbly and converges to `(k_b*, p_b*)` if
`k_0 > κ`. -/
theorem example_2 (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hGd : 0 < Gd) (hGdG : Gd < G)
    (hA : max (2 * G / β) ((G / β) ^ 2 / Gd) ≤ A) :
    ∃ kb pb, 0 < kb ∧ 0 < pb ∧ perWorker' (cexF A) kb = G ∧
      (kb, pb) ∈ gDom (cexF A) G (fun w _ => β * w) ∧
      kb = gFun (cexF A) G (fun w _ => β * w) kb pb ∧ kb < β * A / G - 1 ∧
      ∃ δ > 0, ∀ D₀, 0 < D₀ → D₀ ≤ δ →
        ∃ κ, 0 < κ ∧ κ < kb ∧ ∀ K₀, 0 < K₀ →
          (CapitalCollapse (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀ ∨
            BubbleNecessity (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀) ∧
          (K₀ < κ → CapitalCollapse (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀) ∧
          (κ < K₀ → ∃ k p,
            IsSystemPath (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀ k p ∧
            (∀ k' p', IsSystemPath (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀
              k' p' → k' = k ∧ p' = p) ∧
            IsAsymptoticallyBubbly (cexF A) G (fun t => D₀ * Gd ^ t) k p ∧
            Tendsto k atTop (𝓝 kb) ∧ Tendsto p atTop (𝓝 pb)) := by
  have hA0 : 0 < A := by
    have : 0 < 2 * G / β := by positivity
    exact this.trans_le ((le_max_left _ _).trans hA)
  have hc := logSystemContext hβ0 hβ1 hA0 hG
  -- the fundamental steady state `k_f* = βA/G - 1`, with `f'(k_f*) < G_d`
  obtain ⟨-, hkf, hf⟩ := prop1_i_jet hG hβ0 hβ1 hGd hA
  set kf := β * A / G - 1 with hkf_def
  have hsteady : steadyStates (cexF A) G (fun w _ => β * w) = {kf} := by
    ext k
    rw [cex_mem_steadyStates_iff hβ0 hβ1 hA0 hG, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hkf, h⟩⟩
  -- the bubbly steady state
  obtain ⟨kb, hkb0, hkbG⟩ := IsSystemPath.exists_kG hc
  have hkbf : kb < kf := by
    by_contra hle; push Not at hle
    have := hc.tech.strictAnti.antitoneOn hkf hkb0 hle
    linarith
  have hgkb : kb < gFun (cexF A) G (fun w _ => β * w) kb 0 := by
    have e := cex_gFun_zero hβ0 hβ1 hA0 hG hkb0
    have h1 : 0 < 1 + kb := by linarith
    have hlt : G * (1 + kb) < β * A := by
      have : kb + 1 < β * A / G := by linarith
      rw [lt_div_iff₀ hG] at this
      linarith
    have : G * kb < β * (A * (kb / (1 + kb))) := by
      rw [show β * (A * (kb / (1 + kb))) = kb * (β * A) / (1 + kb) by field_simp,
        lt_div_iff₀ h1]
      nlinarith
    rw [← e] at this
    exact lt_of_mul_lt_mul_left this hG.le
  obtain ⟨hpb, hpbm, hpbfix⟩ := hc.stationaryPrice_pos hkb0 hgkb
  set pb := stationaryPrice (cexF A) G (fun w _ => β * w) kb
  refine ⟨kb, pb, hkb0, hpb, hkbG, hpbm, hpbfix, hkbf, ?_⟩
  -- Theorem 1 gives `κ₁ < k_b*` and `δ`
  obtain ⟨κ₁, hκ₁, δ, hδ, H1⟩ := theorem_1 hc hkb0 hpb hpbm hpbfix hkbG
  refine ⟨δ, hδ, fun D₀ hD₀ hD₀δ => ?_⟩
  set D : ℕ → ℝ := fun t => D₀ * Gd ^ t with hD_def
  have hD : ∀ t, 0 ≤ D t := fun t => by simp only [D]; positivity
  have hsum := summable_detD_geom hG hGd hGdG D₀
  have hnec : ∀ k ∈ steadyStates (cexF A) G (fun w _ => β * w),
      RateBelowGd D (perWorker' (cexF A) k) := by
    intro k hk
    rw [hsteady, mem_singleton_iff] at hk
    rw [hk]
    exact rateBelowGd_geom hD₀ (hc.tech.neo.perWorker'_pos hkf) hf
  have hsmall : ∀ t, 1 ≤ t → detD G D t ≤ δ := by
    intro t _
    have e : detD G D t = D₀ * (Gd / G) ^ t := by simp only [detD, D, div_pow]; ring
    rw [e]
    have : (Gd / G) ^ t ≤ 1 := pow_le_one₀ (div_pos hGd hG).le ((div_lt_one hG).2 hGdG).le
    nlinarith
  -- Proposition 1: capital collapses for small `k_0`
  obtain ⟨-, -, -, κc, hκc, hCC⟩ := cex_example_collapse hG hβ0 hβ1 hGd hGdG hD₀ hA
  -- the JET threshold
  obtain ⟨κE, hκE0, hκE⟩ := collapse_bubble_threshold hc hD hsum hnec
  have hle : κE ≤ (κ₁ : EReal) := by
    by_contra hlt; push Not at hlt
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hx1' : κ₁ < x := EReal.coe_lt_coe_iff.1 hx1
    have hx0 : 0 < x := hκ₁.1.trans hx1'
    obtain ⟨k, p, h, -, -, hk0, -⟩ := (hκE x hx0).1 hx2
    obtain ⟨k', p', h', hu', -, hk', -⟩ := H1 D x hD hsum hnec hx1'.le hsmall
    obtain ⟨rfl, rfl⟩ := hu' k p h
    exact hkb0.ne (tendsto_nhds_unique hk0 hk')
  have hpos : 0 < κE := by
    by_contra hle0; push Not at hle0
    have hlt : κE < (κc : EReal) := lt_of_le_of_lt hle0 (EReal.coe_pos.2 hκc)
    exact (trichotomy_exclusive (F := cexF A)).1 ⟨hCC κc hκc le_rfl, (hκE κc hκc).2 hlt⟩
  have hne_top : κE ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top κ₁) hle
  have hne_bot : κE ≠ ⊥ := ne_bot_of_gt hpos
  have hκE_eq : ((κE.toReal : ℝ) : EReal) = κE := EReal.coe_toReal hne_top hne_bot
  refine ⟨κE.toReal, ?_, ?_, fun K₀ hK₀ => ⟨collapse_or_bubble' hc hD hK₀ hsum hnec,
    fun hlt => (hκE K₀ hK₀).1 ?_, fun hlt => ?_⟩⟩
  · rw [← hκE_eq] at hpos; exact EReal.coe_pos.1 hpos
  · rw [← hκE_eq] at hle; exact (EReal.coe_le_coe_iff.1 hle).trans_lt hκ₁.2
  · rw [← hκE_eq]; exact EReal.coe_lt_coe_iff.2 hlt
  · have hBN := (hκE K₀ hK₀).2 (by rw [← hκE_eq]; exact EReal.coe_lt_coe_iff.2 hlt)
    exact bubbleNecessity_limit hc hkb0 hpbm hpbfix hkbG hBN

/-- **Example 3 (large dividends imply the resource curse).** Consider the economy of
Proposition 1 (any `A > 0`) and let `r = G_d/G`. For every `k_0 > 0` there is `D̄ > 0` such
that, if `D_t ≥ D G_d^t` with `D ≥ D̄`, every equilibrium satisfies `k_t ≤ k_0 r^t/(t+1)`
for all `t`, so `(k_t, p_t) → (0, 0)`. -/
theorem example_3 (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hGd : 0 < Gd)
    (hGdG : Gd < G) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ Dbar > 0, ∀ D₀, Dbar ≤ D₀ → ∀ D : ℕ → ℝ, (∀ t, D₀ * Gd ^ t ≤ D t) →
      ∀ k p, IsSystemPath (cexF A) G (fun w _ => β * w) D K₀ k p →
        (∀ t, k t ≤ K₀ * (Gd / G) ^ t / (t + 1)) ∧
          Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  have hc := logSystemContext hβ0 hβ1 hA hG
  set r := Gd / G with hr
  have hr0 : 0 < r := div_pos hGd hG
  set C := K₀ / r with hC
  have hC0 : 0 < C := div_pos hK₀ hr0
  set L := |log (2 / C)| + 1 + 2 * log (1 / r) with hL
  refine ⟨max 1 (L * (A ^ 2 * C) / G), by positivity, fun D₀ hD₀ D hDD k p h => ?_⟩
  have hD₀0 : 0 < D₀ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hD₀)
  have haL : L ≤ G * D₀ * r / (A ^ 2 * C) / r ^ 1 := by
    have e : G * D₀ * r / (A ^ 2 * C) / r ^ 1 = G * D₀ / (A ^ 2 * C) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have := (le_max_right _ _).trans hD₀
    rw [div_le_iff₀ hG] at this
    linarith
  have hres : ∀ t, G * k (t + 1) + p t = β * wageFn (cexF A) (k t) := by
    intro t
    have hr' := hc.resid_g (h.mem t)
    rw [← h.k_succ t] at hr'
    simp only [gResid] at hr'
    linarith
  obtain ⟨hall, hk, hp⟩ := resource_curse_of hA hG hGd hGdG hD₀0 hC0 le_rfl haL k p (detD G D)
    (fun t => by
      simp only [detD]
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hDD t) (pow_pos hG t).le)
    h.k_pos h.p_nonneg
    (fun t => by
      rw [hres t, cex_wageFn (h.k_pos t)]
      have : 0 ≤ A * (k t / (1 + k t)) := by have := h.k_pos t; positivity
      nlinarith)
    (fun t => by
      rw [h.p_succ t, cex_perWorker' (h.k_pos (t + 1))]
      simp only [detD]
      ring)
    (by
      rw [h.k_zero, ← hr]
      simp only [curseSeq, hC]
      field_simp
      simp)
  refine ⟨fun t => ?_, hk, hp⟩
  have := hall t
  simp only [curseSeq, hC, ← hr] at this
  rw [pow_add, pow_one] at this
  convert this using 1
  push_cast
  field_simp

end Tirole.ECMA
