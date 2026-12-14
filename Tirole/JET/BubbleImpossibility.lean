import Tirole.JET.Monotonicity
import Tirole.Common.BubbleCharacterization

/-!
# Impossibility of bubbles

JET paper, the two lemmas on the impossibility of bubbles.

* `IsSystemPath.isBubbleless_of_not_summable` (impossibility I): if `∑ d_t = ∞`, where
  `d_t = D_t / G^t`, every equilibrium is bubbleless. Proof: `p_t ≤ p̄` for some `p̄`; since
  `d_t > 0` infinitely often and `p_t = 0` is absorbing, `p_t > 0` for all `t`; then
  `∑ D_t / P_t = ∑ d_t / p_t ≥ ∑ d_t / p̄ = ∞`, so the bubble characterization applies.
* `IsSystemPath.unique_bubbleless_limsup` (impossibility II, Lemma 2.3 of Pham and Toda,
  2026): if `k̄ = limsup k_t` satisfies `f'(k̄) > G`, the equilibrium is unique and
  bubbleless. The case `k̄ = 0` is included: then `f'(k̄) = ∞` by the Inada condition. It
  reduces to `IsSystemPath.unique_bubbleless`.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

namespace IsSystemPath

variable (hc : SystemContext U F G s) {k p : ℕ → ℝ}
include hc

/-- If the price hits zero, it stays at zero and all later dividends are zero. -/
lemma p_zero_absorbing (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p) {t₀ : ℕ}
    (h0 : p t₀ = 0) (n : ℕ) : p (t₀ + n) = 0 ∧ D (t₀ + n + 1) = 0 := by
  have hG := hc.hG
  have step : ∀ t, p t = 0 → p (t + 1) = 0 ∧ D (t + 1) = 0 := by
    intro t ht
    have e := h.p_succ t
    rw [ht, mul_zero, zero_div, zero_sub] at e
    have h1 := h.p_nonneg (t + 1)
    have h2 := div_nonneg (hD (t + 1)) (pow_pos hG (t + 1)).le
    have h3 : D (t + 1) / G ^ (t + 1) = 0 := by linarith
    refine ⟨by linarith, ?_⟩
    rcases div_eq_zero_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (pow_pos hG _).ne'
  have hp : ∀ n, p (t₀ + n) = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (step _ ih).1
  exact ⟨hp n, (step _ (hp n)).2⟩

/-- **Impossibility of bubbles, I.** If `∑ D_t / G^t = ∞`, the equilibrium is bubbleless. -/
theorem isBubbleless_of_not_summable (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (h : IsSystemPath F G s D K₀ k p) (hd : ¬ Summable (fun t => D t / G ^ t)) :
    IsBubbleless (pathR F k) D (pathP G p) := by
  have hG := hc.hG
  -- `p_t ≤ M`
  obtain ⟨M₀, hM₀⟩ := pathP_le hc hK₀ h
  set M := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpM : ∀ t, p t ≤ M := fun t => by
    have h1 := hM₀ t
    simp only [pathP] at h1
    have h2 : p t ≤ M₀ := by
      have := pow_pos hG t
      nlinarith
    exact h2.trans (le_max_left _ _)
  -- `p_t > 0`
  have hppos : ∀ t, 0 < p t := by
    intro t
    rcases (h.p_nonneg t).lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    apply hd
    rw [← summable_nat_add_iff (t + 1)]
    have : (fun n => D (n + (t + 1)) / G ^ (n + (t + 1))) = fun _ => 0 := by
      funext n
      rw [show n + (t + 1) = t + n + 1 by ring,
        (p_zero_absorbing hc hD h heq.symm n).2, zero_div]
    rw [this]
    exact summable_zero
  have hP : ∀ t, 0 < pathP G p t := fun t => mul_pos (pow_pos hG t) (hppos t)
  refine (isBubbleless_iff_not_summable (pathR_pos hc h) hD (noArbitrage hc h) hP).2 ?_
  intro hs
  apply hd
  -- `d_t / M ≤ D_t / P_t`
  have hle : ∀ t, D t / G ^ t / M ≤ D t / pathP G p t := fun t => by
    simp only [pathP]
    rw [← div_div]
    exact div_le_div_of_nonneg_left (div_nonneg (hD t) (pow_pos hG t).le) (hppos t) (hpM t)
  have hs' : Summable (fun t => D t / G ^ t / M) :=
    Summable.of_nonneg_of_le (fun t => div_nonneg (div_nonneg (hD t) (pow_pos hG t).le)
      hMpos.le) hle hs
  have := hs'.mul_left M
  refine this.congr fun t => ?_
  field_simp

/-- **Impossibility of bubbles, II** (Lemma 2.3 of Pham and Toda, 2026). Let
`k̄ = limsup k_t`. If `k̄ = 0`, or `k̄ > 0` and `f'(k̄) > G`, then the equilibrium is
bubbleless and it is the only equilibrium. -/
theorem unique_bubbleless_limsup (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (h : IsSystemPath F G s D K₀ k p)
    (hlim : limsup k atTop = 0 ∨ (0 < limsup k atTop ∧ G < perWorker' F (limsup k atTop))) :
    IsBubbleless (pathR F k) D (pathP G p) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p := by
  -- `k_t` is bounded above
  set r := ReducedEquilibrium.ofSystemPath hc h
  obtain ⟨Mk, hMk⟩ := r.k_bdd hc.hG hc.tech hK₀
  have hbdd : IsBoundedUnder (· ≤ ·) atTop k :=
    isBoundedUnder_of ⟨Mk, fun t => by
      have := hMk t
      rwa [ReducedEquilibrium.ofSystemPath_k] at this⟩
  -- find `k̂ > limsup k_t` with `f'(k̂) > G`
  obtain ⟨kh, hkh, hGkh⟩ : ∃ kh, limsup k atTop < kh ∧ G < perWorker' F kh := by
    rcases hlim with h0 | ⟨hpos, hG'⟩
    · have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), G < perWorker' F x :=
        hc.tech.inada.eventually (eventually_gt_atTop G)
      obtain ⟨x, hx, hx0⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨x, h0 ▸ hx0, hx⟩
    · have hev : ∀ᶠ x in 𝓝 (limsup k atTop), G < perWorker' F x :=
        (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds hpos)).eventually
          (lt_mem_nhds hG')
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨limsup k atTop + ε / 2, by linarith, hball ?_⟩
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
  have hev : ∀ᶠ t in atTop, k t ≤ kh :=
    (eventually_lt_of_limsup_lt hkh hbdd).mono fun t ht => ht.le
  exact unique_bubbleless hc hD hK₀ h hGkh hev

end IsSystemPath

end Tirole.JET
