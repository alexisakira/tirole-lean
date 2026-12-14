import Tirole.JET.Monotonicity

/-!
# Lemmas 2.1, 2.2, and 2.3 of Pham and Toda (2026)

These lemmas are stated on the JET model (the stationary economy of
`Tirole/JET/Stationary.lean`). Their assumptions are the ones of the JET paper, which
spell out Assumption 1 of the comment (`SystemContext`):

* `G > 0`; `F` is neoclassical with `f'(0) = ∞`, `f'(∞) < G`, and `f'` strictly decreasing;
* `U` is a utility function and `s` its saving function, strictly increasing in `w` and
  increasing in `R`.

The comment states Lemma 2.1 with derivatives (`g_k > 0`, `g_p < 0`). We prove the
derivative-free form: `g` is strictly increasing in `k` and strictly decreasing in `p`.
-/

open Set Filter Topology

namespace Tirole.ECMA

open Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- **Lemma 2.1 (equilibrium system).** The equation `G x + p = s(f(k) - k f'(k), f'(x))`
has at most one solution `x = g(k, p) > 0`; `g` is strictly increasing in `k` and strictly
decreasing in `p`; and an equilibrium exists if and only if the system
`k_{t+1} = g(k_t, p_t)`, `p_{t+1} = f'(k_{t+1}) p_t / G - d_{t+1}` has a solution
(`ReducedEquilibrium.isSystemPath` and `ReducedEquilibrium.ofSystemPath` give the
correspondence). -/
theorem lemma_2_1 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) :
    (∀ k p x y, 0 < k → 0 < x → 0 < y → gResid F G s x k p = 0 → gResid F G s y k p = 0 →
      x = y) ∧
    (∀ k k' p, (k, p) ∈ gDom F G s → (k', p) ∈ gDom F G s → k < k' →
      gFun F G s k p < gFun F G s k' p) ∧
    (∀ k p p', (k, p) ∈ gDom F G s → (k, p') ∈ gDom F G s → p < p' →
      gFun F G s k p' < gFun F G s k p) ∧
    (Nonempty (Equilibrium (Economy.stationary U F G D) K₀) ↔
      ∃ k p, IsSystemPath F G s D K₀ k p) :=
  ⟨fun _ _ _ _ hk hx hy => hc.root_unique hk hx hy,
    fun _ _ _ h h' hlt => hc.g_strictMono_k h h' hlt,
    fun _ _ _ h h' hlt => hc.g_strictAnti_p h h' hlt,
    nonempty_equilibrium_iff_systemPath hc hD hK₀⟩

/-- **Lemma 2.2 (equilibrium monotonicity).** The set of equilibrium initial prices is an
interval. If `p_0 < p_0'`, then for all `t ≥ 1`: `k_t > k_t'`, `p_t < p_t'`, `R_t < R_t'`,
`w_t > w_t'`, `V_t ≥ V_t'`, and `B_t < B_t'` (equivalently `v_t ≥ v_t'`, `b_t < b_t'`
after dividing by `G^t`). -/
theorem lemma_2_2 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) :
    (∀ k₁ p₁ k₂ p₂ q, IsSystemPath F G s D K₀ k₁ p₁ → IsSystemPath F G s D K₀ k₂ p₂ →
      p₁ 0 ≤ q → q ≤ p₂ 0 → ∃ k p, IsSystemPath F G s D K₀ k p ∧ p 0 = q) ∧
    (∀ k p k' p', IsSystemPath F G s D K₀ k p → IsSystemPath F G s D K₀ k' p' →
      p 0 < p' 0 → ∀ t, 1 ≤ t →
        k' t < k t ∧ p t < p' t ∧ pathR F k t < pathR F k' t ∧
        wageFn F (k' t) < wageFn F (k t) ∧
        fundValue (pathR F k') D t ≤ fundValue (pathR F k) D t ∧
        pathP G p t - fundValue (pathR F k) D t < pathP G p' t - fundValue (pathR F k') D t) := by
  refine ⟨fun k₁ p₁ k₂ p₂ q h₁ h₂ hq₁ hq₂ =>
    ⟨_, _, exists_systemPath_between hc h₁ h₂ hq₁ hq₂, rfl⟩, ?_⟩
  intro k p k' p' h h' h0 t ht
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact ⟨(h.mono hc h' h0).2 n, ((h.mono hc h' h0).1 _).2, h.mono_R hc h' h0 n,
    h.mono_w hc h' h0 n, h.mono_V hc hD h' h0 _, h.mono_B hc hD h' h0 _⟩

/-- **Lemma 2.3 (unique, bubbleless equilibrium).** Let `(k_t, p_t)` be an equilibrium
and suppose that `k_t ≤ k̂` for all large `t`, where `f'(k̂) > G`. (The comment assumes
`f'(k̄) > G` with `k̄ = limsup k_t`; since `f'` is continuous, this gives such a `k̂`.)
Then the equilibrium is bubbleless and no other equilibrium exists. Dividends need only be
nonnegative. -/
theorem lemma_2_3 (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    {k p : ℕ → ℝ} (h : IsSystemPath F G s D K₀ k p) {kh : ℝ} (hkh : G < perWorker' F kh)
    (hev : ∀ᶠ t in atTop, k t ≤ kh) :
    IsBubbleless (pathR F k) D (pathP G p) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p :=
  h.unique_bubbleless hc hD hK₀ hkh hev

end Tirole.ECMA
