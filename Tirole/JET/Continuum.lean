import Tirole.JET.Trichotomy
import Tirole.JET.BubblelessExistence

/-!
# Existence of a continuum of equilibria

JET paper, the theorem on the existence of a continuum of equilibria. If initial capital is at
least the golden rule level `k_g` (`f'(k_g) = G`) and the present value of dividends at the
Diamond interest rates is at most `p(k_g)`, then the equilibrium set is a nondegenerate interval
(case 3 of the trichotomy) and its minimum is the unique bubbleless equilibrium.

Here `p(k) = s(f(k) - k f'(k), f'(k)) - G k` is the asset price consistent with steady-state
capital `k` (`stationaryPrice`).

Main results:
* `SystemContext.stationaryPrice_pos`: if `a < g(a, 0)`, then `p(a) > 0` and `g(a, p(a)) = a`.
* `continuum`: the theorem.

The proof follows the paper.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- `p(k) = s(f(k) - k f'(k), f'(k)) - G k`, the asset price consistent with steady-state
capital `k`. -/
noncomputable def stationaryPrice (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (k : ℝ) : ℝ :=
  s (wageFn F k) (perWorker' F k) - G * k

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-- If `g(a, 0) > a`, then `p(a) > 0`, `(a, p(a)) ∈ dom g`, and `g(a, p(a)) = a`. -/
lemma stationaryPrice_pos {a : ℝ} (ha0 : 0 < a) (hga : a < gFun F G s a 0) :
    0 < stationaryPrice F G s a ∧ (a, stationaryPrice F G s a) ∈ gDom F G s ∧
      a = gFun F G s a (stationaryPrice F G s a) := by
  have hmem0 := hc.mem_gDom_zero (F := F) (s := s) ha0
  have hga0 := hc.g_pos hmem0
  have hpa : 0 < stationaryPrice F G s a := by
    have h1 := (hc.resid_strictMono ha0 (p := 0)) ha0 hga0 hga
    simp only at h1
    rw [hc.resid_g hmem0] at h1
    simp only [gResid] at h1
    simp only [stationaryPrice]
    linarith
  obtain ⟨hamem, hag⟩ := hc.eq_g ha0 hpa.le ha0 (by simp only [gResid, stationaryPrice]; ring)
  exact ⟨hpa, hamem, hag⟩

/-- If `g(k, 0) > k` for small `k > 0` and `f'(k) < G` on `𝒦*`, then the golden rule capital
`k_g` lies below every steady state and `g(k_g, 0) > k_g`. -/
lemma lt_g_golden (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G) {kg : ℝ} (hkg0 : 0 < kg)
    (hkg : perWorker' F kg = G) : kg < gFun F G s kg 0 := by
  by_contra hle
  push Not at hle
  obtain ⟨a₀, ha₀, hsm⟩ := hsmall
  have hm : 0 < min kg a₀ := lt_min hkg0 ha₀
  set x₀ := min kg a₀ / 2 with hx₀_def
  have hx₀ : 0 < x₀ := by positivity
  have hx₀a : x₀ < kg := by have := min_le_left kg a₀; linarith
  have hx₀a₀ : x₀ < a₀ := by have := min_le_right kg a₀; linarith
  have h1 := hsm x₀ hx₀ hx₀a₀
  have hcont : ContinuousOn (fun x => gFun F G s x 0 - x) (Icc x₀ kg) :=
    (hc.continuousOn_g_zero.mono fun x hx => hx₀.trans_le hx.1).sub continuousOn_id
  have h0mem : (0 : ℝ) ∈ Icc ((fun x => gFun F G s x 0 - x) kg)
      ((fun x => gFun F G s x 0 - x) x₀) :=
    ⟨by show gFun F G s kg 0 - kg ≤ 0; linarith, by show 0 ≤ gFun F G s x₀ 0 - x₀; linarith⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hx₀a.le hcont h0mem
  simp only at hx0
  have hx0' : 0 < x := hx₀.trans_le hx.1
  have hxK : x ∈ steadyStates F G s := ⟨hx0', by linarith⟩
  -- `f'(x) < G = f'(k_g)` with `x ≤ k_g` contradicts `f'` decreasing
  have hlt := hover x hxK
  have := hc.tech.strictAnti.antitoneOn hx0' hkg0 hx.2
  linarith

end SystemContext

/-- **Existence of a continuum of equilibria.** Suppose Assumptions 1-4 hold,
`g(k, 0) > k` for small `k > 0`, and `f'(k) < G` for all `k ∈ 𝒦*`. Let `k_g > 0` be the golden
rule capital, `f'(k_g) = G`. Then `p(k_g) > 0`. If moreover `k_0 ≥ k_g` and
`V₀* = ∑_{t ≥ 1} D_t / (R*_1 ⋯ R*_t) ≤ p(k_g)` (Diamond interest rates `R*_t`), then case 3 of
the trichotomy occurs (a continuum of equilibria), and `p_0 = min 𝒫₀` is the unique bubbleless
equilibrium. -/
theorem continuum (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D)) (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G) {kg : ℝ} (hkg0 : 0 < kg)
    (hkg : perWorker' F kg = G) :
    0 < stationaryPrice F G s kg ∧
      (kg ≤ K₀ → Summable (pvTerm (pathR F (diamondPath F G s K₀)) D 0) →
        ∑' j, pvTerm (pathR F (diamondPath F G s K₀)) D 0 j ≤ stationaryPrice F G s kg →
        Indeterminacy F G s D K₀ ∧
          ∃ k p, IsSystemPath F G s D K₀ k p ∧ IsBubbleless (pathR F k) D (pathP G p) ∧
            IsLeast (equilibriumSet F G s D K₀) (p 0) ∧
            ∀ k' p', IsSystemPath F G s D K₀ k' p' → IsBubbleless (pathR F k') D (pathP G p') →
              k' = k ∧ p' = p) := by
  have hG := hc.hG
  obtain ⟨hpg, hmemg, hgg⟩ := hc.stationaryPrice_pos hkg0 (hc.lt_g_golden hsmall hover hkg0 hkg)
  refine ⟨hpg, fun hK hV hVle => ?_⟩
  set pg := stationaryPrice F G s kg
  obtain ⟨k, p, h, hb, hleast, huniq⟩ := hc.exists_unique_bubbleless hD hK₀ hV
  refine ⟨?_, k, p, h, hb, hleast, huniq⟩
  -- `p_0 = v_0 ≤ V₀* ≤ p(k_g)`
  have hp0 : p 0 ≤ pg := by
    have hR : ∀ j, 0 < pathR F (diamondPath F G s K₀) j :=
      fun j => hc.tech.neo.perWorker'_pos (hc.diamondPath_pos hK₀ j)
    have hle : ∀ j, pvTerm (pathR F k) D 0 j ≤ pvTerm (pathR F (diamondPath F G s K₀)) D 0 j :=
      fun j => pvTerm_le_of_le hR hD fun i _ =>
        hc.tech.strictAnti.antitoneOn (h.k_pos _) (hc.diamondPath_pos hK₀ _)
          (h.k_le_diamondPath hc _)
    have h1 := (hb 0).tsum_eq
    have h2 := Summable.tsum_le_tsum hle (hb 0).summable hV
    simp only [pathP, pow_zero, one_mul] at h1
    linarith
  -- by induction, `k_t ≥ k_g` and `p_t ≤ p(k_g)`
  have key : ∀ t, kg ≤ k t ∧ p t ≤ pg := by
    intro t
    induction t with
    | zero => exact ⟨h.k_zero ▸ hK, hp0⟩
    | succ t ih =>
      have hk1 : kg ≤ k (t + 1) := by
        rw [h.k_succ t, hgg]
        exact hc.g_le_of_le hmemg ih.1 (h.p_nonneg t) ih.2
      refine ⟨hk1, ?_⟩
      have hR : perWorker' F (k (t + 1)) ≤ G :=
        hkg ▸ hc.tech.strictAnti.antitoneOn hkg0 (h.k_pos _) hk1
      have hDt : 0 ≤ D (t + 1) / G ^ (t + 1) := div_nonneg (hD _) (pow_pos hG _).le
      have h3 : perWorker' F (k (t + 1)) * p t / G ≤ p t := by
        rw [div_le_iff₀ hG]
        nlinarith [h.p_nonneg t]
      rw [h.p_succ t]
      linarith [ih.2]
  -- cases 1 and 2 of the trichotomy are impossible
  rcases trichotomy hc hD hK₀ hd hsmall hover with
    ⟨k', p', h', hu, -, hk0, -⟩ | ⟨k', p', h', hu, ⟨ε, hε, hev⟩, -⟩ | hI
  · obtain ⟨rfl, rfl⟩ := hu k p h
    have := hk0.eventually (gt_mem_nhds hkg0)
    obtain ⟨t, ht⟩ := this.exists
    linarith [(key t).1]
  · obtain ⟨rfl, rfl⟩ := hu k p h
    obtain ⟨t, ht⟩ := hev.exists
    have : pathB F G D k p t = 0 := by
      simp only [pathB, IsSystemPath.p_eq_pathV hc hb t, sub_self]
    linarith
  · exact hI

end Tirole.JET
