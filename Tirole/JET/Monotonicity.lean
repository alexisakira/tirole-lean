import Tirole.JET.EquilibriumSystem
import Tirole.Common.Bubble

/-!
# Monotonicity of equilibria and the unique bubbleless equilibrium

JET paper, the proposition on equilibrium monotonicity (except compactness of the
equilibrium set, which is still open) and the lemma on a unique, bubbleless equilibrium.
These are also Lemmas 2.2 and 2.3 of Pham and Toda (2026, ECMA).

We work with solutions `(k_t, p_t)` of the equilibrium system (`IsSystemPath`). By
`nonempty_equilibrium_iff_systemPath` they are the equilibria. Along a path,
`R_t = f'(k_t)` (`pathR`) and `P_t = G^t p_t` (`pathP`). The fundamental value is
`V_t = fundValue R D t` and the bubble is `B_t = P_t - V_t`. The paper's detrended values
are `v_t = V_t / G^t` and `b_t = B_t / G^t`, so inequalities between them are the same.

Main results:
* `IsSystemPath.eq_of_p_zero`: a path is determined by its initial price `p_0`.
* `exists_systemPath_between`: the set of equilibrium initial prices is an interval.
* `IsSystemPath.mono`: if `p_0 < p_0'`, then for `t ≥ 1`, `k_t > k_t'` and `p_t < p_t'`;
  hence `R_t < R_t'`, `w_t > w_t'`, `V_t ≥ V_t'`, and `B_t < B_t'`.
* `IsSystemPath.unique_bubbleless`: if `k_t ≤ k̂` eventually for some `k̂` with
  `f'(k̂) > G`, the equilibrium is bubbleless and it is the only equilibrium. In the paper
  the hypothesis is `f'(limsup k_t) > G`; by continuity of `f'` it gives such a `k̂`.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- `R_t = f'(k_t)` along a path. -/
noncomputable def pathR (F : ℝ → ℝ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ := perWorker' F (k t)

/-- `P_t = G^t p_t` along a path. -/
noncomputable def pathP (G : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ := G ^ t * p t

namespace IsSystemPath

variable (hc : SystemContext U F G s) {k p k' p' : ℕ → ℝ}
include hc

lemma pathR_pos (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : 0 < pathR F k t :=
  hc.tech.neo.perWorker'_pos (h.k_pos t)

lemma pathP_nonneg (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : 0 ≤ pathP G p t :=
  mul_nonneg (pow_pos hc.hG t).le (h.p_nonneg t)

lemma noArbitrage (h : IsSystemPath F G s D K₀ k p) :
    NoArbitrage (pathR F k) D (pathP G p) :=
  fun t => (ReducedEquilibrium.ofSystemPath hc h).noArb t

omit hc in
/-- A path is determined by its initial price. -/
theorem eq_of_p_zero (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (h0 : p 0 = p' 0) : k = k' ∧ p = p' := by
  have : ∀ t, k t = k' t ∧ p t = p' t := by
    intro t
    induction t with
    | zero => exact ⟨by rw [h.k_zero, h'.k_zero], h0⟩
    | succ t ih =>
      have hk : k (t + 1) = k' (t + 1) := by rw [h.k_succ, h'.k_succ, ih.1, ih.2]
      refine ⟨hk, ?_⟩
      rw [h.p_succ, h'.p_succ, hk, ih.2]
  exact ⟨funext fun t => (this t).1, funext fun t => (this t).2⟩

/-- One step of the comparison: if `k_t' ≤ k_t` and `p_t < p_t'`, then
`k_{t+1}' < k_{t+1}` and `p_{t+1} < p_{t+1}'`. -/
lemma step (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p') {t : ℕ}
    (hk : k' t ≤ k t) (hp : p t < p' t) : k' (t + 1) < k (t + 1) ∧ p (t + 1) < p' (t + 1) := by
  have hG := hc.hG
  -- `(k_t, p_t') ∈ dom g` and `g(k_t', p_t') ≤ g(k_t, p_t') < g(k_t, p_t)`.
  obtain ⟨hmem, hle⟩ := hc.mem_gDom_of_le (h'.mem t) hk (h'.p_nonneg t) le_rfl
  have hlt := hc.g_strictAnti_p (h.mem t) hmem hp
  have hk1 : k' (t + 1) < k (t + 1) := by rw [h.k_succ, h'.k_succ]; linarith
  refine ⟨hk1, ?_⟩
  rw [h.p_succ, h'.p_succ]
  have hR := hc.tech.strictAnti (h'.k_pos (t + 1)) (h.k_pos (t + 1)) hk1
  have hR' := hc.tech.neo.perWorker'_pos (h'.k_pos (t + 1))
  have hp0 := h.p_nonneg t
  have : perWorker' F (k (t + 1)) * p t < perWorker' F (k' (t + 1)) * p' t := by
    calc perWorker' F (k (t + 1)) * p t ≤ perWorker' F (k' (t + 1)) * p t :=
          mul_le_mul_of_nonneg_right hR.le hp0
      _ < perWorker' F (k' (t + 1)) * p' t := mul_lt_mul_of_pos_left hp hR'
  have := div_lt_div_of_pos_right this hG
  linarith

/-- **Equilibrium monotonicity.** If `p_0 < p_0'`, then `k_t' ≤ k_t` and `p_t < p_t'` for
all `t`, with `k_t' < k_t` for `t ≥ 1`. -/
theorem mono (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (h0 : p 0 < p' 0) :
    (∀ t, k' t ≤ k t ∧ p t < p' t) ∧ ∀ t, k' (t + 1) < k (t + 1) := by
  have main : ∀ t, k' t ≤ k t ∧ p t < p' t := by
    intro t
    induction t with
    | zero => exact ⟨by rw [h.k_zero, h'.k_zero], h0⟩
    | succ t ih =>
      have := step hc h h' ih.1 ih.2
      exact ⟨this.1.le, this.2⟩
  exact ⟨main, fun t => (step hc h h' (main t).1 (main t).2).1⟩

/-- Interest rates: `R_t ≤ R_t'`, strictly for `t ≥ 1`. -/
theorem mono_R (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (h0 : p 0 < p' 0) (t : ℕ) : pathR F k (t + 1) < pathR F k' (t + 1) :=
  hc.tech.strictAnti (h'.k_pos _) (h.k_pos _) ((mono hc h h' h0).2 t)

/-- Wages: `w_t > w_t'` for `t ≥ 1`. -/
theorem mono_w (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (h0 : p 0 < p' 0) (t : ℕ) : wageFn F (k' (t + 1)) < wageFn F (k (t + 1)) :=
  hc.wageFn_strictMono (h'.k_pos _) (h.k_pos _) ((mono hc h h' h0).2 t)

/-- Fundamental values: `V_t ≥ V_t'`. -/
theorem mono_V (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p)
    (h' : IsSystemPath F G s D K₀ k' p') (h0 : p 0 < p' 0) (t : ℕ) :
    fundValue (pathR F k') D t ≤ fundValue (pathR F k) D t := by
  refine fundValue_anti (pathR_pos hc h) hD (fun j _ => ?_)
    (summable_pvTerm (pathR_pos hc h) hD (noArbitrage hc h) (pathP_nonneg hc h) t)
  exact hc.tech.strictAnti.antitoneOn (h'.k_pos j) (h.k_pos j) ((mono hc h h' h0).1 j).1

/-- Bubbles: `B_t < B_t'`, where `B_t = P_t - V_t`. -/
theorem mono_B (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p)
    (h' : IsSystemPath F G s D K₀ k' p') (h0 : p 0 < p' 0) (t : ℕ) :
    pathP G p t - fundValue (pathR F k) D t < pathP G p' t - fundValue (pathR F k') D t := by
  have hV := mono_V hc hD h h' h0 t
  have hp := ((mono hc h h' h0).1 t).2
  have : pathP G p t < pathP G p' t := mul_lt_mul_of_pos_left hp (pow_pos hc.hG t)
  linarith

end IsSystemPath

/-! ## The equilibrium set is an interval -/

section Interval

variable (hc : SystemContext U F G s)

/-- The path started at `(K₀, q)` by the system. -/
noncomputable def pathFrom (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ q : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (K₀, q)
  | t + 1 =>
    let z := pathFrom F G s D K₀ q t
    (gFun F G s z.1 z.2,
      perWorker' F (gFun F G s z.1 z.2) * z.2 / G - D (t + 1) / G ^ (t + 1))

include hc in
/-- **The equilibrium set is an interval**: if `p_0¹ ≤ q ≤ p_0²` for two equilibria, the
path started at `q` is also an equilibrium. -/
theorem exists_systemPath_between {k₁ p₁ k₂ p₂ : ℕ → ℝ}
    (h₁ : IsSystemPath F G s D K₀ k₁ p₁) (h₂ : IsSystemPath F G s D K₀ k₂ p₂) {q : ℝ}
    (hq₁ : p₁ 0 ≤ q) (hq₂ : q ≤ p₂ 0) :
    IsSystemPath F G s D K₀ (fun t => (pathFrom F G s D K₀ q t).1)
      (fun t => (pathFrom F G s D K₀ q t).2) := by
  set k := fun t => (pathFrom F G s D K₀ q t).1
  set p := fun t => (pathFrom F G s D K₀ q t).2
  have hG := hc.hG
  -- Bracketing: `k₂ ≤ k ≤ k₁` and `p₁ ≤ p ≤ p₂`.
  have br : ∀ t, k₂ t ≤ k t ∧ k t ≤ k₁ t ∧ p₁ t ≤ p t ∧ p t ≤ p₂ t := by
    intro t
    induction t with
    | zero =>
      simp only [k, p, pathFrom]
      exact ⟨h₂.k_zero.le, h₁.k_zero.ge, hq₁, hq₂⟩
    | succ t ih =>
      obtain ⟨a, b, c, d⟩ := ih
      have hp₁ := h₁.p_nonneg t
      obtain ⟨hmem, hle2⟩ := hc.mem_gDom_of_le (h₂.mem t) a (hp₁.trans c) d
      have hle1 := hc.g_le_of_le hmem b hp₁ c
      have hk2 : k₂ (t + 1) ≤ k (t + 1) := by
        rw [h₂.k_succ]; simp only [k, pathFrom]; exact hle2
      have hk1 : k (t + 1) ≤ k₁ (t + 1) := by
        rw [h₁.k_succ]; simp only [k, pathFrom]; exact hle1
      have hkpos : 0 < k (t + 1) := (h₂.k_pos _).trans_le hk2
      have hR1 := hc.tech.strictAnti.antitoneOn hkpos (h₁.k_pos _) hk1
      have hR2 := hc.tech.strictAnti.antitoneOn (h₂.k_pos _) hkpos hk2
      have hRpos := hc.tech.neo.perWorker'_pos (h₁.k_pos (t + 1))
      have hRk := hc.tech.neo.perWorker'_pos hkpos
      have hpt : p (t + 1) = perWorker' F (k (t + 1)) * p t / G - D (t + 1) / G ^ (t + 1) := by
        simp only [k, p, pathFrom]
      refine ⟨hk2, hk1, ?_, ?_⟩
      · rw [hpt, h₁.p_succ]
        have : perWorker' F (k₁ (t + 1)) * p₁ t ≤ perWorker' F (k (t + 1)) * p t :=
          mul_le_mul hR1 c hp₁ hRk.le
        have := div_le_div_of_nonneg_right this hG.le
        linarith
      · rw [hpt, h₂.p_succ]
        have : perWorker' F (k (t + 1)) * p t ≤ perWorker' F (k₂ (t + 1)) * p₂ t :=
          mul_le_mul hR2 d (hp₁.trans c) (hc.tech.neo.perWorker'_pos (h₂.k_pos _)).le
        have := div_le_div_of_nonneg_right this hG.le
        linarith
  have hkpos : ∀ t, 0 < k t := fun t => (h₂.k_pos t).trans_le (br t).1
  have hpnn : ∀ t, 0 ≤ p t := fun t => (h₁.p_nonneg t).trans (br t).2.2.1
  have hmem : ∀ t, (k t, p t) ∈ gDom F G s := fun t =>
    (hc.mem_gDom_of_le (h₂.mem t) (br t).1 (hpnn t) (br t).2.2.2).1
  exact ⟨by simp [k, pathFrom], hkpos, hpnn, hmem, fun t => by simp [k, p, pathFrom],
    fun t => by simp [k, p, pathFrom]⟩

end Interval

/-! ## The unique bubbleless equilibrium -/

namespace IsSystemPath

variable (hc : SystemContext U F G s) {k p : ℕ → ℝ}
include hc

/-- Along a path, `P_t ≤ M G^t` for some `M`. -/
lemma pathP_le (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) :
    ∃ M, ∀ t, pathP G p t ≤ M * G ^ t := by
  set r := ReducedEquilibrium.ofSystemPath hc h
  obtain ⟨M, hM⟩ := r.k_bdd hc.hG hc.tech hK₀
  refine ⟨perWorker F M, fun t => ?_⟩
  have hp := r.p_le hc.hG hc.tech hK₀ t
  rw [ReducedEquilibrium.ofSystemPath_p, ReducedEquilibrium.ofSystemPath_k] at hp
  have hkM := hM t
  rw [ReducedEquilibrium.ofSystemPath_k] at hkM
  have hf : perWorker F (k t) ≤ perWorker F M :=
    hc.tech.neo.mono_K one_pos (h.k_pos t).le hkM
  simp only [pathP]
  have := pow_pos hc.hG t
  nlinarith

/-- If capital eventually stays below `k̂` with `f'(k̂) > G`, the path is bubbleless. -/
theorem isBubbleless (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    {kh : ℝ} (hkh : G < perWorker' F kh) (hev : ∀ᶠ t in atTop, k t ≤ kh) :
    IsBubbleless (pathR F k) D (pathP G p) := by
  obtain ⟨M, hM⟩ := pathP_le hc hK₀ h
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  exact isBubbleless_of_bounded hc.hG hkh (pathR_pos hc h) hD (noArbitrage hc h)
    (pathP_nonneg hc h) hM (J := J) fun j hj =>
      hc.tech.strictAnti.antitoneOn (h.k_pos j)
        ((h.k_pos j).trans_le (hJ j hj)) (hJ j hj)

/-- **Unique bubbleless equilibrium.** If capital eventually stays below `k̂` with
`f'(k̂) > G`, the equilibrium is bubbleless, and every equilibrium equals it. -/
theorem unique_bubbleless (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (h : IsSystemPath F G s D K₀ k p) {kh : ℝ} (hkh : G < perWorker' F kh)
    (hev : ∀ᶠ t in atTop, k t ≤ kh) :
    IsBubbleless (pathR F k) D (pathP G p) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p := by
  have hb := isBubbleless hc hD hK₀ h hkh hev
  refine ⟨hb, fun k' p' h' => ?_⟩
  have hV := fundValue_eq_of_isBubbleless hb 0
  rcases lt_trichotomy (p 0) (p' 0) with hlt | heq | hgt
  · -- the other path has higher interest rates, so it is bubbleless too
    have hev' : ∀ᶠ t in atTop, k' t ≤ kh := by
      filter_upwards [hev] with t ht
      exact (((mono hc h h' hlt).1 t).1).trans ht
    have hb' := isBubbleless hc hD hK₀ h' hkh hev'
    have hV' := fundValue_eq_of_isBubbleless hb' 0
    have := mono_B hc hD h h' hlt 0
    linarith
  · obtain ⟨e1, e2⟩ := eq_of_p_zero h h' heq
    exact ⟨e1.symm, e2.symm⟩
  · -- the other path has a negative bubble
    have := mono_B hc hD h' h hgt 0
    have hle := fundValue_le (pathR_pos hc h') hD (noArbitrage hc h') (pathP_nonneg hc h') 0
    linarith

end IsSystemPath

end Tirole.JET
