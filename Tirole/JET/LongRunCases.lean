import Tirole.JET.Trichotomy

/-!
# The appendix lemmas on long-run behavior, as stated in the paper

JET paper, appendix lemmas used in the proofs of the proposition on long-run behavior and
of the trichotomy theorem. `LongRun.lean` and `Trichotomy.lean` prove these lemmas in the
form that those proofs use. This file proves them as the paper states them.

Main results:
* `IsSystemPath.rising_rates`: if `R_t ≥ R_{t-1}` for all `t`, then `k_t ↓ k`, `R_t ↑ R`, and
  exactly one of three statements holds (`R > G` and bubbleless; `R ≤ G` and asymptotically
  bubbleless; `R = G` and asymptotically bubbly).
* `IsSystemPath.rate_falls_below_G`: if `R_t < R_{t-1}` and `R_t ≤ G` for some `t`, the
  equilibrium converges to `(k, 0, f'(k))` with `k ∈ 𝒦*` and is asymptotically bubbleless.
* `IsSystemPath.rates_fall_above_G`: if `R_{t₀} < R_{t₀-1}` and `R_t > G` whenever
  `R_t < R_{t-1}`, then `R_t > G` from `t₀` on and exactly one of two statements holds
  (bubbleless; asymptotically bubbly).
* `IsSystemPath.perturbation_bubbly`: the perturbation lemma: `p_0 + η` is a bubbly but
  asymptotically bubbleless equilibrium for small `η > 0`.

The three long-run outcomes are the three parts of `LongRunOutcome`.
-/

open Set Filter Topology Finset

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- Outcome (i): bubbleless, `(k_t, p_t, R_t) → (k, 0, R)` with `k ∈ {0} ∪ 𝒦*`,
`R = f'(k) ≥ G`. -/
def OutcomeBubbleless (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (k p : ℕ → ℝ) :
    Prop :=
  IsBubbleless (pathR F k) D (pathP G p) ∧ Tendsto p atTop (𝓝 0) ∧
    ((Tendsto k atTop (𝓝 0) ∧ Tendsto (pathR F k) atTop atTop) ∨
      ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
        Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl)) ∧ G ≤ perWorker' F kl)

/-- Outcome (ii): asymptotically bubbleless, `(k_t, p_t, R_t) → (k, 0, R)` with `k ∈ 𝒦*`,
`R = f'(k) ∈ [G_d, G]`. -/
def OutcomeAsymBubbleless (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ)
    (k p : ℕ → ℝ) : Prop :=
  Tendsto (pathB F G D k p) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
    ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
      Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl)) ∧ perWorker' F kl ≤ G ∧
      ∀ c > perWorker' F kl, ∀ᶠ t in atTop, D t ≤ c ^ t

/-- Outcome (iii): asymptotically bubbly, `(k_t, p_t, R_t) → (k, p, G)` with `k = g(k, p)`,
`p > 0`, `f'(k) = G`. -/
def OutcomeBubbly (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (k p : ℕ → ℝ) :
    Prop :=
  ∃ kl pl, 0 < kl ∧ 0 < pl ∧ Tendsto k atTop (𝓝 kl) ∧ Tendsto p atTop (𝓝 pl) ∧
    Tendsto (pathB F G D k p) atTop (𝓝 pl) ∧ Tendsto (pathR F k) atTop (𝓝 G) ∧
    (kl, pl) ∈ gDom F G s ∧ kl = gFun F G s kl pl ∧ perWorker' F kl = G

/-- The long-run outcome is one of the three outcomes. -/
lemma longRunOutcome_iff {k p : ℕ → ℝ} :
    LongRunOutcome F G s D k p ↔ OutcomeBubbleless F G s D k p ∨
      OutcomeAsymBubbleless F G s D k p ∨ OutcomeBubbly F G s D k p := Iff.rfl

lemma not_bubbleless_and_bubbly {k p : ℕ → ℝ} :
    ¬ (OutcomeBubbleless F G s D k p ∧ OutcomeBubbly F G s D k p) := by
  rintro ⟨⟨-, hp0, -⟩, ⟨-, pl, -, hpl, -, hp, -⟩⟩
  exact hpl.ne' (tendsto_nhds_unique hp hp0)

lemma not_asymBubbleless_and_bubbly {k p : ℕ → ℝ} :
    ¬ (OutcomeAsymBubbleless F G s D k p ∧ OutcomeBubbly F G s D k p) := by
  rintro ⟨⟨-, hp0, -⟩, ⟨-, pl, -, hpl, -, hp, -⟩⟩
  exact hpl.ne' (tendsto_nhds_unique hp hp0)

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc hD

omit hD in
lemma outcome_i' (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hb : IsBubbleless (pathR F k) D (pathP G p)) (hp0 : Tendsto p atTop (𝓝 0))
    (hRge : ∀ᶠ t in atTop, G ≤ pathR F k t) : OutcomeBubbleless F G s D k p := by
  refine ⟨hb, hp0, ?_⟩
  obtain ⟨kl, hk, hkl⟩ := k_converges hc hK₀ h hp0
  rcases hkl with h0 | hmem
  · subst h0
    exact Or.inl ⟨hk, tendsto_pathR_atTop hc h hk⟩
  · have hR := tendsto_pathR hc hk hmem.1
    exact Or.inr ⟨kl, hmem, hk, hR, ge_of_tendsto hR hRge⟩

lemma outcome_ii' (h : IsSystemPath F G s D K₀ k p) (hp0 : Tendsto p atTop (𝓝 0)) {kl : ℝ}
    (hk : Tendsto k atTop (𝓝 kl)) (hkl : 0 < kl) (hRle : perWorker' F kl ≤ G) :
    OutcomeAsymBubbleless F G s D k p := by
  have hb : Tendsto (pathB F G D k p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp0
      (pathB_nonneg hc hD h) (pathB_le hc hD h)
  refine ⟨hb, hp0, kl, ⟨hkl, (limit_fixed hc h hk hkl hp0).2.symm⟩, hk,
    tendsto_pathR hc hk hkl, hRle, fun c hc' => eventually_D_le hc hD h hk hkl hc'⟩

omit hD in
lemma outcome_iii' (h : IsSystemPath F G s D K₀ k p) {kl pl : ℝ} (hk : Tendsto k atTop (𝓝 kl))
    (hkl : 0 < kl) (hp : Tendsto p atTop (𝓝 pl)) (hpl : 0 < pl)
    (hb : Tendsto (pathB F G D k p) atTop (𝓝 pl)) (hR : Tendsto (pathR F k) atTop (𝓝 G)) :
    OutcomeBubbly F G s D k p := by
  have hfix := limit_fixed hc h hk hkl hp
  exact ⟨kl, pl, hkl, hpl, hk, hp, hb, hR, hfix.1, hfix.2,
    tendsto_nhds_unique (tendsto_pathR hc hk hkl) hR⟩

/-- **Case 1: interest rates increase** (`k_t` decreases). -/
theorem rising_rates (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) (hanti : ∀ t, k (t + 1) ≤ k t) :
    Antitone k ∧ Monotone (pathR F k) ∧ (∃ kl, Tendsto k atTop (𝓝 kl)) ∧
      (((OutcomeBubbleless F G s D k p ∧ ∃ t, G < pathR F k t) ∨
        (OutcomeAsymBubbleless F G s D k p ∧ ∀ t, pathR F k t ≤ G) ∨
        OutcomeBubbly F G s D k p) ∧
      ¬ ((OutcomeBubbleless F G s D k p ∧ ∃ t, G < pathR F k t) ∧
          (OutcomeAsymBubbleless F G s D k p ∧ ∀ t, pathR F k t ≤ G)) ∧
      ¬ (OutcomeBubbleless F G s D k p ∧ OutcomeBubbly F G s D k p) ∧
      ¬ (OutcomeAsymBubbleless F G s D k p ∧ OutcomeBubbly F G s D k p)) := by
  have hG := hc.hG
  have hka : Antitone k := antitone_nat_of_succ_le hanti
  have hkB : BddBelow (range k) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (h.k_pos t).le⟩
  have hk := tendsto_atTop_ciInf hka hkB
  set kl := ⨅ t, k t
  have hRmono : Monotone (pathR F k) := fun a b hab =>
    hc.tech.strictAnti.antitoneOn (h.k_pos b) (h.k_pos a) (hka hab)
  refine ⟨hka, hRmono, ⟨kl, hk⟩, ?_, ?_, not_bubbleless_and_bubbly, not_asymBubbleless_and_bubbly⟩
  rotate_left
  · rintro ⟨⟨-, t, ht⟩, -, hle⟩
    linarith [hle t]
  by_cases hA : ∃ t₀, G < pathR F k t₀
  · obtain ⟨t₀, ht₀⟩ := hA
    have hRge : ∀ t ≥ t₀, perWorker' F (k t₀) ≤ pathR F k t := fun t ht =>
      hc.tech.strictAnti.antitoneOn (h.k_pos t) (h.k_pos t₀) (hka ht)
    have hb := isBubbleless hc hD hK₀ h (kh := k t₀) ht₀
      (eventually_atTop.2 ⟨t₀, fun t ht => hka ht⟩)
    have hv := tendsto_pathV_zero_of_R_ge hc hD h hd (t₀ := t₀) fun t ht =>
      ht₀.le.trans (hRge t ht)
    have hp0 : Tendsto p atTop (𝓝 0) := hv.congr fun t => (p_eq_pathV hc hb t).symm
    exact Or.inl ⟨outcome_i' hc hK₀ h hb hp0
      (eventually_atTop.2 ⟨t₀, fun t ht => ht₀.le.trans (hRge t ht)⟩), t₀, ht₀⟩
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
      exact Or.inr (Or.inr (outcome_iii' hc h hk hkl hp hplpos hb (hfG ▸ hRl)))
    · -- asymptotically bubbleless
      rw [← hpl0'] at hp
      exact Or.inr (Or.inl ⟨outcome_ii' hc hD h hp hk hkl (le_of_tendsto hRl (Eventually.of_forall hA)), hA⟩)

/-- **Case 2: the interest rate falls to `R_t ≤ G` at some date.** -/
theorem rate_falls_below_G (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) {t₁ : ℕ}
    (hk₁ : k t₁ < k (t₁ + 1)) (hR₁ : pathR F k (t₁ + 1) ≤ G) :
    OutcomeAsymBubbleless F G s D k p := by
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
  exact outcome_ii' hc hD h hp0 hk hkl (le_of_tendsto (tendsto_pathR hc hk hkl)
    (eventually_atTop.2 ⟨t₁ + 2, fun t ht => (hRc t ht).trans hcG.le⟩))

/-- **Case 3: the interest rate falls at some date, and it stays above `G` whenever it falls.** -/
theorem rates_fall_above_G (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) {t₀ : ℕ} (hk₀ : k t₀ < k (t₀ + 1))
    (hgt : ∀ t, k t < k (t + 1) → G < pathR F k (t + 1)) :
    (∀ t ≥ t₀ + 1, G < pathR F k t) ∧
      (OutcomeBubbleless F G s D k p ∨ OutcomeBubbly F G s D k p) ∧
      ¬ (OutcomeBubbleless F G s D k p ∧ OutcomeBubbly F G s D k p) := by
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
  have hRgt' : ∀ t ≥ t₀ + 1, G < pathR F k t := fun t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hRgt n
  refine ⟨hRgt', ?_, not_bubbleless_and_bubbly⟩
  have hRge : ∀ t ≥ t₀ + 1, G ≤ pathR F k t := fun t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (hRgt n).le
  have hv := tendsto_pathV_zero_of_R_ge hc hD h hd hRge
  by_cases hb : IsBubbleless (pathR F k) D (pathP G p)
  · have hp0 : Tendsto p atTop (𝓝 0) := hv.congr fun t => (p_eq_pathV hc hb t).symm
    exact Or.inl <| outcome_i' hc hK₀ h hb hp0 (eventually_atTop.2 ⟨t₀ + 1, hRge⟩)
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
    exact Or.inr <| outcome_iii' hc h hk hkG hp hbl hbt hR

/-- **Perturbation lemma**, as stated in the paper. Suppose `g(k, 0) > k` for small `k > 0`
and `f'(k) < G` on `𝒦*`. If an equilibrium satisfies `(k_t, p_t) → (k̄, 0)` with `k̄ ∈ 𝒦*`,
then for every small enough `η > 0`, the initial price `p_0 + η` is an equilibrium that is
bubbly (`b_t > 0` for all `t`) but asymptotically bubbleless (`b_t → 0`). -/
theorem perturbation_bubbly (hK₀ : 0 < K₀) (hd : Summable (detD G D))
    (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G)
    (h : IsSystemPath F G s D K₀ k p) {kl : ℝ} (hk : Tendsto k atTop (𝓝 kl))
    (hkl : kl ∈ steadyStates F G s) (hp0 : Tendsto p atTop (𝓝 0)) :
    ∀ᶠ q in 𝓝[>] (p 0), ∃ k' p', IsSystemPath F G s D K₀ k' p' ∧ p' 0 = q ∧
      (∀ t, 0 < pathB F G D k' p' t) ∧ Tendsto (pathB F G D k' p') atTop (𝓝 0) := by
  have hev := eventually_mem_equilibriumSet hc hD hK₀ hsmall hover h hk hkl hp0
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu' : p 0 < u := hu
  filter_upwards [Ioo_mem_nhdsGT hu'] with q hq
  obtain ⟨k', p', h', rfl⟩ := hsub hq
  refine ⟨k', p', h', rfl, fun t => ?_, ?_⟩
  · -- bubbly: `b'_t > b_t ≥ 0`
    have h1 := mono_B hc hD h h' hq.1 t
    have h2 := pathB_nonneg hc hD h t
    rw [pathB_eq hc] at h2 ⊢
    have hGt := pow_pos hc.hG t
    have h3 : 0 ≤ pathP G p t - fundValue (pathR F k) D t := by
      rcases div_nonneg_iff.1 h2 with ⟨h4, -⟩ | ⟨-, h5⟩
      · exact h4
      · linarith
    exact div_pos (by linarith) hGt
  · -- asymptotically bubbleless: a larger price `q'` is also an equilibrium
    have hnab : ¬ IsAsymptoticallyBubbly F G D k' p' := by
      intro hab
      have hq' : (p' 0 + u) / 2 ∈ equilibriumSet F G s D K₀ :=
        hsub ⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩
      have := (asymptoticallyBubbly_unique hc hD hK₀ h' hd hab).1.2 hq'
      linarith [hq.2]
    exact (outcome_of_not_asymptoticallyBubbly hc hD hK₀ h' hd hnab).1

end IsSystemPath

end Tirole.JET
