import Tirole.JET.LongRun

/-!
# Trichotomy under capital over-accumulation

JET paper, the theorem on the trichotomy of the equilibrium set under capital
over-accumulation, and the appendix lemma used in its proof (perturbing an equilibrium that
converges to `(k, 0)` with `k ∈ 𝒦*` upward gives more equilibria).

Hypotheses: Assumptions 1-4, `g(k, 0) > k` for small `k > 0`, and `f'(k) < G` for all
`k ∈ 𝒦*`.

Main results:
* `IsSystemPath.eventually_mem_equilibriumSet`: if an equilibrium has `(k_t, p_t) → (k, 0)` with
  `k ∈ 𝒦*`, then every `q` slightly above `p_0` is also an equilibrium price.
* `trichotomy`: capital collapse, bubble necessity, or a continuum `𝒫₀ = [p̲₀, p̄₀]` with the
  three sub-cases. The three cases exclude each other: the first two have a unique equilibrium,
  bubbleless in the first and asymptotically bubbly in the second; the third has a continuum.

The proof follows the paper.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc hD

/-- **Perturbation lemma.** Suppose `g(k, 0) > k` for small `k > 0` and `f'(k) < G` on `𝒦*`. If
an equilibrium satisfies `(k_t, p_t) → (k̄, 0)` with `k̄ ∈ 𝒦*`, then every `q > p_0` close enough
to `p_0` is an equilibrium price. -/
theorem eventually_mem_equilibriumSet (hK₀ : 0 < K₀)
    (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G)
    (h : IsSystemPath F G s D K₀ k p) {kl : ℝ} (hk : Tendsto k atTop (𝓝 kl))
    (hkl : kl ∈ steadyStates F G s) (hp0 : Tendsto p atTop (𝓝 0)) :
    ∀ᶠ q in 𝓝[>] (p 0), q ∈ equilibriumSet F G s D K₀ := by
  have hG := hc.hG
  -- the smallest steady state `k̲`
  obtain ⟨hcomp, -⟩ := hc.diamondPath_converges_pos hK₀ hsmall
  obtain ⟨kmin, hkmin, hleast⟩ := hcomp.exists_isLeast ⟨kl, hkl⟩
  have hkmin0 : 0 < kmin := hkmin.1
  -- a point `a < k̲` with `f'(a) < G`
  obtain ⟨a, ha0, hak, hfa⟩ : ∃ a, 0 < a ∧ a < kmin ∧ perWorker' F a < G := by
    have hev : ∀ᶠ x in 𝓝 kmin, perWorker' F x < G :=
      (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds hkmin0)).eventually
        (gt_mem_nhds (hover kmin hkmin))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hm : 0 < min ε kmin := lt_min hε hkmin0
    have hm1 : min ε kmin ≤ ε := min_le_left _ _
    have hm2 : min ε kmin ≤ kmin := min_le_right _ _
    refine ⟨kmin - min ε kmin / 2, by linarith, by linarith, hball ?_⟩
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  -- `g(a, 0) > a`: there is no steady state in `(0, k̲)`
  have hga : a < gFun F G s a 0 := by
    by_contra hle
    push Not at hle
    obtain ⟨a₀, ha₀, hsm⟩ := hsmall
    have hm : 0 < min a a₀ := lt_min ha0 ha₀
    set x₀ := min a a₀ / 2 with hx₀_def
    have hx₀ : 0 < x₀ := by positivity
    have hx₀a : x₀ < a := by have := min_le_left a a₀; linarith
    have hx₀a₀ : x₀ < a₀ := by have := min_le_right a a₀; linarith
    have h1 := hsm x₀ hx₀ hx₀a₀
    have hcont : ContinuousOn (fun x => gFun F G s x 0 - x) (Icc x₀ a) :=
      (hc.continuousOn_g_zero.mono fun x hx => hx₀.trans_le hx.1).sub continuousOn_id
    have h0mem : (0 : ℝ) ∈ Icc ((fun x => gFun F G s x 0 - x) a)
        ((fun x => gFun F G s x 0 - x) x₀) :=
      ⟨by show gFun F G s a 0 - a ≤ 0; linarith, by show 0 ≤ gFun F G s x₀ 0 - x₀; linarith⟩
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hx₀a.le hcont h0mem
    simp only at hx0
    have hxK : x ∈ steadyStates F G s := ⟨hx₀.trans_le hx.1, by linarith⟩
    have := hleast hxK
    linarith [hx.2]
  -- `p(a) = s(ω(a), f'(a)) - G a > 0`, and `g(a, p(a)) = a`
  set pa := s (wageFn F a) (perWorker' F a) - G * a with hpa_def
  have hmem0 := hc.mem_gDom_zero (F := F) (s := s) ha0
  have hga0 := hc.g_pos hmem0
  have hpa : 0 < pa := by
    have h1 := (hc.resid_strictMono ha0 (p := 0)) ha0 hga0 hga
    simp only at h1
    rw [hc.resid_g hmem0] at h1
    simp only [gResid] at h1
    linarith [hpa_def]
  obtain ⟨hamem, hag⟩ := hc.eq_g ha0 hpa.le ha0 (by simp only [gResid, pa]; ring)
  -- a date `T` with `k_T > a` and `p_T < p(a)`
  have hkla : a < kl := hak.trans_le (hleast hkl)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hk.eventually (lt_mem_nhds hkla)).and (hp0.eventually (gt_mem_nhds hpa)))
  obtain ⟨hTk, hTp⟩ := hT T le_rfl
  set z := fun q t => pathFrom F G s D K₀ q t with hz
  have zsucc : ∀ q t, z q (t + 1) = (gFun F G s (z q t).1 (z q t).2,
      perWorker' F (gFun F G s (z q t).1 (z q t).2) * (z q t).2 / G - D (t + 1) / G ^ (t + 1)) :=
    fun q t => rfl
  -- the next price is above the unperturbed one
  have pstep : ∀ q t, z q t ∈ gDom F G s → (z q t).1 ≤ k t → p t ≤ (z q t).2 →
      (z q (t + 1)).1 ≤ k (t + 1) ∧ p (t + 1) ≤ (z q (t + 1)).2 := by
    intro q t hm hk' hp'
    have hle : (z q (t + 1)).1 ≤ k (t + 1) := by
      rw [h.k_succ t, zsucc]
      exact hc.g_le_of_le hm hk' (h.p_nonneg t) hp'
    refine ⟨hle, ?_⟩
    have hpos : 0 < (z q (t + 1)).1 := by rw [zsucc]; exact hc.g_pos hm
    have hR : perWorker' F (k (t + 1)) ≤ perWorker' F (z q (t + 1)).1 :=
      hc.tech.strictAnti.antitoneOn hpos (h.k_pos _) hle
    rw [h.p_succ t, zsucc]
    rw [zsucc] at hR
    simp only at hR ⊢
    have := mul_le_mul hR hp' (h.p_nonneg t) (hc.tech.neo.perWorker'_pos hpos).le
    have := div_le_div_of_nonneg_right this hG.le
    linarith
  -- dates up to `T`: continuity in the initial price
  have claim : ∀ t, Tendsto (fun q => z q t) (𝓝[≥] (p 0)) (𝓝 (k t, p t)) ∧
      ∀ᶠ q in 𝓝[≥] (p 0), (∀ j ≤ t, 0 < (z q j).1 ∧ (z q j).1 ≤ k j ∧ p j ≤ (z q j).2) ∧
        ∀ j < t, z q j ∈ gDom F G s := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · show Tendsto (fun q => ((K₀, q) : ℝ × ℝ)) _ _
        rw [h.k_zero]
        exact tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        refine ⟨fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        obtain rfl : j = 0 := by omega
        exact ⟨hK₀, h.k_zero.ge, hq⟩
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      -- eventually `z q t ∈ dom g`
      obtain ⟨V, hV, hVsub⟩ := hc.gDom_relOpen (h.mem t)
      have hmemev : ∀ᶠ q in 𝓝[≥] (p 0), z q t ∈ gDom F G s := by
        filter_upwards [ih1.eventually hV, ih2] with q hq1 hq2
        obtain ⟨b1, -, b3⟩ := hq2.1 t le_rfl
        exact hVsub ⟨hq1, b1, (h.p_nonneg t).trans b3⟩
      have hg : Tendsto (fun q => gFun F G s (z q t).1 (z q t).2) (𝓝[≥] (p 0))
          (𝓝 (k (t + 1))) := by
        rw [h.k_succ t]
        exact (hc.continuousOn_g (k t, p t) (h.mem t)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨ih1, hmemev⟩)
      have hR : Tendsto (fun q => perWorker' F (gFun F G s (z q t).1 (z q t).2)) (𝓝[≥] (p 0))
          (𝓝 (perWorker' F (k (t + 1)))) :=
        (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds (h.k_pos _))).tendsto.comp hg
      have hp2 : Tendsto (fun q => (z q t).2) (𝓝[≥] (p 0)) (𝓝 (p t)) :=
        (continuous_snd.tendsto _).comp ih1
      have hpn : Tendsto (fun q => perWorker' F (gFun F G s (z q t).1 (z q t).2) * (z q t).2 / G -
          D (t + 1) / G ^ (t + 1)) (𝓝[≥] (p 0)) (𝓝 (p (t + 1))) := by
        rw [h.p_succ t]
        exact ((hR.mul hp2).div_const G).sub_const _
      refine ⟨hg.prodMk_nhds hpn, ?_⟩
      filter_upwards [ih2, hmemev] with q hq hqm
      obtain ⟨b1, b2, b3⟩ := hq.1 t le_rfl
      obtain ⟨n1, n2⟩ := pstep q t hqm b2 b3
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_ge j (t + 1) with hlt | hge
        · exact hq.1 j (by omega)
        · obtain rfl : j = t + 1 := by omega
          refine ⟨?_, n1, n2⟩
          rw [zsucc]; exact hc.g_pos hqm
      · rcases Nat.lt_or_ge j t with hlt | hge
        · exact hq.2 j hlt
        · obtain rfl : j = t := by omega
          exact hqm
  -- the good initial prices
  have hgood := ((claim T).1.eventually
    (prod_mem_nhds (Ioi_mem_nhds hTk) (Iio_mem_nhds hTp))).and (claim T).2
  filter_upwards [hgood.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with q hq
  obtain ⟨⟨hzT1, hzT2⟩, hbd, hmemT⟩ := hq
  -- after `T`: `a ≤ k^q_t ≤ k_t` and `p_t ≤ p^q_t ≤ p(a)`
  have hmemOf : ∀ t, a ≤ (z q t).1 → 0 ≤ (z q t).2 → (z q t).2 ≤ pa →
      z q t ∈ gDom F G s ∧ a ≤ (z q (t + 1)).1 := by
    intro t h1 h2 h3
    obtain ⟨hm, hle⟩ := hc.mem_gDom_of_le hamem h1 h2 h3
    refine ⟨hm, ?_⟩
    rw [zsucc]
    simpa [← hag] using hle
  have inv : ∀ n, a ≤ (z q (T + n)).1 ∧ (z q (T + n)).1 ≤ k (T + n) ∧
      p (T + n) ≤ (z q (T + n)).2 ∧ (z q (T + n)).2 ≤ pa := by
    intro n
    induction n with
    | zero =>
      obtain ⟨-, b2, b3⟩ := hbd T le_rfl
      exact ⟨le_of_lt hzT1, b2, b3, le_of_lt hzT2⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      rw [← add_assoc]
      have hpn : 0 ≤ (z q (T + n)).2 := (h.p_nonneg _).trans i3
      obtain ⟨hm, ha'⟩ := hmemOf (T + n) i1 hpn i4
      obtain ⟨n1, n2⟩ := pstep q (T + n) hm i2 i3
      refine ⟨ha', n1, n2, ?_⟩
      -- `p^q_{t+1} ≤ (f'(a)/G) p^q_t ≤ p^q_t ≤ p(a)`
      have hpos : 0 < (z q (T + n + 1)).1 := ha0.trans_le ha'
      have hR : perWorker' F (z q (T + n + 1)).1 ≤ perWorker' F a :=
        hc.tech.strictAnti.antitoneOn ha0 hpos ha'
      rw [zsucc] at hR ⊢
      simp only at hR ⊢
      have h1 : perWorker' F (gFun F G s (z q (T + n)).1 (z q (T + n)).2) * (z q (T + n)).2 / G
          ≤ (z q (T + n)).2 := by
        rw [div_le_iff₀ hG]
        have := mul_le_mul_of_nonneg_right (hR.trans hfa.le) hpn
        linarith
      have h2 := div_nonneg (hD (T + n + 1)) (pow_pos hG (T + n + 1)).le
      linarith
  -- assemble the equilibrium
  have hall : ∀ t, 0 < (z q t).1 ∧ 0 ≤ (z q t).2 ∧ z q t ∈ gDom F G s := by
    intro t
    rcases Nat.lt_or_ge t T with hlt | hge
    · obtain ⟨b1, -, b3⟩ := hbd t hlt.le
      exact ⟨b1, (h.p_nonneg t).trans b3, hmemT t hlt⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hge
      obtain ⟨i1, -, i3, i4⟩ := inv n
      have hpn : 0 ≤ (z q (T + n)).2 := (h.p_nonneg _).trans i3
      exact ⟨ha0.trans_le i1, hpn, (hmemOf (T + n) i1 hpn i4).1⟩
  refine ⟨fun t => (z q t).1, fun t => (z q t).2, ⟨rfl, fun t => (hall t).1, fun t => (hall t).2.1,
    fun t => (hall t).2.2, fun t => rfl, fun t => rfl⟩, rfl⟩

end IsSystemPath

/-- The limit in the asymptotically bubbly case: `(k_t, p_t, R_t) → (k, p, G)` with
`k = g(k, p)`, `p > 0`, and `f'(k) = G`. -/
def BubblyLimit (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (k p : ℕ → ℝ) : Prop :=
  ∃ kl pl, 0 < kl ∧ 0 < pl ∧ Tendsto k atTop (𝓝 kl) ∧ Tendsto p atTop (𝓝 pl) ∧
    Tendsto (pathR F k) atTop (𝓝 G) ∧ kl = gFun F G s kl pl ∧ perWorker' F kl = G

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc hD

lemma bubblyLimit (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) (hd : Summable (detD G D))
    (hab : IsAsymptoticallyBubbly F G D k p) : BubblyLimit F G s k p := by
  obtain ⟨kl, pl, hkl, hpl, hk, hp, -, he, hf⟩ := limit_of_asymptoticallyBubbly hc hD hK₀ h hd hab
  exact ⟨kl, pl, hkl, hpl, hk, hp, hf ▸ tendsto_pathR hc hk hkl, he, hf⟩

/-- An equilibrium that is not asymptotically bubbly has `b_t → 0`, `p_t → 0`, and either
`k_t → 0` (then it is the unique equilibrium, bubbleless, and `R_t → ∞`), or `k_t → k ∈ 𝒦*`. -/
lemma outcome_of_not_asymptoticallyBubbly (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p)
    (hd : Summable (detD G D)) (hnab : ¬ IsAsymptoticallyBubbly F G D k p) :
    Tendsto (pathB F G D k p) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
      ((Tendsto k atTop (𝓝 0) ∧ Tendsto (pathR F k) atTop atTop ∧
          IsBubbleless (pathR F k) D (pathP G p) ∧
          ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∨
        ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
          Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl))) := by
  rcases longRun hc hD hK₀ h hd with ⟨hb, hp0, hcase⟩ | ⟨hb0, hp0, kl, hm, hk, hR, -⟩ |
      ⟨kl, pl, -, hpl, -, -, hb, -⟩
  · have hb0 : Tendsto (pathB F G D k p) atTop (𝓝 0) := by
      have : pathB F G D k p = fun _ => 0 := funext fun t => by
        simp only [pathB, p_eq_pathV hc hb t, sub_self]
      rw [this]; exact tendsto_const_nhds
    refine ⟨hb0, hp0, ?_⟩
    rcases hcase with ⟨hk0, hR⟩ | ⟨kl, hm, hk, hR, -⟩
    · refine Or.inl ⟨hk0, hR, hb, ?_⟩
      exact (unique_bubbleless_limsup hc hD hK₀ h (Or.inl hk0.limsup_eq)).2
    · exact Or.inr ⟨kl, hm, hk, hR⟩
  · exact ⟨hb0, hp0, Or.inr ⟨kl, hm, hk, hR⟩⟩
  · exact absurd ⟨pl / 2, half_pos hpl, (hb.eventually (lt_mem_nhds (half_lt_self hpl))).mono
      fun t ht => ht.le⟩ hnab

end IsSystemPath

/-- Case 1 of the trichotomy: capital collapse. -/
def CapitalCollapse (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ) : Prop :=
  ∃ k p, IsSystemPath F G s D K₀ k p ∧
    (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∧
    IsBubbleless (pathR F k) D (pathP G p) ∧ Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
    Tendsto (pathR F k) atTop atTop

/-- Case 2 of the trichotomy: bubble necessity. -/
def BubbleNecessity (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ) : Prop :=
  ∃ k p, IsSystemPath F G s D K₀ k p ∧
    (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) ∧
    IsAsymptoticallyBubbly F G D k p ∧ BubblyLimit F G s k p

/-- Case 3 of the trichotomy: indeterminacy (a continuum of equilibria). -/
def Indeterminacy (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ) : Prop :=
  ∃ a b, a < b ∧ equilibriumSet F G s D K₀ = Icc a b ∧
    (∀ k p, IsSystemPath F G s D K₀ k p → a < p 0 → ∀ t, 0 < pathB F G D k p t) ∧
    (∀ k p, IsSystemPath F G s D K₀ k p → p 0 < b →
      Tendsto (pathB F G D k p) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
      ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) ∧
        Tendsto (pathR F k) atTop (𝓝 (perWorker' F kl))) ∧
    (∀ k p, IsSystemPath F G s D K₀ k p → p 0 = b →
      IsAsymptoticallyBubbly F G D k p ∧ BubblyLimit F G s k p)

/-- The three cases exclude each other. -/
lemma trichotomy_exclusive :
    ¬ (CapitalCollapse F G s D K₀ ∧ BubbleNecessity F G s D K₀) ∧
    ¬ (CapitalCollapse F G s D K₀ ∧ Indeterminacy F G s D K₀) ∧
    ¬ (BubbleNecessity F G s D K₀ ∧ Indeterminacy F G s D K₀) := by
  -- a unique equilibrium rules out an interval `[a, b]` with `a < b`
  have noInt : ∀ k p, (∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p) →
      ¬ Indeterminacy F G s D K₀ := by
    rintro k p hu ⟨a, b, hab, hS, -⟩
    have ha : a ∈ equilibriumSet F G s D K₀ := hS ▸ ⟨le_rfl, hab.le⟩
    have hb : b ∈ equilibriumSet F G s D K₀ := hS ▸ ⟨hab.le, le_rfl⟩
    obtain ⟨k₁, p₁, h₁, e₁⟩ := ha
    obtain ⟨k₂, p₂, h₂, e₂⟩ := hb
    have := (hu k₁ p₁ h₁).2
    have := (hu k₂ p₂ h₂).2
    subst_vars
    linarith
  refine ⟨?_, fun ⟨⟨k, p, _, hu, _⟩, hI⟩ => noInt k p hu hI,
    fun ⟨⟨k, p, _, hu, _⟩, hI⟩ => noInt k p hu hI⟩
  rintro ⟨⟨k, p, h, hu, -, hk0, -⟩, ⟨k', p', h', -, -, kl, -, hkl, -, hk, -⟩⟩
  obtain ⟨rfl, -⟩ := hu k' p' h'
  exact hkl.ne' (tendsto_nhds_unique hk hk0)

/-- **Trichotomy under capital over-accumulation.** Suppose Assumptions 1-4 hold,
`g(k, 0) > k` for small `k > 0`, and `f'(k) < G` for all `k ∈ 𝒦*`. Then one of the following
holds, and by `trichotomy_exclusive` exactly one holds.
1. (Capital collapse) There is a unique equilibrium; it is bubbleless and
   `(k_t, p_t, R_t) → (0, 0, ∞)`.
2. (Bubble necessity) There is a unique equilibrium; it is asymptotically bubbly and
   `(k_t, p_t, R_t) → (k, p, G)` with `k = g(k, p)`, `p > 0`, `f'(k) = G`.
3. (Indeterminacy) `𝒫₀ = [p̲₀, p̄₀]` with `p̲₀ < p̄₀`, and
   (a) every `p_0 > p̲₀` is bubbly (`b_t > 0` for all `t`);
   (b) every `p_0 < p̄₀` is asymptotically bubbleless (`b_t → 0`), with `p_t → 0` and
       `k_t → k ∈ 𝒦*`, `R_t → f'(k)`;
   (c) `p_0 = p̄₀` is asymptotically bubbly with the limit of case 2. -/
theorem trichotomy (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D)) (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G) :
    CapitalCollapse F G s D K₀ ∨ BubbleNecessity F G s D K₀ ∨ Indeterminacy F G s D K₀ := by
  unfold CapitalCollapse BubbleNecessity Indeterminacy
  obtain ⟨a, b, hab, hS⟩ := equilibriumSet_eq_Icc hc hD hK₀
  have memS : ∀ k p, IsSystemPath F G s D K₀ k p → p 0 ∈ Icc a b := fun k p h => by
    rw [← hS]; exact ⟨k, p, h, rfl⟩
  have getPath : ∀ q ∈ Icc a b, ∃ k p, IsSystemPath F G s D K₀ k p ∧ p 0 = q := fun q hq => by
    rw [← hS] at hq; exact hq
  -- the top equilibrium cannot converge to `(k, 0)` with `k ∈ 𝒦*`
  have top : ∀ k p, IsSystemPath F G s D K₀ k p → p 0 = b → Tendsto p atTop (𝓝 0) →
      ¬ ∃ kl ∈ steadyStates F G s, Tendsto k atTop (𝓝 kl) := by
    rintro k p h hpb hp0 ⟨kl, hm, hk⟩
    have hev := IsSystemPath.eventually_mem_equilibriumSet hc hD hK₀ hsmall hover h hk hm hp0
    obtain ⟨q, hq, hqb⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [hS] at hq
    have : b < q := hpb ▸ hqb
    linarith [hq.2]
  obtain ⟨k₁, p₁, h₁, e₁⟩ := getPath a ⟨le_rfl, hab⟩
  obtain ⟨k₂, p₂, h₂, e₂⟩ := getPath b ⟨hab, le_rfl⟩
  rcases hab.lt_or_eq with hlt | heq
  · -- a continuum of equilibria
    right; right
    refine ⟨a, b, hlt, hS, ?_, ?_, ?_⟩
    · -- (a) bubbly above the minimum
      intro k p h hp t
      have h1 := IsSystemPath.mono_B hc hD h₁ h (e₁ ▸ hp) t
      have h2 := IsSystemPath.pathB_nonneg hc hD h₁ t
      rw [IsSystemPath.pathB_eq hc] at h2 ⊢
      have hGt := pow_pos hc.hG t
      have h3 : 0 ≤ pathP G p₁ t - fundValue (pathR F k₁) D t := by
        have := (div_nonneg_iff.1 h2)
        rcases this with ⟨h4, -⟩ | ⟨-, h5⟩
        · exact h4
        · linarith
      exact div_pos (by linarith) hGt
    · -- (b) asymptotically bubbleless below the maximum
      intro k p h hpb
      have hnab : ¬ IsAsymptoticallyBubbly F G D k p := by
        intro hab'
        have := (IsSystemPath.asymptoticallyBubbly_unique hc hD hK₀ h hd hab').1.2
          (show b ∈ equilibriumSet F G s D K₀ from ⟨k₂, p₂, h₂, e₂⟩)
        linarith
      obtain ⟨hb0, hp0, hcase⟩ :=
        IsSystemPath.outcome_of_not_asymptoticallyBubbly hc hD hK₀ h hd hnab
      refine ⟨hb0, hp0, ?_⟩
      rcases hcase with ⟨-, -, -, huniq⟩ | hk
      · obtain ⟨-, rfl⟩ := huniq k₂ p₂ h₂
        linarith
      · exact hk
    · -- (c) asymptotically bubbly at the maximum
      intro k p h hpb
      have hab' : IsAsymptoticallyBubbly F G D k p := by
        by_contra hnab
        obtain ⟨-, hp0, hcase⟩ :=
          IsSystemPath.outcome_of_not_asymptoticallyBubbly hc hD hK₀ h hd hnab
        rcases hcase with ⟨-, -, -, huniq⟩ | ⟨kl, hm, hk, -⟩
        · obtain ⟨-, rfl⟩ := huniq k₁ p₁ h₁
          linarith
        · exact top k p h hpb hp0 ⟨kl, hm, hk⟩
      exact ⟨hab', IsSystemPath.bubblyLimit hc hD hK₀ h hd hab'⟩
  · -- a unique equilibrium
    subst heq
    have huniq : ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k₁ ∧ p' = p₁ := by
      intro k' p' h'
      have hm := memS k' p' h'
      exact IsSystemPath.eq_of_p_zero h' h₁ (by rw [e₁]; exact le_antisymm hm.2 hm.1)
    by_cases hab' : IsAsymptoticallyBubbly F G D k₁ p₁
    · exact Or.inr (Or.inl ⟨k₁, p₁, h₁, huniq, hab',
        IsSystemPath.bubblyLimit hc hD hK₀ h₁ hd hab'⟩)
    · obtain ⟨-, hp0, hcase⟩ :=
        IsSystemPath.outcome_of_not_asymptoticallyBubbly hc hD hK₀ h₁ hd hab'
      rcases hcase with ⟨hk0, hR, hb, -⟩ | ⟨kl, hm, hk, -⟩
      · exact Or.inl ⟨k₁, p₁, h₁, huniq, hb, hk0, hp0, hR⟩
      · exact absurd ⟨kl, hm, hk⟩ (top k₁ p₁ h₁ e₁ hp0)

end Tirole.JET
