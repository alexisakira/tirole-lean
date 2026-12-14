import Tirole.JET.Trichotomy

/-!
# Collapse-bubble dichotomy under the bubble necessity condition

JET paper, the theorem on the collapse-bubble dichotomy. Let `k*` be the limit of the Diamond
path. If `f'(k) < G_d` for all `k ∈ 𝒦* ∩ (0, k*]`, then the equilibrium is unique, and it is
either the capital-collapse equilibrium or the asymptotically bubbly one. If the condition holds
on all of `𝒦*`, there is a threshold `κ ∈ [0, ∞]` for initial capital: capital collapse below
`κ`, bubble necessity above `κ`.

`G_d = limsup D_t^{1/t}` is not used directly (the real `limsup` is junk when unbounded). For
`R ≥ 0`, `R < G_d` holds exactly when there is `c > R` with `c^t < D_t` for infinitely many `t`;
this is `RateBelowGd D R`. Unlike the trichotomy, this result does not need `g(k, 0) > k` for
small `k`.

Main results:
* `IsSystemPath.collapse_or_bubbly`: every equilibrium is either bubbleless with
  `(k_t, p_t, R_t) → (0, 0, ∞)`, or asymptotically bubbly.
* `collapse_or_bubble`: the first part of the theorem.
* `bubbleNecessity_mono`: bubble necessity at `k_0` implies it at every `k_0' > k_0`.
* `collapse_bubble_threshold`: the threshold `κ`.

The proof follows the paper.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- `R < G_d`, stated without `limsup`: some `c > R` has `c^t < D_t` for infinitely many `t`. -/
def RateBelowGd (D : ℕ → ℝ) (R : ℝ) : Prop := ∃ c > R, ∃ᶠ t in atTop, c ^ t < D t

namespace IsSystemPath

variable (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) {k p : ℕ → ℝ}
include hc hD

/-- Under the bubble necessity condition on `𝒦* ∩ (0, k*]`, every equilibrium is either
bubbleless with capital collapse, or asymptotically bubbly. -/
theorem collapse_or_bubbly (hK₀ : 0 < K₀) (hd : Summable (detD G D)) {kstar : ℝ}
    (hkstar : Tendsto (diamondPath F G s K₀) atTop (𝓝 kstar))
    (hnec : ∀ kl ∈ steadyStates F G s, kl ≤ kstar → RateBelowGd D (perWorker' F kl))
    (h : IsSystemPath F G s D K₀ k p) :
    (IsBubbleless (pathR F k) D (pathP G p) ∧ Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
      Tendsto (pathR F k) atTop atTop) ∨ IsAsymptoticallyBubbly F G D k p := by
  have hG := hc.hG
  -- a limit of `k_t` is at most `k*`
  have hle : ∀ {kl}, Tendsto k atTop (𝓝 kl) → kl ≤ kstar := fun hk =>
    le_of_tendsto_of_tendsto' hk hkstar fun t => h.k_le_diamondPath hc t
  rcases longRun hc hD hK₀ h hd with ⟨hb, hp0, ⟨hk0, hR⟩ | ⟨kl, hm, hk, -, hGle⟩⟩ |
      ⟨-, -, kl, hm, hk, -, -, hev⟩ | ⟨kl, pl, -, hpl, -, -, hb, -⟩
  · exact Or.inl ⟨hb, hk0, hp0, hR⟩
  · -- bubbleless with `k_t → k ∈ 𝒦*` and `f'(k) ≥ G`: impossible since `G_d ≤ G`
    exfalso
    obtain ⟨c, hcR, hfreq⟩ := hnec kl hm (hle hk)
    have hcG : G ≤ c := hGle.trans hcR.le
    have hsmall : ∀ᶠ t in atTop, D t < G ^ t := by
      filter_upwards [hd.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)] with t ht
      have hGt := pow_pos hG t
      simp only [detD] at ht
      rwa [div_lt_one hGt] at ht
    obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually hsmall).exists
    have := pow_le_pow_left₀ hG.le hcG t
    linarith
  · -- asymptotically bubbleless: `f'(k) ≥ G_d` contradicts the condition
    exfalso
    obtain ⟨c, hcR, hfreq⟩ := hnec kl hm (hle hk)
    obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually (hev c hcR)).exists
    linarith
  · exact Or.inr ⟨pl / 2, half_pos hpl, (hb.eventually (lt_mem_nhds (half_lt_self hpl))).mono
      fun t ht => ht.le⟩

end IsSystemPath

/-- **Collapse-bubble dichotomy.** Suppose Assumptions 1-4 hold, `k*` is the limit of the
Diamond path, and `f'(k) < G_d` for all `k ∈ 𝒦* ∩ (0, k*]`. Then the equilibrium is unique, and
either capital collapse or bubble necessity (cases 1 or 2 of the trichotomy) occurs. -/
theorem collapse_or_bubble (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D)) {kstar : ℝ}
    (hkstar : Tendsto (diamondPath F G s K₀) atTop (𝓝 kstar))
    (hnec : ∀ kl ∈ steadyStates F G s, kl ≤ kstar → RateBelowGd D (perWorker' F kl)) :
    CapitalCollapse F G s D K₀ ∨ BubbleNecessity F G s D K₀ := by
  have dich := fun {k p : ℕ → ℝ} (h : IsSystemPath F G s D K₀ k p) =>
    IsSystemPath.collapse_or_bubbly hc hD hK₀ hd hkstar hnec h
  -- a bubbleless and an asymptotically bubbly equilibrium coincide
  have mixed : ∀ k₁ p₁ k₂ p₂, IsSystemPath F G s D K₀ k₁ p₁ →
      IsBubbleless (pathR F k₁) D (pathP G p₁) → IsSystemPath F G s D K₀ k₂ p₂ →
      IsAsymptoticallyBubbly F G D k₂ p₂ → k₂ = k₁ ∧ p₂ = p₁ := by
    intro k₁ p₁ k₂ p₂ h₁ hb₁ h₂ hab₂
    have hu₁ := (IsSystemPath.bubbleless_unique hc hD h₁ hb₁)
    have hu₂ := IsSystemPath.asymptoticallyBubbly_unique hc hD hK₀ h₂ hd hab₂
    have hle : p₁ 0 ≤ p₂ 0 := hu₁.1.2 ⟨k₂, p₂, h₂, rfl⟩
    rcases hle.lt_or_eq with hlt | heq
    · exfalso
      set q := (p₁ 0 + p₂ 0) / 2 with hq_def
      have h₃ := exists_systemPath_between hc h₁ h₂ (q := q) (by rw [hq_def]; linarith) (by rw [hq_def]; linarith)
      set k₃ := fun t => (pathFrom F G s D K₀ q t).1
      set p₃ := fun t => (pathFrom F G s D K₀ q t).2
      have hq : p₃ 0 = q := rfl
      rcases dich h₃ with ⟨hb₃, -⟩ | hab₃
      · have := (hu₁.2 k₃ p₃ h₃ hb₃).2
        rw [this] at hq
        linarith [hq_def]
      · have := (hu₂.2 k₃ p₃ h₃ hab₃).2
        rw [this] at hq
        linarith [hq_def]
    · obtain ⟨e1, e2⟩ := IsSystemPath.eq_of_p_zero h₂ h₁ heq.symm
      exact ⟨e1, e2⟩
  -- any two equilibria coincide
  have uniq : ∀ k₁ p₁ k₂ p₂, IsSystemPath F G s D K₀ k₁ p₁ → IsSystemPath F G s D K₀ k₂ p₂ →
      k₂ = k₁ ∧ p₂ = p₁ := by
    intro k₁ p₁ k₂ p₂ h₁ h₂
    rcases dich h₁ with ⟨hb₁, -⟩ | hab₁ <;> rcases dich h₂ with ⟨hb₂, -⟩ | hab₂
    · exact (IsSystemPath.bubbleless_unique hc hD h₁ hb₁).2 k₂ p₂ h₂ hb₂
    · exact mixed k₁ p₁ k₂ p₂ h₁ hb₁ h₂ hab₂
    · obtain ⟨e1, e2⟩ := mixed k₂ p₂ k₁ p₁ h₂ hb₂ h₁ hab₁
      exact ⟨e1.symm, e2.symm⟩
    · exact (IsSystemPath.asymptoticallyBubbly_unique hc hD hK₀ h₁ hd hab₁).2 k₂ p₂ h₂ hab₂
  obtain ⟨k, p, h⟩ := hc.exists_systemPath hD hK₀
  have hu : ∀ k' p', IsSystemPath F G s D K₀ k' p' → k' = k ∧ p' = p :=
    fun k' p' h' => uniq k p k' p' h h'
  rcases dich h with ⟨hb, hk0, hp0, hR⟩ | hab
  · exact Or.inl ⟨k, p, h, hu, hb, hk0, hp0, hR⟩
  · exact Or.inr ⟨k, p, h, hu, hab, IsSystemPath.bubblyLimit hc hD hK₀ h hd hab⟩

/-- If the bubble necessity condition holds on all of `𝒦*`, the dichotomy holds for every
initial capital. -/
theorem collapse_or_bubble' (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hd : Summable (detD G D))
    (hnec : ∀ kl ∈ steadyStates F G s, RateBelowGd D (perWorker' F kl)) :
    CapitalCollapse F G s D K₀ ∨ BubbleNecessity F G s D K₀ := by
  obtain ⟨kstar, hkstar, -⟩ := hc.diamondPath_converges hK₀
  exact collapse_or_bubble hc hD hK₀ hd hkstar fun kl hm _ => hnec kl hm

/-- **Bubble necessity is monotone in initial capital.** If the condition holds on all of `𝒦*`
and the equilibrium from `k_0` is asymptotically bubbly, so is the equilibrium from any
`k_0' > k_0`. -/
theorem bubbleNecessity_mono (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t)
    (hd : Summable (detD G D))
    (hnec : ∀ kl ∈ steadyStates F G s, RateBelowGd D (perWorker' F kl)) {K₀' : ℝ}
    (hK₀ : 0 < K₀) (hlt : K₀ < K₀') (hBN : BubbleNecessity F G s D K₀) :
    BubbleNecessity F G s D K₀' := by
  have hG := hc.hG
  have hK₀' : 0 < K₀' := hK₀.trans hlt
  obtain ⟨k, p, h, -, hab, -⟩ := hBN
  obtain ⟨kl, pl, hkl, hpl, hk, hp, -⟩ :=
    IsSystemPath.limit_of_asymptoticallyBubbly hc hD hK₀ h hd hab
  rcases collapse_or_bubble' hc hD hK₀' hd hnec with ⟨k', p', h', -, -, hk'0, hp'0, -⟩ | hBN'
  swap
  · exact hBN'
  exfalso
  -- the price step: if `k'_{m+1} ≤ k_{m+1}` and `p_m < p'_m`, then `p_{m+1} < p'_{m+1}`
  have pstep : ∀ m, k' (m + 1) ≤ k (m + 1) → p m < p' m → p (m + 1) < p' (m + 1) := by
    intro m hkm hpm
    have hR : perWorker' F (k (m + 1)) ≤ perWorker' F (k' (m + 1)) :=
      hc.tech.strictAnti.antitoneOn (h'.k_pos _) (h.k_pos _) hkm
    have hR0 := hc.tech.neo.perWorker'_pos (h.k_pos (m + 1))
    have h1 : perWorker' F (k (m + 1)) * p m < perWorker' F (k' (m + 1)) * p' m :=
      calc perWorker' F (k (m + 1)) * p m < perWorker' F (k (m + 1)) * p' m :=
            mul_lt_mul_of_pos_left hpm hR0
        _ ≤ perWorker' F (k' (m + 1)) * p' m :=
            mul_le_mul_of_nonneg_right hR (h'.p_nonneg m)
    have h2 := div_lt_div_of_pos_right h1 hG
    rw [h.p_succ m, h'.p_succ m]
    linarith
  -- the capital step: if `k'_m ≤ k_m` and `p_m < p'_m`, then `k'_{m+1} ≤ k_{m+1}`
  have kstep : ∀ m, k' m ≤ k m → p m < p' m → k' (m + 1) ≤ k (m + 1) := by
    intro m hkm hpm
    rw [h.k_succ m, h'.k_succ m]
    exact hc.g_le_of_le (h'.mem m) hkm (h.p_nonneg m) hpm.le
  -- a first date `n + 1` with `k'_{n+1} ≤ k_{n+1}`
  have hex : ∃ t, k' t ≤ k t := by
    have h1 := hk'0.eventually (gt_mem_nhds (half_pos hkl))
    have h2 := hk.eventually (lt_mem_nhds (half_lt_self hkl))
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    exact ⟨t, by linarith⟩
  classical
  set t₀ := Nat.find hex with ht₀
  have hspec : k' t₀ ≤ k t₀ := Nat.find_spec hex
  have ht₀pos : t₀ ≠ 0 := by
    intro h0
    rw [h0, h.k_zero, h'.k_zero] at hspec
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ht₀pos
  have hprev : k n < k' n := by
    have := Nat.find_min hex (show n < t₀ by omega)
    push Not at this
    exact this
  -- `p'_n > p_n`, otherwise `k'_{n+1} > k_{n+1}`
  have hpn : p n < p' n := by
    by_contra hle
    push Not at hle
    have hmem := (hc.mem_gDom_of_le (h.mem n) hprev.le (h.p_nonneg n) le_rfl).1
    have h1 := hc.g_strictMono_k (h.mem n) hmem hprev
    have h2 := hc.g_le_of_le hmem le_rfl (h'.p_nonneg n) hle
    have h3 : k (n + 1) < k' (n + 1) := by rw [h.k_succ n, h'.k_succ n]; linarith
    rw [hn] at hspec
    linarith
  have hkn1 : k' (n + 1) ≤ k (n + 1) := by rw [hn] at hspec; exact hspec
  -- from then on `k'_m ≤ k_m` and `p_m < p'_m`
  have inv : ∀ m, n + 1 ≤ m → k' m ≤ k m ∧ p m < p' m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hkn1, pstep n hkn1 hpn⟩
    | succ m _ ih =>
      have hk1 := kstep m ih.1 ih.2
      exact ⟨hk1, pstep m hk1 ih.2⟩
  have hev : ∀ᶠ m in atTop, p m ≤ p' m :=
    eventually_atTop.2 ⟨n + 1, fun m hm => (inv m hm).2.le⟩
  have := le_of_tendsto_of_tendsto hp hp'0 hev
  linarith

/-- **Threshold for initial capital.** If `f'(k) < G_d` for all `k ∈ 𝒦*`, there is
`κ ∈ [0, ∞]` such that capital collapse occurs if `k_0 < κ` and bubble necessity occurs if
`k_0 > κ`. -/
theorem collapse_bubble_threshold (hc : SystemContext U F G s) (hD : ∀ t, 0 ≤ D t)
    (hd : Summable (detD G D))
    (hnec : ∀ kl ∈ steadyStates F G s, RateBelowGd D (perWorker' F kl)) :
    ∃ κ : EReal, 0 ≤ κ ∧ ∀ K₀ : ℝ, 0 < K₀ →
      ((K₀ : EReal) < κ → CapitalCollapse F G s D K₀) ∧
      (κ < K₀ → BubbleNecessity F G s D K₀) := by
  set S : Set ℝ := {x | 0 < x ∧ BubbleNecessity F G s D x}
  refine ⟨sInf ((fun x : ℝ => (x : EReal)) '' S), ?_, fun K₀ hK₀ => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_nonneg.2 hx.1.le
  · rcases collapse_or_bubble' hc hD hK₀ hd hnec with hCC | hBN
    · exact hCC
    · exfalso
      have : sInf ((fun x : ℝ => (x : EReal)) '' S) ≤ K₀ := sInf_le ⟨K₀, ⟨hK₀, hBN⟩, rfl⟩
      exact absurd hlt (not_lt.2 this)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := sInf_lt_iff.1 hlt
    exact bubbleNecessity_mono hc hD hd hnec hx.1 (EReal.coe_lt_coe_iff.1 hxlt) hx.2

end Tirole.JET
