import Tirole.JET.Monotonicity
import Tirole.JET.Existence

/-!
# The equilibrium set is a nonempty compact interval

JET paper, the proposition on equilibrium monotonicity, item (i): the set `𝒫₀` of
equilibrium initial prices `p_0` is a nonempty compact interval. Also the corollary on
uniqueness of the bubbleless equilibrium: there is at most one bubbleless equilibrium, and
it has `p_0 = min 𝒫₀`.

The proof follows the paper.
* Every path satisfies `k_t ≤ k̄_t` and `p_t ≤ f(k̄_t)`, where `k̄_0 = K₀` and
  `k̄_{t+1} = f(k̄_t) / G` (`capBound`).
* Take initial prices in `𝒫₀` that increase to `sup 𝒫₀` (or decrease to `inf 𝒫₀`). By
  monotonicity, `k_t` and `p_t` are monotone along the sequence and bounded, so they converge.
* The limit capital stays positive: if `k_{t+1}` tended to `0`, then `R_{t+1} = f'(k_{t+1}) → ∞`,
  so old-age consumption `R_{t+1} s(w_t, R_{t+1}) → ∞` by the saving-function lemma. But
  old-age consumption equals `G (f'(k_{t+1}) k_{t+1} + p_{t+1} + d_{t+1}) ≤ G (2 f(k̄_{t+1}) + d_{t+1})`.
* By continuity, the limit solves the equilibrium system (`isSystemPath_of_tendsto`).

Main results:
* `SystemContext.exists_systemPath`: an equilibrium exists (from the existence theorem).
* `equilibriumSet_eq_Icc`: `𝒫₀ = [p̲₀, p̄₀]` with `p̲₀ ≤ p̄₀`.
* `isCompact_equilibriumSet`.
* `IsSystemPath.bubbleless_unique`: a bubbleless equilibrium has `p_0 = min 𝒫₀`, and it is the
  only bubbleless equilibrium.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- The equilibrium set `𝒫₀`: the initial detrended prices `p_0` of solutions of the
equilibrium system. By `nonempty_equilibrium_iff_systemPath`, these are the equilibria. -/
def equilibriumSet (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ) : Set ℝ :=
  {q | ∃ k p, IsSystemPath F G s D K₀ k p ∧ p 0 = q}

/-- The upper bound on capital: `k̄_0 = K₀`, `k̄_{t+1} = f(k̄_t) / G`. -/
noncomputable def capBound (F : ℝ → ℝ → ℝ) (G K₀ : ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => perWorker F (capBound F G K₀ t) / G

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-- The Inada condition in levels: `F_K(K, G^t) → ∞` as `K ↓ 0`. -/
lemma stationary_inada (t : ℕ) : Tendsto (fun K => partialK F K (G ^ t)) (𝓝[>] 0) atTop := by
  have hGt := pow_pos hc.hG t
  have h1 : Tendsto (fun K : ℝ => K / G ^ t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.div_const (G ^ t)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun K hK => div_pos hK hGt)
  refine (hc.tech.inada.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  exact (hc.tech.neo.partialK_eq_perWorker' hK hGt).symm

/-- **Existence.** The equilibrium system has a solution. -/
theorem exists_systemPath (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) :
    ∃ k p, IsSystemPath F G s D K₀ k p := by
  have hE := Economy.stationary_standing (D := D) hc.hG hc.utility hc.tech.neo hD
  refine (nonempty_equilibrium_iff_systemPath hc hD hK₀).1 ?_
  refine exists_equilibrium hE (fun t w R hw hR => ?_) (fun t _ => ?_) hK₀
  · exact ⟨s w R, hc.saving.optimal w R hw hR, fun y hy => hc.saving.unique w R y hw hR hy⟩
  · exact hc.stationary_inada t

end SystemContext

namespace IsSystemPath

variable (hc : SystemContext U F G s) {k p k' p' : ℕ → ℝ}
include hc

/-- `k_t ≤ k̄_t` along every path. -/
lemma k_le_capBound (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) (t : ℕ) :
    k t ≤ capBound F G K₀ t := by
  induction t with
  | zero => simp [capBound, h.k_zero]
  | succ t ih =>
    set r := ReducedEquilibrium.ofSystemPath hc h
    have h1 := r.k_succ_le hc.hG hc.tech hK₀ t
    rw [ReducedEquilibrium.ofSystemPath_k, ReducedEquilibrium.ofSystemPath_k] at h1
    have hf : perWorker F (k t) ≤ perWorker F (capBound F G K₀ t) :=
      hc.tech.neo.mono_K one_pos (h.k_pos t).le ih
    simp only [capBound]
    exact h1.trans (div_le_div_of_nonneg_right hf hc.hG.le)

/-- `p_t ≤ f(k̄_t)` along every path. -/
lemma p_le_capBound (hK₀ : 0 < K₀) (h : IsSystemPath F G s D K₀ k p) (t : ℕ) :
    p t ≤ perWorker F (capBound F G K₀ t) := by
  set r := ReducedEquilibrium.ofSystemPath hc h
  have h1 := r.p_le hc.hG hc.tech hK₀ t
  rw [ReducedEquilibrium.ofSystemPath_p, ReducedEquilibrium.ofSystemPath_k] at h1
  exact h1.trans (hc.tech.neo.mono_K one_pos (h.k_pos t).le (k_le_capBound hc hK₀ h t))

/-- Weak monotonicity: if `p_0 ≤ p_0'`, then `k_t' ≤ k_t` and `p_t ≤ p_t'` for all `t`. -/
lemma mono_le (h : IsSystemPath F G s D K₀ k p) (h' : IsSystemPath F G s D K₀ k' p')
    (h0 : p 0 ≤ p' 0) (t : ℕ) : k' t ≤ k t ∧ p t ≤ p' t := by
  rcases h0.lt_or_eq with hlt | heq
  · exact ⟨((mono hc h h' hlt).1 t).1, ((mono hc h h' hlt).1 t).2.le⟩
  · obtain ⟨e1, e2⟩ := eq_of_p_zero h h' heq
    rw [e1, e2]
    exact ⟨le_rfl, le_rfl⟩

end IsSystemPath

section Limit

variable (hc : SystemContext U F G s)
include hc

/-- **Limits of approximate equilibria are equilibria.** Let `(k^n_t, p^n_t)` be positive
paths with `k^n_0 = K₀`, `k^n_t ≤ k̄_t`, and `p^n_t ≤ f(k̄_t)`, which at each date `t` satisfy
the equilibrium system for all large `n`. If they converge date by date, the limit solves the
equilibrium system. The key step is that limit capital stays positive. This form also covers
truncated (finite-horizon) paths. -/
theorem isSystemPath_of_tendsto_of_eventually (hK₀ : 0 < K₀) {k p : ℕ → ℕ → ℝ} {kl pl : ℕ → ℝ}
    (hk0 : ∀ n, k n 0 = K₀) (hkpos : ∀ n t, 0 < k n t) (hpnn : ∀ n t, 0 ≤ p n t)
    (hkb : ∀ n t, k n t ≤ capBound F G K₀ t)
    (hpb : ∀ n t, p n t ≤ perWorker F (capBound F G K₀ t))
    (hsys : ∀ t, ∀ᶠ n in atTop, (k n t, p n t) ∈ gDom F G s ∧
      k n (t + 1) = gFun F G s (k n t) (p n t) ∧
      p n (t + 1) = perWorker' F (k n (t + 1)) * p n t / G - D (t + 1) / G ^ (t + 1))
    (hk : ∀ t, Tendsto (fun n => k n t) atTop (𝓝 (kl t)))
    (hp : ∀ t, Tendsto (fun n => p n t) atTop (𝓝 (pl t))) :
    IsSystemPath F G s D K₀ kl pl := by
  have hG := hc.hG
  have hpl : ∀ t, 0 ≤ pl t := fun t => ge_of_tendsto' (hp t) fun n => hpnn n t
  have hkl0 : ∀ t, 0 ≤ kl t := fun t => ge_of_tendsto' (hk t) fun n => (hkpos n t).le
  -- market clearing along each path: `s(w_t, R_{t+1}) = G k_{t+1} + p_t`
  have hres : ∀ t, ∀ᶠ n in atTop, s (wageFn F (k n t)) (perWorker' F (k n (t + 1))) =
      G * k n (t + 1) + p n t := by
    intro t
    filter_upwards [hsys t] with n hn
    have := hc.resid_g hn.1
    rw [← hn.2.1] at this
    simp only [gResid] at this
    linarith
  have hw : ∀ t, 0 < kl t →
      Tendsto (fun n => wageFn F (k n t)) atTop (𝓝 (wageFn F (kl t))) := fun t ht =>
    (hc.wageFn_continuousOn.continuousAt (Ioi_mem_nhds ht)).tendsto.comp (hk t)
  have hR : ∀ t, 0 < kl t →
      Tendsto (fun n => perWorker' F (k n t)) atTop (𝓝 (perWorker' F (kl t))) := fun t ht =>
    (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds ht)).tendsto.comp (hk t)
  have hkl_zero : kl 0 = K₀ := by
    have := hk 0
    rw [show (fun n => k n 0) = fun _ => K₀ from funext hk0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  -- limit capital is positive
  have hpos : ∀ t, 0 < kl t := by
    intro t
    induction t with
    | zero => rw [hkl_zero]; exact hK₀
    | succ t ih =>
      rcases (hkl0 (t + 1)).lt_or_eq with hlt | heq
      · exact hlt
      exfalso
      -- `k_{t+1} → 0⁺`, so `R_{t+1} → ∞`
      have hk0' : Tendsto (fun n => k n (t + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨heq ▸ hk (t + 1),
          Eventually.of_forall fun n => hkpos n (t + 1)⟩
      have hRinf : Tendsto (fun n => perWorker' F (k n (t + 1))) atTop atTop :=
        hc.tech.inada.comp hk0'
      -- wages stay near `w > 0`
      set w := wageFn F (kl t) with hw_def
      have hwpos : 0 < w := hc.tech.neo.wageFn_pos ih
      have hwev : ∀ᶠ n in atTop, wageFn F (k n t) ∈ Icc (w / 2) (2 * w) :=
        (hw t ih).eventually (Icc_mem_nhds (by linarith) (by linarith))
      -- the bound on old-age consumption
      set B := perWorker F (capBound F G K₀ (t + 1))
      set c := G * (D (t + 1) / G ^ (t + 1))
      obtain ⟨Rb, -, hRb⟩ := hc.saving.uniform_tendsto hc.utility (half_pos hwpos)
        (b := 2 * w) (G * B + G * B + c + 1)
      obtain ⟨n, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ :=
        (((hwev.and (hRinf.eventually_ge_atTop Rb)).and (hsys t)).and (hres t)).exists
      have hbig := hRb _ hn2 _ hn1
      rw [hn4] at hbig
      -- `R (G x + q) = G (R x) + G p_{t+1} + c`
      set x := k n (t + 1)
      set R := perWorker' F x
      have hx := hkpos n (t + 1)
      have hps := hn3.2.2
      have hRq : R * p n t = G * p n (t + 1) + c := by
        simp only [c]; rw [hps]; field_simp; ring
      have hRx : R * x ≤ perWorker F x := by
        have := hc.tech.neo.wageFn_pos hx
        simp only [wageFn] at this; linarith
      have hfx : perWorker F x ≤ B := hc.tech.neo.mono_K one_pos hx.le (hkb n (t + 1))
      have hpB := hpb n (t + 1)
      have e : R * (G * x + p n t) = G * (R * x) + G * p n (t + 1) + c := by
        rw [mul_add, hRq]; ring
      rw [e] at hbig
      have h1 : G * (R * x) ≤ G * B := mul_le_mul_of_nonneg_left (hRx.trans hfx) hG.le
      have h2 : G * p n (t + 1) ≤ G * B := mul_le_mul_of_nonneg_left hpB hG.le
      linarith
  -- market clearing in the limit
  have hres_l : ∀ t, s (wageFn F (kl t)) (perWorker' F (kl (t + 1))) =
      G * kl (t + 1) + pl t := by
    intro t
    have hs := hc.saving.continuousOn hc.utility
    have hsat : ContinuousAt (fun q : ℝ × ℝ => s q.1 q.2)
        (wageFn F (kl t), perWorker' F (kl (t + 1))) :=
      hs.continuousAt (prod_mem_nhds (Ioi_mem_nhds (hc.tech.neo.wageFn_pos (hpos t)))
        (Ioi_mem_nhds (hc.tech.neo.perWorker'_pos (hpos (t + 1)))))
    have h1 : Tendsto (fun n => s (wageFn F (k n t)) (perWorker' F (k n (t + 1)))) atTop
        (𝓝 (s (wageFn F (kl t)) (perWorker' F (kl (t + 1))))) :=
      hsat.tendsto.comp ((hw t (hpos t)).prodMk_nhds (hR (t + 1) (hpos (t + 1))))
    have h2 : Tendsto (fun n => G * k n (t + 1) + p n t) atTop (𝓝 (G * kl (t + 1) + pl t)) :=
      ((hk (t + 1)).const_mul G).add (hp t)
    exact tendsto_nhds_unique (h1.congr' (hres t)) h2
  have hg : ∀ t, (kl t, pl t) ∈ gDom F G s ∧ kl (t + 1) = gFun F G s (kl t) (pl t) := by
    intro t
    refine hc.eq_g (hpos t) (hpl t) (hpos (t + 1)) ?_
    simp only [gResid]
    linarith [hres_l t]
  refine ⟨hkl_zero, hpos, hpl, fun t => (hg t).1, fun t => (hg t).2, fun t => ?_⟩
  have h1 : Tendsto (fun n => p n (t + 1)) atTop
      (𝓝 (perWorker' F (kl (t + 1)) * pl t / G - D (t + 1) / G ^ (t + 1))) := by
    refine Tendsto.congr' ?_ ((((hR (t + 1) (hpos (t + 1))).mul (hp t)).div_const G).sub_const _)
    filter_upwards [hsys t] with n hn
    exact hn.2.2.symm
  exact tendsto_nhds_unique (hp (t + 1)) h1

/-- **Limits of equilibria are equilibria.** If solutions of the equilibrium system converge
date by date, the limit is a solution. -/
theorem isSystemPath_of_tendsto (hK₀ : 0 < K₀) {k p : ℕ → ℕ → ℝ} {kl pl : ℕ → ℝ}
    (h : ∀ n, IsSystemPath F G s D K₀ (k n) (p n))
    (hk : ∀ t, Tendsto (fun n => k n t) atTop (𝓝 (kl t)))
    (hp : ∀ t, Tendsto (fun n => p n t) atTop (𝓝 (pl t))) :
    IsSystemPath F G s D K₀ kl pl :=
  isSystemPath_of_tendsto_of_eventually hc hK₀ (fun n => (h n).k_zero) (fun n => (h n).k_pos)
    (fun n => (h n).p_nonneg) (fun n => IsSystemPath.k_le_capBound hc hK₀ (h n))
    (fun n => IsSystemPath.p_le_capBound hc hK₀ (h n))
    (fun t => Eventually.of_forall fun n => ⟨(h n).mem t, (h n).k_succ t, (h n).p_succ t⟩) hk hp

/-- The limit of a monotone sequence of equilibrium prices is an equilibrium price. -/
theorem mem_equilibriumSet_of_tendsto (hK₀ : 0 < K₀) {u : ℕ → ℝ} {q : ℝ}
    (hu : ∀ n, u n ∈ equilibriumSet F G s D K₀) (hmono : Monotone u ∨ Antitone u)
    (hlim : Tendsto u atTop (𝓝 q)) : q ∈ equilibriumSet F G s D K₀ := by
  choose k p h h0 using hu
  have kb : ∀ n t, 0 ≤ k n t ∧ k n t ≤ capBound F G K₀ t := fun n t =>
    ⟨((h n).k_pos t).le, IsSystemPath.k_le_capBound hc hK₀ (h n) t⟩
  have pb : ∀ n t, 0 ≤ p n t ∧ p n t ≤ perWorker F (capBound F G K₀ t) := fun n t =>
    ⟨(h n).p_nonneg t, IsSystemPath.p_le_capBound hc hK₀ (h n) t⟩
  have hconv : ∀ t, (∃ l, Tendsto (fun n => k n t) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (fun n => p n t) atTop (𝓝 l) := by
    intro t
    rcases hmono with hm | hm
    · have hk' : Antitone (fun n => k n t) := fun n m hnm =>
        (IsSystemPath.mono_le hc (h n) (h m) (by rw [h0, h0]; exact hm hnm) t).1
      have hp' : Monotone (fun n => p n t) := fun n m hnm =>
        (IsSystemPath.mono_le hc (h n) (h m) (by rw [h0, h0]; exact hm hnm) t).2
      exact ⟨⟨_, tendsto_atTop_ciInf hk' ⟨0, by rintro _ ⟨n, rfl⟩; exact (kb n t).1⟩⟩,
        ⟨_, tendsto_atTop_ciSup hp' ⟨_, by rintro _ ⟨n, rfl⟩; exact (pb n t).2⟩⟩⟩
    · have hk' : Monotone (fun n => k n t) := fun n m hnm =>
        (IsSystemPath.mono_le hc (h m) (h n) (by rw [h0, h0]; exact hm hnm) t).1
      have hp' : Antitone (fun n => p n t) := fun n m hnm =>
        (IsSystemPath.mono_le hc (h m) (h n) (by rw [h0, h0]; exact hm hnm) t).2
      exact ⟨⟨_, tendsto_atTop_ciSup hk' ⟨_, by rintro _ ⟨n, rfl⟩; exact (kb n t).2⟩⟩,
        ⟨_, tendsto_atTop_ciInf hp' ⟨0, by rintro _ ⟨n, rfl⟩; exact (pb n t).1⟩⟩⟩
  choose kl hkl using fun t => (hconv t).1
  choose pl hpl using fun t => (hconv t).2
  refine ⟨kl, pl, isSystemPath_of_tendsto hc hK₀ h hkl hpl, ?_⟩
  have := hpl 0
  rw [show (fun n => p n 0) = u from funext h0] at this
  exact tendsto_nhds_unique this hlim

/-- Equilibrium prices lie in `[0, f(K₀)]`. -/
lemma equilibriumSet_subset (hK₀ : 0 < K₀) :
    equilibriumSet F G s D K₀ ⊆ Icc 0 (perWorker F K₀) := by
  rintro q ⟨k, p, h, rfl⟩
  exact ⟨h.p_nonneg 0, IsSystemPath.p_le_capBound hc hK₀ h 0⟩

/-- **The equilibrium set is a nonempty compact interval** `[p̲₀, p̄₀]`. -/
theorem equilibriumSet_eq_Icc (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) :
    ∃ a b, a ≤ b ∧ equilibriumSet F G s D K₀ = Icc a b := by
  set S := equilibriumSet F G s D K₀ with hS
  have hne : S.Nonempty := by
    obtain ⟨k, p, h⟩ := hc.exists_systemPath hD hK₀
    exact ⟨p 0, k, p, h, rfl⟩
  have hsub := equilibriumSet_subset hc (D := D) hK₀
  have hA : BddAbove S := ⟨perWorker F K₀, fun q hq => (hsub hq).2⟩
  have hB : BddBelow S := ⟨0, fun q hq => (hsub hq).1⟩
  have hb : sSup S ∈ S := by
    obtain ⟨u, hu, -, hlim, hmem⟩ := (isLUB_csSup hne hA).exists_seq_monotone_tendsto hne
    exact mem_equilibriumSet_of_tendsto hc hK₀ hmem (Or.inl hu) hlim
  have ha : sInf S ∈ S := by
    obtain ⟨u, hu, -, hlim, hmem⟩ := (isGLB_csInf hne hB).exists_seq_antitone_tendsto hne
    exact mem_equilibriumSet_of_tendsto hc hK₀ hmem (Or.inr hu) hlim
  refine ⟨sInf S, sSup S, csInf_le_csSup hne hB hA, ?_⟩
  ext q
  constructor
  · intro hq
    exact ⟨csInf_le hB hq, le_csSup hA hq⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k₁, p₁, H₁, e₁⟩ := ha
    obtain ⟨k₂, p₂, H₂, e₂⟩ := hb
    exact ⟨_, _, exists_systemPath_between hc H₁ H₂ (e₁ ▸ h1) (e₂ ▸ h2), by simp [pathFrom]⟩

/-- The equilibrium set is compact. -/
theorem isCompact_equilibriumSet (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) :
    IsCompact (equilibriumSet F G s D K₀) := by
  obtain ⟨a, b, -, e⟩ := equilibriumSet_eq_Icc hc hD hK₀
  rw [e]
  exact isCompact_Icc

end Limit

/-! ## Uniqueness of the bubbleless equilibrium -/

namespace IsSystemPath

variable (hc : SystemContext U F G s) {k p k' p' : ℕ → ℝ}
include hc

/-- A bubbleless equilibrium has the lowest initial price. -/
lemma le_of_isBubbleless (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p)
    (hb : IsBubbleless (pathR F k) D (pathP G p)) (h' : IsSystemPath F G s D K₀ k' p') :
    p 0 ≤ p' 0 := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 := mono_B hc hD h' h hlt 0
  have h2 := fundValue_eq_of_isBubbleless hb 0
  have h3 := fundValue_le (pathR_pos hc h') hD (noArbitrage hc h') (pathP_nonneg hc h') 0
  linarith

/-- **Uniqueness of the bubbleless equilibrium.** A bubbleless equilibrium has
`p_0 = min 𝒫₀`, and every bubbleless equilibrium equals it. -/
theorem bubbleless_unique (hD : ∀ t, 0 ≤ D t) (h : IsSystemPath F G s D K₀ k p)
    (hb : IsBubbleless (pathR F k) D (pathP G p)) :
    IsLeast (equilibriumSet F G s D K₀) (p 0) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → IsBubbleless (pathR F k') D (pathP G p') →
        k' = k ∧ p' = p := by
  refine ⟨⟨⟨k, p, h, rfl⟩, ?_⟩, fun k' p' h' hb' => ?_⟩
  · rintro q ⟨k', p', h', rfl⟩
    exact le_of_isBubbleless hc hD h hb h'
  · have e := le_antisymm (le_of_isBubbleless hc hD h' hb' h) (le_of_isBubbleless hc hD h hb h')
    exact eq_of_p_zero h' h e

end IsSystemPath

end Tirole.JET
