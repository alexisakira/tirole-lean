import Tirole.JET.EquilibriumSystem

/-!
# The Diamond model without the asset

JET paper, the lemma on the Diamond model at the start of the section on the global
characterization of equilibria. Without the asset, capital follows `k*_{t+1} = g(k*_t, 0)`
with `k*_0 = K₀` (`diamondPath`). Let `𝒦* = {k > 0 : k = g(k, 0)}` (`steadyStates`).

* `diamondPath_converges`: `k*_t → k*` with `k* = 0` or `k* ∈ 𝒦*`.
* `diamondPath_converges_pos`: if `g(k, 0) > k` for all small `k > 0`, then `𝒦*` is compact
  and `k* ∈ 𝒦*` (so `𝒦*` is nonempty).
* `IsSystemPath.k_le_diamondPath`: in every equilibrium, `k_t ≤ k*_t`.

The proof follows the paper. The map `m(k) = g(k, 0)` is continuous and strictly increasing,
so `k*_t` is monotone. It is bounded because `m(k) < k` for large `k`.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- Capital in the Diamond model: `k*_0 = K₀`, `k*_{t+1} = g(k*_t, 0)`. -/
noncomputable def diamondPath (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (K₀ : ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => gFun F G s (diamondPath F G s K₀ t) 0

/-- Steady states of the Diamond model: `𝒦* = {k > 0 : k = g(k, 0)}`. -/
def steadyStates (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) : Set ℝ :=
  {k | 0 < k ∧ gFun F G s k 0 = k}

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

lemma diamondPath_pos (hK₀ : 0 < K₀) (t : ℕ) : 0 < diamondPath F G s K₀ t := by
  induction t with
  | zero => exact hK₀
  | succ t ih => exact hc.g_pos (hc.mem_gDom_zero ih)

/-- `m(k) = g(k, 0)` is continuous on `(0, ∞)`. -/
lemma continuousOn_g_zero : ContinuousOn (fun k => gFun F G s k 0) (Ioi 0) :=
  hc.continuousOn_g.comp (f := fun k : ℝ => ((k, 0) : ℝ × ℝ)) (by fun_prop)
    fun _ hk => hc.mem_gDom_zero hk

/-- `m(k) = g(k, 0)` is strictly increasing on `(0, ∞)`. -/
lemma strictMonoOn_g_zero : StrictMonoOn (fun k => gFun F G s k 0) (Ioi 0) :=
  fun _ hk _ hk' hlt => hc.g_strictMono_k (hc.mem_gDom_zero hk) (hc.mem_gDom_zero hk') hlt

/-- `k*_t` is monotone or antitone. -/
lemma diamondPath_monotone_or_antitone (hK₀ : 0 < K₀) :
    Monotone (diamondPath F G s K₀) ∨ Antitone (diamondPath F G s K₀) := by
  set x := diamondPath F G s K₀
  have hx := hc.diamondPath_pos hK₀
  have mono := hc.strictMonoOn_g_zero.monotoneOn
  rcases le_total (x 0) (x 1) with h | h
  · left
    refine monotone_nat_of_le_succ fun t => ?_
    induction t with
    | zero => exact h
    | succ t ih => exact mono (hx t) (hx (t + 1)) ih
  · right
    refine antitone_nat_of_succ_le fun t => ?_
    induction t with
    | zero => exact h
    | succ t ih => exact mono (hx (t + 1)) (hx t) ih

/-- `k*_t` is bounded. -/
lemma diamondPath_le (hK₀ : 0 < K₀) : ∃ M, ∀ t, diamondPath F G s K₀ t ≤ M := by
  obtain ⟨Kbar, hK⟩ := hc.exists_g_lt
  refine ⟨max K₀ Kbar, fun t => ?_⟩
  have hM : 0 < max K₀ Kbar := hK₀.trans_le (le_max_left _ _)
  induction t with
  | zero => exact le_max_left _ _
  | succ t ih =>
    have h1 := hc.strictMonoOn_g_zero.monotoneOn (hc.diamondPath_pos hK₀ t) hM ih
    exact h1.trans (hK _ (le_max_right _ _)).le

/-- **Convergence in the Diamond model.** `k*_t → k*` with `k* = 0` or `k* ∈ 𝒦*`. -/
theorem diamondPath_converges (hK₀ : 0 < K₀) :
    ∃ l, Tendsto (diamondPath F G s K₀) atTop (𝓝 l) ∧ (l = 0 ∨ l ∈ steadyStates F G s) := by
  set x := diamondPath F G s K₀
  have hx := hc.diamondPath_pos hK₀
  obtain ⟨M, hM⟩ := hc.diamondPath_le hK₀
  have hconv : ∃ l, Tendsto x atTop (𝓝 l) := by
    rcases hc.diamondPath_monotone_or_antitone hK₀ with h | h
    · exact ⟨_, tendsto_atTop_ciSup h ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf h ⟨0, by rintro _ ⟨t, rfl⟩; exact (hx t).le⟩⟩
  obtain ⟨l, hl⟩ := hconv
  refine ⟨l, hl, ?_⟩
  have hl0 : 0 ≤ l := ge_of_tendsto' hl fun t => (hx t).le
  rcases hl0.lt_or_eq with hpos | h0
  · right
    refine ⟨hpos, ?_⟩
    have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 (gFun F G s l 0)) :=
      (hc.continuousOn_g_zero.continuousAt (Ioi_mem_nhds hpos)).tendsto.comp hl
    exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).2 hl)
  · left; exact h0.symm

/-- **Convergence to a positive steady state.** If `g(k, 0) > k` for all small `k > 0`,
then `𝒦*` is compact and `k*_t → k* ∈ 𝒦*`. -/
theorem diamondPath_converges_pos (hK₀ : 0 < K₀)
    (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0) :
    IsCompact (steadyStates F G s) ∧
      ∃ l ∈ steadyStates F G s, Tendsto (diamondPath F G s K₀) atTop (𝓝 l) := by
  obtain ⟨a, ha, hsm⟩ := hsmall
  obtain ⟨Kbar, hK⟩ := hc.exists_g_lt
  refine ⟨?_, ?_⟩
  · -- `𝒦* = {k ∈ [a, K̄] : g(k, 0) - k = 0}`
    have hsub : steadyStates F G s ⊆ Icc a Kbar := by
      rintro k ⟨hk, he⟩
      refine ⟨?_, ?_⟩
      · by_contra h
        have := hsm k hk (not_le.1 h)
        linarith
      · by_contra h
        have := hK k (not_le.1 h).le
        linarith
    have heq : steadyStates F G s = Icc a Kbar ∩ (fun k => gFun F G s k 0 - k) ⁻¹' {0} := by
      ext k
      constructor
      · intro hk
        exact ⟨hsub hk, by simp [hk.2]⟩
      · rintro ⟨hk, he⟩
        exact ⟨ha.trans_le hk.1, sub_eq_zero.1 he⟩
    have hcont : ContinuousOn (fun k => gFun F G s k 0 - k) (Icc a Kbar) :=
      (hc.continuousOn_g_zero.mono fun k hk => ha.trans_le hk.1).sub continuousOn_id
    rw [heq]
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  · obtain ⟨l, hl, hcase⟩ := hc.diamondPath_converges hK₀
    refine ⟨l, ?_, hl⟩
    rcases hcase with h0 | hmem
    · exfalso
      set x := diamondPath F G s K₀
      have hx := hc.diamondPath_pos hK₀
      -- eventually `k*_t < a`, so `k*_{t+1} > k*_t`
      have hev : ∀ᶠ t in atTop, x t < a := hl.eventually (gt_mem_nhds (h0 ▸ ha))
      rcases hc.diamondPath_monotone_or_antitone hK₀ with hm | hm
      · -- increasing: the limit is at least `K₀ > 0`
        have := ge_of_tendsto hl (Eventually.of_forall fun t => hm (Nat.zero_le t))
        simp only [diamondPath] at this
        linarith
      · obtain ⟨t, ht⟩ := hev.exists
        have h1 : x t < x (t + 1) := hsm _ (hx t) ht
        have h2 : x (t + 1) ≤ x t := hm (Nat.le_succ t)
        linarith
    · exact hmem

end SystemContext

/-- **Equilibrium capital is below Diamond capital**: `k_t ≤ k*_t`. -/
theorem IsSystemPath.k_le_diamondPath (hc : SystemContext U F G s) {k p : ℕ → ℝ}
    (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : k t ≤ diamondPath F G s K₀ t := by
  induction t with
  | zero => simp [diamondPath, h.k_zero]
  | succ t ih =>
    rw [h.k_succ]
    exact hc.g_le_of_le (h.mem t) ih le_rfl (h.p_nonneg t)

end Tirole.JET
