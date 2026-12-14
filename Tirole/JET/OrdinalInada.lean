import Tirole.JET.Model

/-!
# The saving assumption (ordinal Inada form) gives a unique optimal saving

JET paper, the saving assumption (monotone saving), as revised on 2026-12-13. The Inada part is stated without
derivatives: for all `w, R > 0`, the function `s ↦ U(w - s, R s)` is strictly increasing
near `0` and strictly decreasing near `w`. That is, there is `ε ∈ (0, w/2)` such that it
is strictly increasing on `(0, ε]` and strictly decreasing on `[w - ε, w)`.

This condition is ordinal: it does not change if we replace `U` by `φ ∘ U` with `φ`
strictly increasing.

Main result (`existsUnique_optimalSaving`, the sentence after the saving assumption in the
paper): if `U` is continuous and strictly quasi-concave and satisfies this condition,
then the utility maximization problem has a unique solution `s ∈ (0, w)`.

The other parts of the saving assumption (twice differentiability, `s_w > 0`, `s_R ≥ 0`) are not
needed here.
-/

open Set

namespace Tirole.JET

/-- Strict quasi-concavity on `ℝ₊₊²`: on the open segment between two distinct points,
`U` is strictly larger than the smaller of its two endpoint values. -/
def IsStrictlyQuasiconcave (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' → (a, b) ≠ (a', b') →
    ∀ θ ∈ Ioo (0 : ℝ) 1,
      min (U a b) (U a' b') < U (θ * a + (1 - θ) * a') (θ * b + (1 - θ) * b')

/-- The ordinal Inada condition of the saving assumption. -/
def OrdinalInada (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ w R : ℝ, 0 < w → 0 < R → ∃ ε, 0 < ε ∧ ε < w / 2 ∧
    StrictMonoOn (fun s => U (w - s) (R * s)) (Ioc 0 ε) ∧
    StrictAntiOn (fun s => U (w - s) (R * s)) (Ico (w - ε) w)

/-- Uniqueness of the optimal saving under strict quasi-concavity. -/
theorem optimalSaving_unique {U : ℝ → ℝ → ℝ} (hU : IsStrictlyQuasiconcave U)
    {w R : ℝ} (hR : 0 < R) {s₁ s₂ : ℝ} (h₁ : IsOptimalSaving U w R s₁)
    (h₂ : IsOptimalSaving U w R s₂) : s₁ = s₂ := by
  by_contra hne
  obtain ⟨⟨h₁0, h₁w⟩, h₁opt⟩ := h₁
  obtain ⟨⟨h₂0, h₂w⟩, h₂opt⟩ := h₂
  set m := (1 / 2 : ℝ) * s₁ + (1 - 1 / 2) * s₂ with hm
  have hmI : m ∈ Ioo 0 w := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have hpair : (w - s₁, R * s₁) ≠ (w - s₂, R * s₂) := by
    intro h
    apply hne
    have := congrArg Prod.fst h
    simp only at this
    linarith
  have hstrict := hU (w - s₁) (R * s₁) (w - s₂) (R * s₂) (by linarith) (by positivity)
    (by linarith) (by positivity) hpair (1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : (1 / 2 : ℝ) * (w - s₁) + (1 - 1 / 2) * (w - s₂) = w - m := by rw [hm]; ring
  have e2 : (1 / 2 : ℝ) * (R * s₁) + (1 - 1 / 2) * (R * s₂) = R * m := by rw [hm]; ring
  rw [e1, e2] at hstrict
  have hle1 := h₁opt m hmI
  have hle2 := h₂opt m hmI
  rcases min_choice (U (w - s₁) (R * s₁)) (U (w - s₂) (R * s₂)) with h | h <;>
    rw [h] at hstrict <;> linarith

/-- **The saving assumption gives a unique optimal saving.** If `U` is continuous and strictly
quasi-concave on `ℝ₊₊²` and satisfies the ordinal Inada condition, then for all
`w, R > 0` the utility maximization problem has a unique solution in `(0, w)`. -/
theorem existsUnique_optimalSaving {U : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun c : ℝ × ℝ => U c.1 c.2) (Ioi 0 ×ˢ Ioi 0))
    (hsq : IsStrictlyQuasiconcave U) (hIn : OrdinalInada U)
    {w R : ℝ} (hw : 0 < w) (hR : 0 < R) : ∃! s, IsOptimalSaving U w R s := by
  obtain ⟨ε, hε, hεw, hinc, hdec⟩ := hIn w R hw hR
  set φ : ℝ → ℝ := fun s => U (w - s) (R * s) with hφ
  -- `φ` is continuous on `(0, w)`.
  have hφc : ContinuousOn φ (Ioo 0 w) := by
    have hg : ContinuousOn (fun s : ℝ => (w - s, R * s)) (Ioo 0 w) :=
      (continuous_const.sub continuous_id |>.prodMk (continuous_const.mul continuous_id))
        |>.continuousOn
    refine hcont.comp hg ?_
    intro s hs
    exact ⟨show 0 < w - s by linarith [hs.2], show 0 < R * s by
      exact mul_pos hR hs.1⟩
  have hsub : Icc ε (w - ε) ⊆ Ioo 0 w := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- A maximizer on the compact interval `[ε, w - ε]`.
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith)) (hφc.mono hsub)
  have hεI : ε ∈ Icc ε (w - ε) := ⟨le_rfl, by linarith⟩
  have hwεI : w - ε ∈ Icc ε (w - ε) := ⟨by linarith, le_rfl⟩
  have hopt : IsOptimalSaving U w R s := by
    refine ⟨hsub hs, fun s' hs' => ?_⟩
    show φ s' ≤ φ s
    rcases lt_or_ge s' ε with h1 | h1
    · have : φ s' < φ ε := hinc ⟨hs'.1, h1.le⟩ ⟨hε, le_rfl⟩ h1
      exact this.le.trans (hmax hεI)
    rcases le_or_gt s' (w - ε) with h2 | h2
    · exact hmax ⟨h1, h2⟩
    · have : φ s' < φ (w - ε) := hdec ⟨le_rfl, by linarith⟩ ⟨h2.le, hs'.2⟩ h2
      exact this.le.trans (hmax hwεI)
  exact ⟨s, hopt, fun s' hs' => optimalSaving_unique hsq hR hs' hopt⟩

end Tirole.JET
