import Tirole.JET.Model

/-!
# Properties of the saving function: continuity and old-age consumption

JET paper, appendix lemma on the saving function. Suppose the utility maximization problem has a unique
solution `s(w, R) ∈ (0, w)` for all `w, R > 0`. Then

1. `s` is continuous on `ℝ₊₊²`;
2. old-age consumption `R s(w, R) → ∞` as `R → ∞`, uniformly for `w` in each compact
   subset of `(0, ∞)`. We state this for intervals `[a, b]` with `a > 0`, which is
   equivalent because every compact subset of `(0, ∞)` lies in such an interval.
-/

open Set Filter Topology

namespace Tirole.JET

variable {U : ℝ → ℝ → ℝ} {s : ℝ → ℝ → ℝ}

/-- The saving function `s` solves the saving problem uniquely. -/
structure IsSavingFunction (U : ℝ → ℝ → ℝ) (s : ℝ → ℝ → ℝ) : Prop where
  optimal : ∀ w R, 0 < w → 0 < R → IsOptimalSaving U w R (s w R)
  unique : ∀ w R s', 0 < w → 0 < R → IsOptimalSaving U w R s' → s' = s w R

/-- Utility at saving rate `ρ`: `Ũ(ρ; w, R) = U(w(1 - ρ), R w ρ)`. -/
def rateUtility (U : ℝ → ℝ → ℝ) (ρ w R : ℝ) : ℝ := U (w * (1 - ρ)) (R * (w * ρ))

lemma rateUtility_eq (U : ℝ → ℝ → ℝ) (ρ w R : ℝ) :
    rateUtility U ρ w R = U (w - w * ρ) (R * (w * ρ)) := by
  unfold rateUtility; ring_nf

/-- Any other feasible saving gives strictly lower utility. -/
lemma IsSavingFunction.strict (hs : IsSavingFunction U s) {w R s' : ℝ} (hw : 0 < w)
    (hR : 0 < R) (hs' : s' ∈ Ioo 0 w) (hne : s' ≠ s w R) :
    U (w - s') (R * s') < U (w - s w R) (R * s w R) := by
  have hle := (hs.optimal w R hw hR).2 s' hs'
  refine lt_of_le_of_ne hle fun heq => hne ?_
  refine hs.unique w R s' hw hR ⟨hs', fun s'' hs'' => ?_⟩
  rw [heq]; exact (hs.optimal w R hw hR).2 s'' hs''

/-- Key step (quasi-concavity along the budget line): if the rate `ρ` lies between the
optimal rate `q = s(w,R)/w` and another rate `r ∈ (0,1)`, then `Ũ(ρ) ≥ Ũ(r)`. -/
lemma rateUtility_ge_of_mem_uIcc (hU : IsUtility U) (hs : IsSavingFunction U s) {w R r ρ : ℝ}
    (hw : 0 < w) (hR : 0 < R) (hr : r ∈ Ioo 0 1)
    (hρ : ρ ∈ uIcc (s w R / w) r) : rateUtility U r w R ≤ rateUtility U ρ w R := by
  set q := s w R / w with hq
  have hsw := (hs.optimal w R hw hR).1
  have hq01 : q ∈ Ioo 0 1 := ⟨div_pos hsw.1 hw, (div_lt_one hw).2 hsw.2⟩
  -- the point on the budget line at rate x
  let pt : ℝ → ℝ × ℝ := fun x => (w * (1 - x), R * (w * x))
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, pt x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun x hx =>
    ⟨mul_pos hw (by linarith [hx.2]), mul_pos hR (mul_pos hw hx.1)⟩
  -- the optimum gives at least the utility at rate r
  have hopt : rateUtility U r w R ≤ rateUtility U q w R := by
    rw [rateUtility_eq, rateUtility_eq, show w * q = s w R by rw [hq]; field_simp]
    exact (hs.optimal w R hw hR).2 (w * r) ⟨mul_pos hw hr.1, by nlinarith [hr.2]⟩
  have hconv := hU.quasiconcaveOn (rateUtility U r w R)
  have hA : pt q ∈ {c ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) | rateUtility U r w R ≤ U c.1 c.2} :=
    ⟨hpt q hq01, hopt⟩
  have hB : pt r ∈ {c ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) | rateUtility U r w R ≤ U c.1 c.2} :=
    ⟨hpt r hr, le_rfl⟩
  rw [← segment_eq_uIcc] at hρ
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hρ
  have hC := hconv hA hB ha hb hab
  have e : a • pt q + b • pt r = pt (a • q + b • r) := by
    simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · have : b = 1 - a := by linarith
      subst this; ring
    · ring
  rw [e] at hC
  exact hC.2

/-- **Saving-function lemma (i).** The saving function is continuous on `ℝ₊₊²`. -/
theorem IsSavingFunction.continuousOn (hU : IsUtility U) (hs : IsSavingFunction U s) :
    ContinuousOn (fun p : ℝ × ℝ => s p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  intro p0 hp0
  obtain ⟨w, R⟩ := p0
  obtain ⟨hw, hR⟩ := hp0
  simp only [mem_Ioi] at hw hR
  apply ContinuousAt.continuousWithinAt
  -- continuity of the saving rate q(p) = s(p)/w
  have hrate : Tendsto (fun p : ℝ × ℝ => s p.1 p.2 / p.1) (𝓝 (w, R)) (𝓝 (s w R / w)) := by
    set r := s w R / w with hr
    have hsw := (hs.optimal w R hw hR).1
    have hr01 : r ∈ Ioo 0 1 := ⟨div_pos hsw.1 hw, (div_lt_one hw).2 hsw.2⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (ε / 2) (min r (1 - r) / 2) with hδ
    have hδ0 : 0 < δ := by
      have := hr01.1; have := hr01.2
      positivity
    have hδε : δ < ε := by
      have := min_le_left (ε / 2) (min r (1 - r) / 2); linarith
    have hδr : δ < r := by
      have h1 := min_le_right (ε / 2) (min r (1 - r) / 2)
      have h2 := min_le_left r (1 - r)
      have := hr01.1; linarith
    have hδr' : δ < 1 - r := by
      have h1 := min_le_right (ε / 2) (min r (1 - r) / 2)
      have h2 := min_le_right r (1 - r)
      have := hr01.2; linarith
    have hr1 : r - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hr01.2]⟩
    have hr2 : r + δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr01.1], by linarith⟩
    -- continuity of utility at fixed rates, as a function of (w, R)
    have hcont : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ContinuousAt (fun p : ℝ × ℝ => rateUtility U ρ p.1 p.2) (w, R) := by
      intro ρ hρ
      have hin : ((w * (1 - ρ), R * (w * ρ)) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        ⟨mul_pos hw (by linarith [hρ.2]), mul_pos hR (mul_pos hw hρ.1)⟩
      have hUc : ContinuousAt (fun c : ℝ × ℝ => U c.1 c.2) (w * (1 - ρ), R * (w * ρ)) :=
        hU.continuousOn.continuousAt (hopen.mem_nhds hin)
      have hin_cont : Continuous (fun p : ℝ × ℝ => ((p.1 * (1 - ρ), p.2 * (p.1 * ρ)) : ℝ × ℝ)) := by
        fun_prop
      exact ContinuousAt.comp (x := ((w, R) : ℝ × ℝ))
        (f := fun p : ℝ × ℝ => ((p.1 * (1 - ρ), p.2 * (p.1 * ρ)) : ℝ × ℝ)) hUc
        hin_cont.continuousAt
    -- strict inequalities at (w, R)
    have hstrict : ∀ ρ ∈ Ioo (0 : ℝ) 1, ρ ≠ r → rateUtility U ρ w R < rateUtility U r w R := by
      intro ρ hρ hne
      rw [rateUtility_eq, rateUtility_eq, show w * r = s w R by rw [hr]; field_simp]
      apply hs.strict hw hR ⟨mul_pos hw hρ.1, by nlinarith [hρ.2]⟩
      intro h; apply hne
      rw [hr, ← h]; field_simp
    have ev1 := (hcont _ hr1).eventually_lt (hcont _ hr01) (hstrict _ hr1 (by linarith))
    have ev2 := (hcont _ hr2).eventually_lt (hcont _ hr01) (hstrict _ hr2 (by linarith))
    have ev3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (w, R), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      hopen.mem_nhds ⟨hw, hR⟩
    filter_upwards [ev1, ev2, ev3] with p h1 h2 h3
    obtain ⟨w', R'⟩ := p
    obtain ⟨hw', hR'⟩ := h3
    simp only [mem_Ioi] at hw' hR'
    simp only at h1 h2 ⊢
    set q := s w' R' / w'
    -- q lies strictly between r - δ and r + δ
    have hlo : r - δ < q := by
      by_contra hcon
      push Not at hcon
      have hmem : r - δ ∈ uIcc q r := by
        rw [mem_uIcc]; left; exact ⟨hcon, by linarith⟩
      have := rateUtility_ge_of_mem_uIcc hU hs hw' hR' hr01 hmem
      linarith
    have hhi : q < r + δ := by
      by_contra hcon
      push Not at hcon
      have hmem : r + δ ∈ uIcc q r := by
        rw [mem_uIcc]; right; exact ⟨by linarith, hcon⟩
      have := rateUtility_ge_of_mem_uIcc hU hs hw' hR' hr01 hmem
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hprod : Tendsto (fun p : ℝ × ℝ => p.1 * (s p.1 p.2 / p.1)) (𝓝 (w, R))
      (𝓝 (w * (s w R / w))) :=
    (continuousAt_fst (p := ((w, R) : ℝ × ℝ))).tendsto.mul hrate
  have e : (fun p : ℝ × ℝ => s p.1 p.2) =ᶠ[𝓝 (w, R)] (fun p : ℝ × ℝ => p.1 * (s p.1 p.2 / p.1)) := by
    filter_upwards [hopen.mem_nhds (show ((w, R) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hw, hR⟩)]
      with p hp
    have : p.1 ≠ 0 := ne_of_gt hp.1
    field_simp
  have : (w : ℝ) * (s w R / w) = s w R := by field_simp
  rw [ContinuousAt, Filter.tendsto_congr' e]
  rwa [this] at hprod

/-- **Saving-function lemma (ii).** Old-age consumption `R s(w, R)` tends to infinity as `R → ∞`,
uniformly for `w ∈ [a, b]` with `a > 0`. -/
theorem IsSavingFunction.uniform_tendsto (hU : IsUtility U) (hs : IsSavingFunction U s)
    {a b : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ Rbar > 0, ∀ R ≥ Rbar, ∀ w ∈ Icc a b, M ≤ R * s w R := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  set c := M' + 1 with hc
  -- continuity of `w ↦ U(w, y)` for fixed `y > 0`
  have hcontw : ∀ y : ℝ, 0 < y → ContinuousOn (fun w => U w y) (Ioi 0) := by
    intro y hy
    have : ContinuousOn (fun c : ℝ × ℝ => U c.1 c.2) ((fun w : ℝ => ((w, y) : ℝ × ℝ)) '' Ioi 0) :=
      hU.continuousOn.mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hw, hy⟩)
    exact this.comp (by fun_prop) (mapsTo_image _ _)
  rcases lt_or_ge b a with hba | hab
  · exact ⟨1, one_pos, fun R _ w hw => absurd (hw.1.trans hw.2) (not_le.2 hba)⟩
  -- the utility gain `U(w, c) - U(w, M')` has a positive minimum on `[a, b]`
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun w hw => lt_of_lt_of_le ha hw.1
  obtain ⟨w0, hw0, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    (nonempty_Icc.2 hab)
    (((hcontw c (by linarith)).sub (hcontw M' (by linarith))).mono hsub)
  set m := U w0 c - U w0 M' with hm
  have hm0 : 0 < m := by
    have := hU.strictMono w0 M' w0 c (hsub hw0) (by linarith) ⟨le_rfl, by linarith, by simp [hc]⟩
    linarith
  -- uniform continuity of `w ↦ U(w, c)` on `[a/2, b]`
  have huc := (isCompact_Icc (a := a / 2) (b := b)).uniformContinuousOn_of_continuous
    ((hcontw c (by linarith)).mono (fun w hw => lt_of_lt_of_le (by linarith) hw.1))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδU⟩ := huc m hm0
  set δ' := min δ (a / 2) / 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ (a / 2); linarith
  have hδ'a : δ' < a / 2 := by have := min_le_right δ (a / 2); linarith
  refine ⟨c / δ', by positivity, fun R hR w hw => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hwpos : 0 < w := hsub hw
  by_contra hlt
  push Not at hlt
  have hlt' : R * s w R < M' := lt_of_lt_of_le hlt (le_max_left _ _)
  obtain ⟨⟨hs0, hsw⟩, hmax⟩ := hs.optimal w R hwpos hRpos
  -- the alternative saving `c / R`
  set s' := c / R with hs'
  have hs'δ : s' ≤ δ' := by
    rw [hs', div_le_iff₀ hRpos]; rw [ge_iff_le, div_le_iff₀ hδ'0] at hR; linarith
  have hs'0 : 0 < s' := by positivity
  have hs'w : s' < w := by linarith [hw.1]
  have h1 := hmax s' ⟨hs'0, hs'w⟩
  have hRs' : R * s' = c := by rw [hs']; field_simp
  rw [hRs'] at h1
  -- the optimum is worse than `(w, M')`
  have h2 : U (w - s w R) (R * s w R) < U w M' :=
    hU.strictMono _ _ _ _ (by linarith) (by positivity)
      ⟨by linarith, hlt'.le, fun h => by simp only [Prod.mk.injEq] at h; linarith [h.1]⟩
  -- `U(w - s', c)` is close to `U(w, c)`
  have h3 : dist (U (w - s') c) (U w c) < m := by
    apply hδU
    · exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · exact ⟨by linarith [hw.1], hw.2⟩
    · rw [Real.dist_eq, show w - s' - w = -s' by ring, abs_neg, abs_of_pos hs'0]; linarith
  have h4 := hmin hw
  simp only [mem_ofPred_eq, Pi.sub_apply] at h4
  rw [Real.dist_eq, abs_lt] at h3
  linarith [h3.1]

end Tirole.JET
