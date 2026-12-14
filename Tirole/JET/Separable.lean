import Tirole.JET.SavingAssumption

/-!
# Separable utility satisfies the saving assumption

JET paper, the lemma on additively separable utility. Let `U(c^y, c^o) = u(c^y) + v(c^o)`,
where `u` and `v` are differentiable on `(0, ∞)` with `u', v' > 0`, `u'` and `v'` strictly
decreasing, and `u'(0) = v'(0) = ∞`. If `c ↦ c v'(c)` is increasing (weakly), then the
saving assumption holds (`separable_savingAssumption`). The paper asks for continuous
differentiability; differentiability is enough here.

The proof follows the paper. With `Ψ(s) = -u'(w - s) + R v'(R s)`, the derivative of
`s ↦ U(w - s, R s)`:
* `Ψ → ∞` as `s ↓ 0` and `Ψ → -∞` as `s ↑ w`, which gives the ordinal Inada condition;
* the optimal saving solves `Ψ(s) = 0`, and `Ψ` is strictly decreasing in `s`;
* `Ψ` increases with `w` (since `u'` is decreasing) and weakly with `R` (since `c v'(c)` is
  nondecreasing). So saving is strictly increasing in `w` and nondecreasing in `R`.
We compare zeros of `Ψ` directly, so no implicit function theorem is needed.
-/

open Set Filter Topology

namespace Tirole.JET

/-- A component `u` of a separable utility function. -/
structure IsSeparableComponent (u : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℝ u (Ioi 0)
  deriv_pos : ∀ c, 0 < c → 0 < deriv u c
  strictAnti : StrictAntiOn (deriv u) (Ioi 0)
  inada : Tendsto (deriv u) (𝓝[>] 0) atTop

namespace IsSeparableComponent

variable {u : ℝ → ℝ} (hu : IsSeparableComponent u)
include hu

lemma hasDerivAt {c : ℝ} (hc : 0 < c) : HasDerivAt u (deriv u c) c :=
  (hu.diff.differentiableAt (Ioi_mem_nhds hc)).hasDerivAt

lemma continuousOn : ContinuousOn u (Ioi 0) := hu.diff.continuousOn

lemma strictMonoOn : StrictMonoOn u (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) hu.continuousOn
    (fun x hx => hu.deriv_pos x (by rwa [interior_Ioi] at hx))

lemma strictConcaveOn : StrictConcaveOn ℝ (Ioi 0) u :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hu.continuousOn
    (by rw [interior_Ioi]; exact hu.strictAnti)

/-- `u'(c) → ∞` as `c ↓ 0`, in the form: `u' > M` on some `(0, δ)`. -/
lemma exists_gt (M : ℝ) : ∃ δ > 0, ∀ c ∈ Ioo 0 δ, M < deriv u c := by
  have h := hu.inada.eventually (eventually_gt_atTop M)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨δ, hδ, fun c hc => hsub hc⟩

end IsSeparableComponent

section Separable

variable {u v : ℝ → ℝ} (hu : IsSeparableComponent u) (hv : IsSeparableComponent v)

/-- Marginal utility of saving, `Ψ(s; w, R) = -u'(w - s) + R v'(R s)`. -/
noncomputable def margSav (u v : ℝ → ℝ) (w R s : ℝ) : ℝ := -deriv u (w - s) + R * deriv v (R * s)

include hu hv

lemma hasDerivAt_saving {w R s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo 0 w) :
    HasDerivAt (fun s => u (w - s) + v (R * s)) (margSav u v w R s) s := by
  have h1 := (hu.hasDerivAt (show 0 < w - s by linarith [hs.2])).comp s
    ((hasDerivAt_id s).const_sub w)
  have h2 := (hv.hasDerivAt (show 0 < R * s from mul_pos hR hs.1)).comp s
    ((hasDerivAt_id s).const_mul R)
  have := h1.add h2
  have e : (fun s => u (w - s) + v (R * s)) = (u ∘ HSub.hSub w + v ∘ HMul.hMul R) := by
    funext x; simp [Function.comp]
  rw [e]
  convert this using 1
  simp only [margSav]
  ring

lemma margSav_strictAnti {w R : ℝ} (hR : 0 < R) : StrictAntiOn (margSav u v w R) (Ioo 0 w) := by
  intro s hs s' hs' hlt
  simp only [margSav]
  have h1 : deriv u (w - s) < deriv u (w - s') :=
    hu.strictAnti (show 0 < w - s' by linarith [hs'.2]) (show 0 < w - s by linarith [hs.2])
      (by linarith)
  have h2 : deriv v (R * s') < deriv v (R * s) :=
    hv.strictAnti (mul_pos hR hs.1) (mul_pos hR hs'.1) (by nlinarith)
  nlinarith

lemma continuousOn_saving {w R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun x => u (w - x) + v (R * x)) (Ioo 0 w) :=
  fun _ hs => (hasDerivAt_saving hu hv hR hs).continuousAt.continuousWithinAt

/-- The ordinal Inada condition for separable utility. -/
theorem separable_ordinalInada : OrdinalInada (fun a b => u a + v b) := by
  intro w R hw hR
  -- Near `0`: `R v'(R s) > u'(w/2) ≥ u'(w - s)`.
  obtain ⟨δ₁, hδ₁, h₁⟩ := (hv.inada.comp (show Tendsto (fun s => R * s) (𝓝[>] 0) (𝓝[>] 0) from
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id : Continuous fun s : ℝ => R * s).tendsto' 0 0 (mul_zero R)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs => mul_pos hR hs))).eventually
    (eventually_gt_atTop (deriv u (w / 2) / R)) |> mem_nhdsGT_iff_exists_Ioo_subset.1
  -- Near `w`: `u'(w - s) > R v'(R w / 2) ≥ R v'(R s)`.
  obtain ⟨δ₂, hδ₂, h₂⟩ := hu.exists_gt (R * deriv v (R * (w / 2)))
  have hδ₁ : 0 < δ₁ := hδ₁
  set ε := min (min (δ₁ / 2) (δ₂ / 2)) (w / 4) with hε
  have hε0 : 0 < ε := by positivity
  have hεw : ε < w / 2 := by
    have := min_le_right (min (δ₁ / 2) (δ₂ / 2)) (w / 4); linarith
  have hεδ₁ : ε < δ₁ := by
    have := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) (w / 4)).trans (min_le_left (δ₁ / 2) (δ₂ / 2))
    linarith
  have hεδ₂ : ε < δ₂ := by
    have := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) (w / 4)).trans (min_le_right (δ₁ / 2) (δ₂ / 2))
    linarith
  have hsub1 : Ioc 0 ε ⊆ Ioo 0 w := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hsub2 : Ico (w - ε) w ⊆ Ioo 0 w := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  refine ⟨ε, hε0, hεw, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ε)
      ((continuousOn_saving hu hv hR).mono hsub1) (fun s hs => ?_)
    rw [interior_Ioc] at hs
    have hsI : s ∈ Ioo 0 w := ⟨hs.1, by linarith [hs.2]⟩
    rw [(hasDerivAt_saving hu hv hR hsI).deriv]
    simp only [margSav]
    have hv' : deriv u (w / 2) / R < deriv v (R * s) := h₁ ⟨hs.1, by linarith [hs.2]⟩
    rw [div_lt_iff₀ hR] at hv'
    have hu' : deriv u (w - s) ≤ deriv u (w / 2) :=
      hu.strictAnti.antitoneOn (show (0 : ℝ) < w / 2 by positivity)
        (show 0 < w - s by linarith [hs.2]) (by linarith [hs.2])
    nlinarith
  · refine strictAntiOn_of_deriv_neg (convex_Ico (w - ε) w)
      ((continuousOn_saving hu hv hR).mono hsub2) (fun s hs => ?_)
    rw [interior_Ico] at hs
    have hsI : s ∈ Ioo 0 w := ⟨by linarith [hs.1], hs.2⟩
    rw [(hasDerivAt_saving hu hv hR hsI).deriv]
    simp only [margSav]
    have hu' : R * deriv v (R * (w / 2)) < deriv u (w - s) :=
      h₂ (w - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hv' : deriv v (R * s) ≤ deriv v (R * (w / 2)) :=
      hv.strictAnti.antitoneOn (show 0 < R * (w / 2) by positivity) (mul_pos hR hsI.1)
        (by nlinarith [hs.1])
    nlinarith

/-- Separable utility is a utility function in the sense of the model. -/
theorem separable_isUtility : IsUtility (fun a b => u a + v b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hu.continuousOn.comp continuous_fst.continuousOn (fun c hc => hc.1)).add
      (hv.continuousOn.comp continuous_snd.continuousOn (fun c hc => hc.2))
  · apply ConcaveOn.quasiconcaveOn
    refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hu.strictConcaveOn.concaveOn.2 hx.1 hy.1 ha hb hab
    have h2 := hv.strictConcaveOn.concaveOn.2 hx.2 hy.2 ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2 ⊢
    linarith
  · rintro a b a' b' ha hb ⟨h1, h2, hne⟩
    have hu1 := hu.strictMonoOn.monotoneOn ha (ha.trans_le h1) h1
    have hv1 := hv.strictMonoOn.monotoneOn hb (hb.trans_le h2) h2
    rcases h1.lt_or_eq with h1 | h1
    · have := hu.strictMonoOn ha (ha.trans h1) h1; show u a + v b < u a' + v b'; linarith
    · rcases h2.lt_or_eq with h2 | h2
      · have := hv.strictMonoOn hb (hb.trans h2) h2; show u a + v b < u a' + v b'; linarith
      · exact absurd (by rw [h1, h2]) hne

/-- Separable utility is strictly quasi-concave. -/
theorem separable_strictQC : IsStrictlyQuasiconcave (fun a b => u a + v b) := by
  intro a b a' b' ha hb ha' hb' hne θ hθ
  have hθ0 := hθ.1
  have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
  have hsum : θ + (1 - θ) = 1 := by ring
  have hmin : min (u a + v b) (u a' + v b') ≤ θ * (u a + v b) + (1 - θ) * (u a' + v b') := by
    rcases le_total (u a + v b) (u a' + v b') with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  refine hmin.trans_lt ?_
  have cu := hu.strictConcaveOn.concaveOn.2 ha ha' hθ0.le hθ1.le hsum
  have cv := hv.strictConcaveOn.concaveOn.2 hb hb' hθ0.le hθ1.le hsum
  simp only [smul_eq_mul] at cu cv
  by_cases hab : a = a'
  · have hbb : b ≠ b' := fun h => hne (by rw [hab, h])
    have := hv.strictConcaveOn.2 hb hb' hbb hθ0 hθ1 hsum
    simp only [smul_eq_mul] at this
    linarith
  · have := hu.strictConcaveOn.2 ha ha' hab hθ0 hθ1 hsum
    simp only [smul_eq_mul] at this
    linarith

/-- At the optimal saving, the first-order condition `Ψ(s) = 0` holds. -/
lemma margSav_eq_zero {w R s : ℝ} (hR : 0 < R)
    (h : IsOptimalSaving (fun a b => u a + v b) w R s) : margSav u v w R s = 0 := by
  obtain ⟨hs, hmax⟩ := h
  have hloc : IsLocalMax (fun s => u (w - s) + v (R * s)) s := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    exact hmax s' hs'
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_saving hu hv hR hs)

/-- **Separable utility satisfies the saving assumption** if `c ↦ c v'(c)` is
nondecreasing. -/
theorem separable_savingAssumption (hcv : MonotoneOn (fun c => c * deriv v c) (Ioi 0)) :
    ∃ s, SavingAssumption (fun a b => u a + v b) s := by
  have hU := separable_isUtility hu hv
  have hsq := separable_strictQC hu hv
  have hIn := separable_ordinalInada hu hv
  obtain ⟨s, hs⟩ := exists_savingFunction (U := fun a b => u a + v b)
    (fun w R hw hR => existsUnique_optimalSaving hU.continuousOn hsq hIn hw hR)
  refine ⟨s, hU, hsq, hIn, hs, ⟨fun R hR => ?_, fun w hw => ?_⟩⟩
  · -- strictly increasing in `w`
    intro w hw w' hw' hlt
    simp only
    have hw : 0 < w := hw
    have hw' : 0 < w' := hw'
    have ho := hs.optimal w R hw hR
    have ho' := hs.optimal w' R hw' hR
    have hz := margSav_eq_zero hu hv hR ho
    have hz' := margSav_eq_zero hu hv hR ho'
    by_contra hle
    push Not at hle
    -- `Ψ(s; w') > Ψ(s; w) = 0` at `s = s(w, R)`, and `Ψ(·; w')` is decreasing.
    have hsI : s w R ∈ Ioo 0 w' := ⟨ho.1.1, by linarith [ho.1.2]⟩
    have h1 : 0 < margSav u v w' R (s w R) := by
      simp only [margSav] at hz ⊢
      have := hu.strictAnti (show 0 < w - s w R by linarith [ho.1.2])
        (show 0 < w' - s w R by linarith [ho.1.2]) (by linarith)
      linarith
    rcases hle.lt_or_eq with hlt' | heq
    · have := margSav_strictAnti hu hv (w := w') hR ho'.1 hsI hlt'
      linarith
    · rw [heq] at hz'; linarith
  · -- nondecreasing in `R`
    intro R hR R' hR' hle
    simp only
    have hR : 0 < R := hR
    have hR' : 0 < R' := hR'
    have ho := hs.optimal w R hw hR
    have ho' := hs.optimal w R' hw hR'
    have hz := margSav_eq_zero hu hv hR ho
    have hz' := margSav_eq_zero hu hv hR' ho'
    by_contra hlt
    push Not at hlt
    set x := s w R
    have hx := ho.1.1
    -- `R' v'(R' x) ≥ R v'(R x)` since `c v'(c)` is nondecreasing.
    have hmono : R * deriv v (R * x) ≤ R' * deriv v (R' * x) := by
      have := hcv (mul_pos hR hx) (mul_pos hR' hx) (by nlinarith)
      simp only at this
      have h2 : x * (R * deriv v (R * x)) ≤ x * (R' * deriv v (R' * x)) := by nlinarith
      exact le_of_mul_le_mul_left h2 hx
    have h1 : 0 ≤ margSav u v w R' x := by
      simp only [margSav] at hz ⊢; linarith
    have := margSav_strictAnti hu hv (w := w) hR' ho'.1 ho.1 hlt
    linarith

end Separable

end Tirole.JET
