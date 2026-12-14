import Tirole.JET.TechnologyExamples

/-!
# The minimum equilibrium price need not be bubbleless

JET paper, appendix proposition "Bubbly lower endpoint": there is an economy that satisfies all
the assumptions of the trichotomy, is in the indeterminacy case, and whose equilibrium with the
lowest initial price `p̲₀ = min 𝒫₀` is bubbly.

We follow the paper's construction. `G = 1`, log utility with `β = 19/20`, and the technology
is built from the saving function `m` with three steady states `κ = (9/10, 1, 13/10)`:
`R(k) = 4/5 + ∫_k^1 m'(x)/(βx) dx`, `f(k) = m(k)/β + k R(k)`, `F(K, L) = L f(K/L)`.
Then `f' = R`, `β ω = m`, and `g(k, p) = m(k) - p`.

General tools:
* `perspF`, `perspF_isNeoclassical`: `F(K, L) = L f(K/L)` is neoclassical when `f(0) = 0`,
  `f'` is continuous, positive and strictly decreasing, and `f - k f' > 0`.
* `logSystemContext_of_tech`: log utility with any technology that satisfies the assumptions.
* `hasDerivAt_ite_le`: derivative of a function glued from two pieces.

The economy: `bmMp` (`m'`), `bmM` (`m`), `bmR` (`R`), `bmF` (`f`), `bmTech`, `bmContext`.
Main results: `bm_steadyStates` (`𝒦* = {9/10, 1, 13/10}`), `bm_isSystemPath` (Step 2),
`bm_not_isBubbleless`, `bm_isLeast` (Step 3), and `bubbly_lower_endpoint`.

Differences from the paper's proof. We take `x₀ = 1/100`. Instead of the Taylor expansion of
`δ(x)` we use the bounds `4/5 - (6/5) y ≤ R(1 + y) ≤ 4/5`, which give
`(9/50) x² ≤ δ(x) ≤ (1/2) x²` for `x ∈ (0, 1/100]`. Instead of `G_d = 16/25` we use the lower
bound `D_{t+1} ≥ c (79/100)^{2t}` and `f'(13/10) < 3/5 < (79/100)^2`, with the result
`eventually_D_le` (the long-run rate is at least `G_d`).
-/

open Set Filter Topology Real

namespace Tirole.JET

/-! ## Gluing derivatives -/

/-- Derivative of a function glued from two pieces at `a`. -/
lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a x d : ℝ}
    (hlt : x < a → HasDerivAt f d x) (hgt : a < x → HasDerivAt g d x)
    (heq : x = a → HasDerivAt f d x ∧ HasDerivAt g d x ∧ f a = g a) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) d x := by
  rcases lt_trichotomy x a with h | rfl | h
  · refine (hlt h).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [hy.le]
  · obtain ⟨hf, hg, hfg⟩ := heq rfl
    have h1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) d (Iic x) x :=
      hf.hasDerivWithinAt.congr (fun y hy => by simp [show y ≤ x from hy]) (by simp)
    have h2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) d (Ici x) x := by
      refine hg.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [hfg])
      rcases (show x ≤ y from hy).lt_or_eq with hxy | rfl
      · simp [not_le.2 hxy]
      · simp [hfg]
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · refine (hgt h).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [not_le.2 hy]

/-! ## Technologies from a per-worker production function -/

/-- The technology `F(K, L) = L f(K/L)`. -/
noncomputable def perspF (f : ℝ → ℝ) (K L : ℝ) : ℝ := L * f (K / L)

section Persp

variable {f f' : ℝ → ℝ}

lemma perspF_contDiffOn (hd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hcont : ContinuousOn f' (Ioi 0)) :
    ContDiffOn ℝ 1 (fun x : ℝ × ℝ => perspF f x.1 x.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hf : ContDiffOn ℝ 1 f (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun k hk => (hd k hk).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcont.congr fun k hk => (hd k hk).deriv
  simp only [perspF]
  refine contDiff_snd.contDiffOn.mul (hf.comp (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn
    fun x hx => (show (0 : ℝ) < x.2 from hx.2).ne') ?_)
  intro x hx
  exact mem_Ioi.2 (div_pos (show (0 : ℝ) < x.1 from hx.1) (show (0 : ℝ) < x.2 from hx.2))

/-- **A neoclassical technology from its per-worker production function.** -/
theorem perspF_isNeoclassical (h0 : f 0 = 0) (hd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hcont : ContinuousOn f' (Ioi 0)) (hanti : StrictAntiOn f' (Ioi 0))
    (hpos : ∀ k, 0 < k → 0 < f' k) (hw : ∀ k, 0 < k → 0 < f k - k * f' k) :
    IsNeoclassical (perspF f) := by
  have hdiff := perspF_contDiffOn hd hcont
  have hfpos : ∀ k, 0 < k → 0 < f k := fun k hk => by
    have := hw k hk; have := mul_pos hk (hpos k hk); linarith
  have hfnn : ∀ k, 0 ≤ k → 0 ≤ f k := fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    · exact (hfpos k hk).le
    · rw [h0]
  -- `f` is concave on `(0, ∞)`
  have hconc : ConcaveOn ℝ (Ioi 0) f := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
      (fun k hk => (hd k hk).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun k hk => (hd k hk).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hd x hx).deriv, (hd y hy).deriv]
      exact hanti.antitoneOn hx hy hxy
  refine isNeoclassical_of_interior ?_ ?_ ?_ ?_ hdiff ?_ ?_
  · intro a K L ha _ _
    simp only [perspF]
    rcases ha.lt_or_eq with ha | rfl
    · rw [mul_div_mul_left _ _ ha.ne']; ring
    · simp
  · intro K L hK hL
    exact mul_nonneg hL (hfnn _ (div_nonneg hK hL))
  · rintro K L - - (rfl | rfl)
    · simp [perspF, h0]
    · simp [perspF]
  · refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
    rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩ ⟨y1, y2⟩ ⟨hy1, hy2⟩ a b ha hb hab
    simp only [mem_Ioi] at hx1 hx2 hy1 hy2
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, perspF]
    have hL : 0 < a * x2 + b * y2 := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' hx2; nlinarith
      · rw [← ha'] at hab; rw [← ha', zero_mul, zero_add]; rw [zero_add] at hab
        rw [hab, one_mul]; exact hy2
    set c := a * x2 / (a * x2 + b * y2)
    set γ := b * y2 / (a * x2 + b * y2)
    have hc0 : 0 ≤ c := by positivity
    have hγ : 0 ≤ γ := by positivity
    have hcγ : c + γ = 1 := by simp only [c, γ]; field_simp
    have hmix : c * (x1 / x2) + γ * (y1 / y2) = (a * x1 + b * y1) / (a * x2 + b * y2) := by
      simp only [c, γ]; field_simp
    have hcc := hconc.2 (show x1 / x2 ∈ Ioi (0 : ℝ) from div_pos hx1 hx2)
      (show y1 / y2 ∈ Ioi (0 : ℝ) from div_pos hy1 hy2) hc0 hγ hcγ
    simp only [smul_eq_mul] at hcc
    rw [hmix] at hcc
    have hc' := mul_le_mul_of_nonneg_left hcc hL.le
    have e : (a * x2 + b * y2) * (c * f (x1 / x2) + γ * f (y1 / y2)) =
        a * (x2 * f (x1 / x2)) + b * (y2 * f (y1 / y2)) := by
      simp only [c, γ]; field_simp
    rw [e] at hc'
    exact hc'
  · intro K L hK hL
    have h : HasDerivAt (fun K' => perspF f K' L) (f' (K / L)) K := by
      have := ((hd (K / L) (div_pos hK hL)).comp K ((hasDerivAt_id' K).div_const L)).const_mul L
      simp only [Function.comp_def] at this
      show HasDerivAt (fun K' => L * f (K' / L)) _ K
      convert this using 1
      field_simp
    rw [partialK_eq_of_hasDerivAt hdiff hK hL h]
    exact hpos _ (div_pos hK hL)
  · intro K L hK hL
    have h : HasDerivAt (fun L' => perspF f K L') (f (K / L) - K / L * f' (K / L)) L := by
      have h1 : HasDerivAt (fun L' => K / L') (-(K / L ^ 2)) L := by
        have := (hasDerivAt_inv hL.ne').const_mul K
        convert this using 1
        · ext; simp [div_eq_mul_inv]
        · field_simp
      have := (hasDerivAt_id' L).mul ((hd (K / L) (div_pos hK hL)).comp L h1)
      simp only [Function.comp_def] at this
      show HasDerivAt (fun L' => L' * f (K / L')) _ L
      convert this using 1
      field_simp
      ring
    rw [partialL_eq_of_hasDerivAt hdiff hK hL h]
    exact hw _ (div_pos hK hL)

lemma perspF_perWorker (k : ℝ) : perWorker (perspF f) k = f k := by
  simp [perWorker, perspF]

lemma perspF_perWorker' (hd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hcont : ContinuousOn f' (Ioi 0)) {k : ℝ} (hk : 0 < k) : perWorker' (perspF f) k = f' k := by
  have h : HasDerivAt (fun K' => perspF f K' 1) (f' k) k := by
    simp only [perspF, div_one, one_mul]
    exact hd k hk
  exact partialK_eq_of_hasDerivAt (perspF_contDiffOn hd hcont) hk one_pos h

lemma perspF_wageFn (hd : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hcont : ContinuousOn f' (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    wageFn (perspF f) k = f k - k * f' k := by
  rw [wageFn, perspF_perWorker, perspF_perWorker' hd hcont hk]

end Persp

/-- Log utility with `s(w, R) = β w` and any technology that satisfies the assumptions. -/
theorem logSystemContext_of_tech {β G : ℝ} {F : ℝ → ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : 0 < G) (htech : IsStationaryTech F G) :
    SystemContext (logUtility β) F G (fun w _ => β * w) where
  hG := hG
  tech := htech
  utility := logUtility_isUtility hβ0 hβ1
  saving := ⟨fun _ _ hw hR => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).2 rfl,
    fun _ _ _ hw hR h => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).1 h⟩
  monotone := ⟨fun _ _ _ _ _ _ hlt => mul_lt_mul_of_pos_left hlt hβ0,
    fun _ _ _ _ _ _ _ => le_rfl⟩

/-! ## The saving function `m` -/

/-- The three pieces of `m` and of `m'`. -/
noncomputable def bmM1 (k : ℝ) : ℝ := k + k * (9 / 10 - k) / 45
noncomputable def bmM2 (k : ℝ) : ℝ := k + (9 / 10 - k) * (1 - k) * (13 / 10 - k) / 2
noncomputable def bmM3 (k : ℝ) : ℝ := 13 / 10 + 47 / 1000 * (1 - exp (-20 * (k - 13 / 10)))
noncomputable def bmMp1 (k : ℝ) : ℝ := 1 + (9 / 10 - 2 * k) / 45
noncomputable def bmMp2 (k : ℝ) : ℝ := -(3 / 2) * k ^ 2 + 16 / 5 * k - 137 / 200
noncomputable def bmMp3 (k : ℝ) : ℝ := 47 / 50 * exp (-20 * (k - 13 / 10))

/-- The saving function `m(k) = β ω(k)`, with steady states `9/10`, `1`, `13/10`. -/
noncomputable def bmM (k : ℝ) : ℝ :=
  if k ≤ 9 / 10 then bmM1 k else if k ≤ 13 / 10 then bmM2 k else bmM3 k

/-- Its derivative `m'`. -/
noncomputable def bmMp (k : ℝ) : ℝ :=
  if k ≤ 9 / 10 then bmMp1 k else if k ≤ 13 / 10 then bmMp2 k else bmMp3 k

lemma hasDerivAt_bmM1 (k : ℝ) : HasDerivAt bmM1 (bmMp1 k) k := by
  have h := (hasDerivAt_id' k).add (((hasDerivAt_id' k).mul
    ((hasDerivAt_const k (9 / 10 : ℝ)).sub (hasDerivAt_id' k))).div_const 45)
  convert h using 1
  · funext x; simp only [bmM1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · simp only [bmMp1, Pi.sub_apply]; ring

lemma hasDerivAt_bmM2 (k : ℝ) : HasDerivAt bmM2 (bmMp2 k) k := by
  have h := (hasDerivAt_id' k).add (((((hasDerivAt_const k (9 / 10 : ℝ)).sub
    (hasDerivAt_id' k)).mul ((hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_id' k))).mul
    ((hasDerivAt_const k (13 / 10 : ℝ)).sub (hasDerivAt_id' k))).div_const 2)
  convert h using 1
  · funext x; simp only [bmM2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · simp only [bmMp2, Pi.sub_apply, Pi.mul_apply]; ring

lemma hasDerivAt_bmM3 (k : ℝ) : HasDerivAt bmM3 (bmMp3 k) k := by
  have h := ((((hasDerivAt_id' k).sub_const (13 / 10 : ℝ)).const_mul (-20 : ℝ)).exp.const_sub
    (1 : ℝ)).const_mul (47 / 1000 : ℝ) |>.const_add (13 / 10 : ℝ)
  convert h using 1
  · funext x; simp only [bmM3]
  · simp only [bmMp3]; ring

lemma continuous_bmMp : Continuous bmMp := by
  unfold bmMp
  refine Continuous.if_le (by unfold bmMp1; fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by unfold bmMp2; fun_prop) (by unfold bmMp3; fun_prop)
      continuous_id continuous_const ?_
    intro x hx; rw [show x = 13 / 10 from hx]; norm_num [bmMp2, bmMp3]
  · intro x hx; rw [show x = 9 / 10 from hx]; norm_num [bmMp1, bmMp2]

lemma hasDerivAt_bmM (k : ℝ) : HasDerivAt bmM (bmMp k) k := by
  have inner : ∀ x, HasDerivAt (fun y => if y ≤ 13 / 10 then bmM2 y else bmM3 y)
      (if x ≤ 13 / 10 then bmMp2 x else bmMp3 x) x := by
    intro x
    apply hasDerivAt_ite_le
    · intro h; rw [ite_eq_left h.le]; exact hasDerivAt_bmM2 x
    · intro h; rw [ite_eq_right (not_le.2 h)]; exact hasDerivAt_bmM3 x
    · rintro rfl
      rw [ite_eq_left le_rfl]
      refine ⟨hasDerivAt_bmM2 _, ?_, by simp only [bmM2, bmM3]; norm_num⟩
      convert hasDerivAt_bmM3 (13 / 10 : ℝ) using 1
      simp only [bmMp2, bmMp3]; norm_num
  unfold bmM bmMp
  apply hasDerivAt_ite_le
  · intro h; rw [ite_eq_left h.le]; exact hasDerivAt_bmM1 k
  · intro h; rw [ite_eq_right (not_le.2 h)]; exact inner k
  · rintro rfl
    rw [ite_eq_left le_rfl]
    refine ⟨hasDerivAt_bmM1 _, ?_, by simp only [bmM1, bmM2]; norm_num⟩
    convert inner (9 / 10 : ℝ) using 1
    simp only [bmMp1, bmMp2]; norm_num

lemma bmMp_pos {k : ℝ} (hk : 0 < k) : 0 < bmMp k := by
  unfold bmMp bmMp1 bmMp2 bmMp3
  split_ifs with h1 h2
  · linarith
  · push Not at h1
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 13 / 10 - k by linarith)
      (show (0 : ℝ) ≤ k - 5 / 6 by linarith)]
  · positivity

lemma bmMp_le {k : ℝ} (hk : 0 ≤ k) : bmMp k ≤ 11 / 10 := by
  unfold bmMp bmMp1 bmMp2 bmMp3
  split_ifs with h1 h2
  · linarith
  · nlinarith [sq_nonneg (k - 16 / 15)]
  · push Not at h1 h2
    have : exp (-20 * (k - 13 / 10)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

lemma bmMp_ge {k : ℝ} (hk' : k ≤ 13 / 10) : 47 / 50 ≤ bmMp k := by
  unfold bmMp bmMp1 bmMp2
  split_ifs with h1
  · linarith
  · push Not at h1
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 13 / 10 - k by linarith)
      (show (0 : ℝ) ≤ k - 5 / 6 by linarith)]

lemma bmM_zero : bmM 0 = 0 := by norm_num [bmM, bmM1]

lemma bmM_strictMonoOn : StrictMonoOn bmM (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun k _ => (hasDerivAt_bmM k).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro k hk
  rw [(hasDerivAt_bmM k).deriv]
  exact bmMp_pos hk

lemma bmM_pos {k : ℝ} (hk : 0 < k) : 0 < bmM k := by
  have := bmM_strictMonoOn (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0) (show k ∈ Ici 0 from hk.le) hk
  rwa [bmM_zero] at this

lemma bmM_le {k : ℝ} (hk : 0 ≤ k) : bmM k ≤ 27 / 20 := by
  by_cases h : k ≤ 13 / 10
  · have := bmM_strictMonoOn.monotoneOn (show k ∈ Ici 0 from hk)
      (show (13 / 10 : ℝ) ∈ Ici 0 by norm_num) h
    have e : bmM (13 / 10) = 13 / 10 := by simp [bmM, bmM2]; norm_num
    linarith
  · have h' : ¬ k ≤ 9 / 10 := fun h' => h (by linarith)
    simp only [bmM, ite_eq_right h, ite_eq_right h', bmM3]
    have := Real.exp_pos (-20 * (k - 13 / 10))
    linarith

lemma bmM_one : bmM 1 = 1 := by simp [bmM, bmM2]; norm_num

lemma bmM_eq_bmM2 {k : ℝ} (h1 : 9 / 10 < k) (h2 : k ≤ 13 / 10) : bmM k = bmM2 k := by
  simp [bmM, not_le.2 h1, h2]

/-- Near `κ₂ = 1`: `m(1 + x) = 1 + (203/200) x + x²/10 - x³/2`. -/
lemma bmM_one_add {x : ℝ} (h1 : -1 / 10 < x) (h2 : x ≤ 3 / 10) :
    bmM (1 + x) = 1 + 203 / 200 * x + x ^ 2 / 10 - x ^ 3 / 2 := by
  rw [bmM_eq_bmM2 (by linarith) (by linarith), bmM2]; ring

/-- The sign of `m(k) - k`. -/
lemma lt_bmM_of_lt {k : ℝ} (h0 : 0 < k) (h1 : k < 9 / 10) : k < bmM k := by
  simp only [bmM, ite_eq_left h1.le, bmM1]
  have : 0 < k * (9 / 10 - k) := mul_pos h0 (by linarith)
  linarith

lemma bmM_lt_of_mem {k : ℝ} (h1 : 9 / 10 < k) (h2 : k < 1) : bmM k < k := by
  rw [bmM_eq_bmM2 h1 (by linarith), bmM2]
  have : (9 / 10 - k) * (1 - k) * (13 / 10 - k) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  linarith

lemma lt_bmM_of_mem {k : ℝ} (h1 : 1 < k) (h2 : k < 13 / 10) : k < bmM k := by
  rw [bmM_eq_bmM2 (by linarith) h2.le, bmM2]
  have : 0 < (9 / 10 - k) * (1 - k) * (13 / 10 - k) :=
    mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  linarith

lemma bmM_lt_of_gt {k : ℝ} (h : 13 / 10 < k) : bmM k < k := by
  have h' : ¬ k ≤ 9 / 10 := fun h' => by linarith
  simp only [bmM, ite_eq_right h', ite_eq_right (not_le.2 h), bmM3]
  have := Real.add_one_lt_exp (show -20 * (k - 13 / 10) ≠ 0 by
    intro e; have : k - 13 / 10 = 0 := by linarith
    linarith)
  linarith

lemma bmM_eq_self_iff {k : ℝ} (hk : 0 < k) : bmM k = k ↔ k = 9 / 10 ∨ k = 1 ∨ k = 13 / 10 := by
  constructor
  · intro e
    rcases lt_trichotomy k (9 / 10) with h | h | h
    · exact absurd e (lt_bmM_of_lt hk h).ne'
    · exact Or.inl h
    rcases lt_trichotomy k 1 with h' | h' | h'
    · exact absurd e (bmM_lt_of_mem h h').ne
    · exact Or.inr (Or.inl h')
    rcases lt_trichotomy k (13 / 10) with h'' | h'' | h''
    · exact absurd e (lt_bmM_of_mem h' h'').ne'
    · exact Or.inr (Or.inr h'')
    · exact absurd e (bmM_lt_of_gt h'').ne
  · rintro (rfl | rfl | rfl)
    · simp [bmM, bmM1]
    · exact bmM_one
    · simp [bmM, bmM2]; norm_num

/-! ## The interest rate `R` and the technology -/

/-- The integrand `m'(x)/(βx)`. -/
noncomputable def bmInt (x : ℝ) : ℝ := bmMp x / (19 / 20 * x)

/-- `R(k) = 4/5 + ∫_k^1 m'(x)/(βx) dx`. -/
noncomputable def bmR (k : ℝ) : ℝ := 4 / 5 + ∫ x in k..1, bmInt x

/-- `f(k) = m(k)/β + k R(k)`. -/
noncomputable def bmF (k : ℝ) : ℝ := bmM k / (19 / 20) + k * bmR k

lemma continuousOn_bmInt : ContinuousOn bmInt (Ioi 0) :=
  continuous_bmMp.continuousOn.div (continuousOn_const.mul continuousOn_id)
    fun x hx => by have : (0 : ℝ) < x := hx; positivity

lemma intervalIntegrable_bmInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable bmInt MeasureTheory.volume a b := by
  refine (continuousOn_bmInt.mono fun x hx => ?_).intervalIntegrable
  rcases hx with ⟨h1, -⟩
  exact lt_of_lt_of_le (lt_min ha hb) h1

lemma hasDerivAt_bmR {k : ℝ} (hk : 0 < k) : HasDerivAt bmR (-bmInt k) k := by
  have h := intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_bmInt hk one_pos)
    (continuousOn_bmInt.stronglyMeasurableAtFilter isOpen_Ioi k hk)
    (continuousOn_bmInt.continuousAt (isOpen_Ioi.mem_nhds hk))
  exact h.const_add _

lemma hasDerivAt_bmF {k : ℝ} (hk : 0 < k) : HasDerivAt bmF (bmR k) k := by
  have h := ((hasDerivAt_bmM k).div_const (19 / 20 : ℝ)).add
    ((hasDerivAt_id' k).mul (hasDerivAt_bmR hk))
  convert h using 1
  · funext x; simp only [bmF, Pi.add_apply, Pi.mul_apply]
  · simp only [bmInt]
    field_simp
    ring

lemma bmInt_pos {x : ℝ} (hx : 0 < x) : 0 < bmInt x := by
  have := bmMp_pos hx; unfold bmInt; positivity

lemma continuousOn_bmR : ContinuousOn bmR (Ioi 0) :=
  fun _ hk => (hasDerivAt_bmR hk).continuousAt.continuousWithinAt

lemma bmR_strictAntiOn : StrictAntiOn bmR (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_bmR ?_
  rw [interior_Ioi]
  intro k hk
  rw [(hasDerivAt_bmR hk).deriv]
  linarith [bmInt_pos hk]

lemma bmR_one : bmR 1 = 4 / 5 := by simp [bmR]

/-- For `k ≥ 1`, `R(k) = 4/5 - ∫_1^k m'(x)/(βx) dx`. -/
lemma bmR_eq_of_one_le (k : ℝ) : bmR k = 4 / 5 - ∫ x in (1 : ℝ)..k, bmInt x := by
  rw [bmR, intervalIntegral.integral_symm]; ring

lemma bmInt_le_of_one_le {x : ℝ} (hx : 1 ≤ x) : bmInt x ≤ 6 / 5 := by
  unfold bmInt
  have h1 := bmMp_le (show (0 : ℝ) ≤ x by linarith)
  have h2 := bmMp_pos (show (0 : ℝ) < x by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `R(1 + y) ≥ 4/5 - (6/5) y` for `y ≥ 0`. -/
lemma bmR_one_add_ge {y : ℝ} (hy : 0 ≤ y) : 4 / 5 - 6 / 5 * y ≤ bmR (1 + y) := by
  rw [bmR_eq_of_one_le]
  have : ∫ x in (1 : ℝ)..(1 + y), bmInt x ≤ ∫ x in (1 : ℝ)..(1 + y), (6 / 5 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_bmInt one_pos
      (by linarith)) intervalIntegrable_const fun x hx => bmInt_le_of_one_le hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

lemma bmR_le_of_one_le {k : ℝ} (hk : 1 ≤ k) : bmR k ≤ 4 / 5 := by
  rw [← bmR_one]; exact bmR_strictAntiOn.antitoneOn (mem_Ioi.2 one_pos : (1 : ℝ) ∈ Ioi 0)
    (show k ∈ Ioi 0 from lt_of_lt_of_le one_pos hk) hk

lemma bmR_pos {k : ℝ} (hk : 0 < k) : 0 < bmR k := by
  rcases le_total k 1 with h | h
  · have := bmR_strictAntiOn.antitoneOn (show k ∈ Ioi 0 from hk)
      (mem_Ioi.2 one_pos : (1 : ℝ) ∈ Ioi 0) h
    rw [bmR_one] at this; linarith
  · rw [bmR_eq_of_one_le]
    have h1 : ∫ x in (1 : ℝ)..k, bmInt x ≤ ∫ x in (1 : ℝ)..k, bmMp x / (19 / 20) :=
      intervalIntegral.integral_mono_on h (intervalIntegrable_bmInt one_pos (by linarith))
        ((continuous_bmMp.div_const _).intervalIntegrable _ _) fun x hx => by
          have hx1 : 1 ≤ x := hx.1
          have := bmMp_pos (show (0 : ℝ) < x by linarith)
          unfold bmInt
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    have h2 : ∫ x in (1 : ℝ)..k, bmMp x / (19 / 20) = (bmM k - bmM 1) / (19 / 20) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_bmM x) (continuous_bmMp.intervalIntegrable _ _)]
    have h3 := bmM_le (show (0 : ℝ) ≤ k by linarith)
    rw [h2, bmM_one] at h1
    linarith

/-- `f'(9/10) < 1`. -/
lemma bmR_nine_tenths : bmR (9 / 10) < 1 := by
  have h : ∫ x in (9 / 10 : ℝ)..1, bmInt x ≤ ∫ x in (9 / 10 : ℝ)..1, (13 / 100 * 10 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_bmInt (by norm_num)
      one_pos) intervalIntegrable_const fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        have h1 := bmMp_le (show (0 : ℝ) ≤ x by linarith)
        unfold bmInt
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [bmR]
  norm_num at h ⊢
  linarith

/-- `f'(13/10) < 3/5`. -/
lemma bmR_thirteen_tenths : bmR (13 / 10) < 3 / 5 := by
  have h : ∫ x in (1 : ℝ)..(13 / 10), (3 / 4 : ℝ) ≤ ∫ x in (1 : ℝ)..(13 / 10), bmInt x :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_bmInt one_pos (by norm_num)) fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        have h1 := bmMp_ge hx2
        unfold bmInt
        rw [le_div_iff₀ (by positivity)]
        nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [bmR_eq_of_one_le]
  norm_num at h ⊢
  linarith

/-- The Inada condition: `R(k) → ∞` as `k → 0`. -/
lemma tendsto_bmR : Tendsto bmR (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun k => 4 / 5 + 9 / 10 * -Real.log k) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_neg_atBot_atTop.comp
      Real.tendsto_log_nhdsGT_zero).const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with k hk
  obtain ⟨hk0, hk1⟩ := hk
  have h : ∫ x in k..1, 9 / 10 * (1 / x) ≤ ∫ x in k..1, bmInt x :=
    intervalIntegral.integral_mono_on hk1.le
      ((continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx =>
        (lt_of_lt_of_le hk0 hx.1).ne')).intervalIntegrable_of_Icc hk1.le)
      (intervalIntegrable_bmInt hk0 one_pos) fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        have hx0 : 0 < x := lt_of_lt_of_le hk0 hx1
        have h1 := bmMp_ge (k := x) (by linarith)
        unfold bmInt
        rw [mul_one_div, div_le_div_iff₀ hx0 (by positivity)]
        nlinarith
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hk0 one_pos,
    one_div, Real.log_inv] at h
  rw [bmR]
  linarith

lemma bmF_zero : bmF 0 = 0 := by simp [bmF, bmM_zero]

lemma bmF_wage (k : ℝ) : bmF k - k * bmR k = bmM k / (19 / 20) := by
  simp only [bmF]; ring

/-- The technology `F(K, L) = L f(K/L)` satisfies the assumptions with `G = 1`. -/
theorem bm_isStationaryTech : IsStationaryTech (perspF bmF) 1 := by
  have hd : ∀ k, 0 < k → HasDerivAt bmF (bmR k) k := fun k hk => hasDerivAt_bmF hk
  have hpw : ∀ k, 0 < k → perWorker' (perspF bmF) k = bmR k :=
    fun k hk => perspF_perWorker' hd continuousOn_bmR hk
  refine ⟨perspF_isNeoclassical bmF_zero hd continuousOn_bmR bmR_strictAntiOn
    (fun k hk => bmR_pos hk) (fun k hk => ?_), ?_, ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [bmF_wage k]; have := bmM_pos hk; positivity
  · refine tendsto_bmR.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (hpw k hk).symm
  · rw [hpw 1 one_pos, bmR_one]; norm_num
  · intro x hx y hy hxy
    rw [hpw x hx, hpw y hy]
    exact bmR_strictAntiOn hx hy hxy

lemma bm_perWorker' {k : ℝ} (hk : 0 < k) : perWorker' (perspF bmF) k = bmR k :=
  perspF_perWorker' (fun _ hk => hasDerivAt_bmF hk) continuousOn_bmR hk

lemma bm_wageFn {k : ℝ} (hk : 0 < k) : 19 / 20 * wageFn (perspF bmF) k = bmM k := by
  rw [perspF_wageFn (fun k hk => hasDerivAt_bmF hk) continuousOn_bmR hk, bmF_wage k]
  ring

/-- The economy satisfies the hypotheses of the equilibrium system. -/
theorem bmContext : SystemContext (logUtility (19 / 20)) (perspF bmF) 1 (fun w _ => 19 / 20 * w) :=
  logSystemContext_of_tech (by norm_num) (by norm_num) one_pos bm_isStationaryTech

/-! ## Equilibrium system and steady states -/

local notation "bmS" => (fun w _ => (19 / 20 : ℝ) * w : ℝ → ℝ → ℝ)

/-- `g(k, p) = m(k) - p`. -/
lemma bm_gFun {k p : ℝ} (h : (k, p) ∈ gDom (perspF bmF) 1 bmS) :
    gFun (perspF bmF) 1 bmS k p = bmM k - p := by
  have hr := bmContext.resid_g h
  simp only [gResid] at hr
  rw [bm_wageFn h.1] at hr
  linarith

lemma bm_gFun_zero {k : ℝ} (hk : 0 < k) : gFun (perspF bmF) 1 bmS k 0 = bmM k := by
  rw [bm_gFun (bmContext.mem_gDom_zero hk), sub_zero]

/-- **The Diamond steady states**: `𝒦* = {9/10, 1, 13/10}`. -/
theorem bm_steadyStates : steadyStates (perspF bmF) 1 bmS = {9 / 10, 1, 13 / 10} := by
  ext k
  simp only [steadyStates, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hk, hfix⟩
    rw [bm_gFun_zero hk] at hfix
    exact (bmM_eq_self_iff hk).1 hfix
  · intro h
    have hk : 0 < k := by rcases h with rfl | rfl | rfl <;> norm_num
    exact ⟨hk, by rw [bm_gFun_zero hk]; exact (bmM_eq_self_iff hk).2 h⟩

lemma bm_k_succ {D : ℕ → ℝ} {K₀ : ℝ} {k p : ℕ → ℝ}
    (h : IsSystemPath (perspF bmF) 1 bmS D K₀ k p) (t : ℕ) : k (t + 1) = bmM (k t) - p t := by
  rw [h.k_succ t, bm_gFun (h.mem t)]

/-- `g(k, 0) > k` for `k ∈ (0, 9/10)`. -/
lemma bm_small : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun (perspF bmF) 1 bmS k 0 :=
  ⟨9 / 10, by norm_num, fun k hk hka => by rw [bm_gFun_zero hk]; exact lt_bmM_of_lt hk hka⟩

/-- Capital over-accumulation: `f'(k) < 1 = G` for all `k ∈ 𝒦*`. -/
lemma bm_over : ∀ k ∈ steadyStates (perspF bmF) 1 bmS, perWorker' (perspF bmF) k < 1 := by
  intro k hk
  rw [bm_steadyStates] at hk
  have hk' : 9 / 10 ≤ k := by
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  have hk0 : 0 < k := by linarith
  rw [bm_perWorker' hk0]
  have := bmR_strictAntiOn.antitoneOn (show (9 / 10 : ℝ) ∈ Ioi 0 by norm_num)
    (show k ∈ Ioi 0 from hk0) hk'
  linarith [bmR_nine_tenths]

/-! ## Step 2: a bubbly but asymptotically bubbleless equilibrium -/

/-- `x_0 = 1/100`, `x_{t+1} = (4/5 - x_t) x_t`. -/
noncomputable def bmX : ℕ → ℝ
  | 0 => 1 / 100
  | t + 1 => (4 / 5 - bmX t) * bmX t

/-- `q(x) = (43/200) x + (11/10) x² - x³/2`. -/
noncomputable def bmQ (x : ℝ) : ℝ := 43 / 200 * x + 11 / 10 * x ^ 2 - x ^ 3 / 2

/-- Capital `k_t = 1 + x_t`. -/
noncomputable def bmK (t : ℕ) : ℝ := 1 + bmX t

/-- The asset price `p_t = q(x_t)`. -/
noncomputable def bmP (t : ℕ) : ℝ := bmQ (bmX t)

/-- Dividends `d_0 = 0`, `d_{t+1} = R(k_{t+1}) p_t - p_{t+1}` (with `G = 1`, `D_t = d_t`). -/
noncomputable def bmD : ℕ → ℝ
  | 0 => 0
  | t + 1 => bmR (bmK (t + 1)) * bmP t - bmP (t + 1)

lemma bmX_mem (t : ℕ) : 0 < bmX t ∧ bmX t ≤ 1 / 100 := by
  induction t with
  | zero => norm_num [bmX]
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [bmX]
    constructor
    · exact mul_pos (by linarith) h0
    · nlinarith

lemma bmX_pos (t : ℕ) : 0 < bmX t := (bmX_mem t).1

lemma bmX_succ_le (t : ℕ) : bmX (t + 1) ≤ 4 / 5 * bmX t := by
  simp only [bmX]; nlinarith [bmX_pos t]

lemma bmX_succ_ge (t : ℕ) : 79 / 100 * bmX t ≤ bmX (t + 1) := by
  simp only [bmX]; nlinarith [bmX_mem t]

lemma bmX_le_pow (t : ℕ) : bmX t ≤ (4 / 5) ^ t / 100 := by
  induction t with
  | zero => norm_num [bmX]
  | succ t ih =>
    calc bmX (t + 1) ≤ 4 / 5 * bmX t := bmX_succ_le t
      _ ≤ 4 / 5 * ((4 / 5) ^ t / 100) := by linarith
      _ = (4 / 5) ^ (t + 1) / 100 := by ring

lemma bmX_ge_pow (t : ℕ) : (79 / 100) ^ t / 100 ≤ bmX t := by
  induction t with
  | zero => norm_num [bmX]
  | succ t ih =>
    calc (79 / 100 : ℝ) ^ (t + 1) / 100 = 79 / 100 * ((79 / 100) ^ t / 100) := by ring
      _ ≤ 79 / 100 * bmX t := by linarith
      _ ≤ bmX (t + 1) := bmX_succ_ge t

lemma tendsto_bmX : Tendsto bmX atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (4 / 5 : ℝ) ^ t / 100) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num)).div_const 100
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun t => (bmX_pos t).le) bmX_le_pow

lemma bmQ_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 100) :
    43 / 200 * x ≤ bmQ x ∧ bmQ x ≤ x / 4 := by
  simp only [bmQ]
  constructor <;> nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

lemma bmP_pos (t : ℕ) : 0 < bmP t := by
  have := (bmQ_bounds (bmX_mem t).1 (bmX_mem t).2).1
  have := bmX_pos t
  simp only [bmP]; linarith

lemma bmP_eq (t : ℕ) : bmP t = bmM (bmK t) - bmK (t + 1) := by
  obtain ⟨h0, h1⟩ := bmX_mem t
  simp only [bmP, bmK, bmQ]
  rw [bmM_one_add (by linarith) (by linarith)]
  simp only [bmX]; ring

lemma tendsto_bmK : Tendsto bmK atTop (𝓝 1) := by
  have h := tendsto_bmX.const_add 1
  rw [add_zero] at h
  exact h

lemma tendsto_bmP : Tendsto bmP atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_bmX.div_const 4) (fun t => (bmP_pos t).le) fun t => ?_
  exact (bmQ_bounds (bmX_mem t).1 (bmX_mem t).2).2

/-- `(9/50) x_t² ≤ d_{t+1} ≤ (1/2) x_t²`. -/
lemma bmD_bounds (t : ℕ) :
    9 / 50 * bmX t ^ 2 ≤ bmD (t + 1) ∧ bmD (t + 1) ≤ 1 / 2 * bmX t ^ 2 := by
  obtain ⟨h0, h1⟩ := bmX_mem t
  set x := bmX t with hx
  have hh : bmX (t + 1) = (4 / 5 - x) * x := rfl
  have hq := bmQ_bounds h0 h1
  have hqpos : 0 ≤ bmQ x := by linarith
  have hy0 : 0 ≤ bmX (t + 1) := (bmX_pos _).le
  have hRlo := bmR_one_add_ge hy0
  have hRhi := bmR_le_of_one_le (show 1 ≤ 1 + bmX (t + 1) by linarith)
  simp only [bmD, bmK, bmP]
  rw [← hx]
  constructor
  · have e1 : bmR (1 + bmX (t + 1)) * bmQ x ≥ (4 / 5 - 6 / 5 * bmX (t + 1)) * bmQ x :=
      mul_le_mul_of_nonneg_right hRlo hqpos
    have e2 : (4 / 5 - 6 / 5 * bmX (t + 1)) * bmQ x - bmQ (bmX (t + 1)) - 9 / 50 * x ^ 2 =
        x ^ 2 * (-1 / 2 * x ^ 4 + 3 / 5 * x ^ 3 - 13 / 50 * x ^ 2 + 409 / 500 * x +
          23 / 5000) := by
      rw [hh]; simp only [bmQ]; ring
    have e3 : 0 ≤ -1 / 2 * x ^ 4 + 3 / 5 * x ^ 3 - 13 / 50 * x ^ 2 + 409 / 500 * x +
        23 / 5000 := by
      have hx2 : x ^ 2 ≤ 1 / 10000 := by nlinarith
      have hx4 : x ^ 4 ≤ 1 / 100000000 := by nlinarith
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith
    have : 0 ≤ x ^ 2 * (-1 / 2 * x ^ 4 + 3 / 5 * x ^ 3 - 13 / 50 * x ^ 2 + 409 / 500 * x +
        23 / 5000) := mul_nonneg (sq_nonneg x) e3
    linarith
  · have e1 : bmR (1 + bmX (t + 1)) * bmQ x ≤ 4 / 5 * bmQ x :=
      mul_le_mul_of_nonneg_right hRhi hqpos
    have e2 : 4 / 5 * bmQ x - bmQ (bmX (t + 1)) - 1 / 2 * x ^ 2 =
        x ^ 2 * (-1 / 2 * x ^ 4 + 6 / 5 * x ^ 3 - 103 / 50 * x ^ 2 + 202 / 125 * x +
          391 / 1000 - 1 / 2) := by
      rw [hh]; simp only [bmQ]; ring
    have e3 : -1 / 2 * x ^ 4 + 6 / 5 * x ^ 3 - 103 / 50 * x ^ 2 + 202 / 125 * x +
        391 / 1000 - 1 / 2 ≤ 0 := by
      have hx3 : x ^ 3 ≤ 1 / 1000000 := by nlinarith
      have : 0 ≤ x ^ 4 := by positivity
      have : 0 ≤ x ^ 2 := by positivity
      nlinarith
    have : x ^ 2 * (-1 / 2 * x ^ 4 + 6 / 5 * x ^ 3 - 103 / 50 * x ^ 2 + 202 / 125 * x +
        391 / 1000 - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) e3
    linarith

lemma bmD_nonneg (t : ℕ) : 0 ≤ bmD t := by
  cases t with
  | zero => simp [bmD]
  | succ t => exact le_trans (by positivity) (bmD_bounds t).1

lemma bm_detD : detD 1 bmD = bmD := by
  ext t; simp [detD]

lemma summable_bmD : Summable bmD := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun t => bmD_nonneg _) (fun t => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)).mul_left
      (1 / 20000))
  have h := (bmD_bounds t).2
  have h1 := bmX_le_pow t
  obtain ⟨h0, h2⟩ := bmX_mem t
  have : bmX t ^ 2 ≤ 1 / 100 * bmX t := by nlinarith
  calc bmD (t + 1) ≤ 1 / 2 * bmX t ^ 2 := h
    _ ≤ 1 / 2 * (1 / 100 * ((4 / 5) ^ t / 100)) := by nlinarith
    _ = 1 / 20000 * (4 / 5) ^ t := by ring

/-- **Step 2**: the constructed path solves the equilibrium system. -/
theorem bm_isSystemPath : IsSystemPath (perspF bmF) 1 bmS bmD (1 + 1 / 100) bmK bmP := by
  have hk : ∀ t, 0 < bmK t := fun t => by simp only [bmK]; linarith [bmX_pos t]
  have hres : ∀ t, gResid (perspF bmF) 1 bmS (bmK (t + 1)) (bmK t) (bmP t) = 0 := by
    intro t
    simp only [gResid]
    rw [bm_wageFn (hk t), bmP_eq]
    ring
  have heq := fun t => bmContext.eq_g (hk t) (bmP_pos t).le (hk (t + 1)) (hres t)
  refine ⟨by simp [bmK, bmX], hk, fun t => (bmP_pos t).le, fun t => (heq t).1,
    fun t => (heq t).2, fun t => ?_⟩
  rw [bm_perWorker' (hk (t + 1))]
  simp only [bmD]
  ring

/-- The constructed equilibrium is bubbly. -/
theorem bm_not_isBubbleless : ¬ IsBubbleless (pathR (perspF bmF) bmK) bmD (pathP 1 bmP) := by
  have h := bm_isSystemPath
  have hP : ∀ j, 0 < pathP 1 bmP j := fun j => by simp [pathP, bmP_pos j]
  rw [isBubbleless_iff_not_summable (IsSystemPath.pathR_pos bmContext h) bmD_nonneg
    (IsSystemPath.noArbitrage bmContext h) hP, not_not, ← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun t => div_nonneg (bmD_nonneg _) (hP _).le) (fun t => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)).mul_left
      (3 / 100))
  simp only [pathP, one_pow, one_mul]
  have hD := (bmD_bounds t).2
  have hq := (bmQ_bounds (bmX_mem (t + 1)).1 (bmX_mem (t + 1)).2).1
  have hx1 := bmX_succ_ge t
  have hx0 := bmX_pos t
  have hle := bmX_le_pow t
  have hp : 43 / 200 * (79 / 100) * bmX t ≤ bmP (t + 1) := by
    simp only [bmP]; nlinarith
  rw [div_le_iff₀ (bmP_pos _)]
  calc bmD (t + 1) ≤ 1 / 2 * bmX t ^ 2 := hD
    _ ≤ 3 * bmX t * (43 / 200 * (79 / 100) * bmX t) := by nlinarith
    _ ≤ 3 * bmX t * bmP (t + 1) := by gcongr
    _ ≤ 3 / 100 * (4 / 5) ^ t * bmP (t + 1) := by
        have := bmP_pos (t + 1)
        nlinarith

/-- The constructed equilibrium is asymptotically bubbleless: `b_t → 0`. -/
theorem bm_tendsto_pathB : Tendsto (pathB (perspF bmF) 1 bmD bmK bmP) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_bmP
    (IsSystemPath.pathB_nonneg bmContext bmD_nonneg bm_isSystemPath)
    (IsSystemPath.pathB_le bmContext bmD_nonneg bm_isSystemPath)

/-- The economy is in the indeterminacy case of the trichotomy. -/
theorem bm_indeterminacy : Indeterminacy (perspF bmF) 1 bmS bmD (1 + 1 / 100) := by
  have h := bm_isSystemPath
  rcases trichotomy bmContext bmD_nonneg (show (0 : ℝ) < 1 + 1 / 100 by norm_num)
      (by rw [bm_detD]; exact summable_bmD) bm_small bm_over
    with ⟨k, p, -, hu, hb, -⟩ | ⟨k, p, -, hu, ⟨ε, hε, hab⟩, -⟩ | hI
  · obtain ⟨rfl, rfl⟩ := hu _ _ h
    exact absurd hb bm_not_isBubbleless
  · obtain ⟨rfl, rfl⟩ := hu _ _ h
    have h2 := bm_tendsto_pathB.eventually (gt_mem_nhds hε)
    obtain ⟨t, ht1, ht2⟩ := (hab.and h2).exists
    linarith
  · exact hI

/-! ## Step 3: the constructed equilibrium is the lower endpoint -/

/-- `m` expands near `κ₂ = 1`: `m(y) - m(x) ≥ (201/200) (y - x)` for
`49/50 ≤ x ≤ y ≤ 51/50`. -/
lemma bmM_expand {x y : ℝ} (hx : 49 / 50 ≤ x) (hxy : x ≤ y) (hy : y ≤ 51 / 50) :
    201 / 200 * (y - x) ≤ bmM y - bmM x := by
  rw [bmM_eq_bmM2 (by linarith) (by linarith), bmM_eq_bmM2 (by linarith) (by linarith)]
  have e : bmM2 y - bmM2 x - 201 / 200 * (y - x) =
      (y - x) * (1 / 2 * (-(y ^ 2 + x * y + x ^ 2) + 16 / 5 * (x + y) - 337 / 100) - 1 / 200) := by
    simp only [bmM2]; ring
  have hQ : 0 ≤ 1 / 2 * (-(y ^ 2 + x * y + x ^ 2) + 16 / 5 * (x + y) - 337 / 100) - 1 / 200 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (hxy.trans hy)),
      mul_nonneg (sub_nonneg.2 (hx.trans hxy)) (sub_nonneg.2 hy),
      mul_nonneg (sub_nonneg.2 (hx.trans hxy)) (sub_nonneg.2 (hxy.trans hy)),
      mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  have := mul_nonneg (sub_nonneg.2 hxy) hQ
  linarith

/-- **Step 3**: the constructed equilibrium has the lowest initial price, `p_0 = min 𝒫₀`. -/
theorem bm_isLeast :
    IsLeast (equilibriumSet (perspF bmF) 1 bmS bmD (1 + 1 / 100)) (bmP 0) := by
  have h := bm_isSystemPath
  refine ⟨⟨bmK, bmP, h, rfl⟩, ?_⟩
  rintro q ⟨k', p', h', rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, hab, hS, -, hlow, -⟩ := bm_indeterminacy
  have hb : bmP 0 ≤ b := by
    have : bmP 0 ∈ equilibriumSet (perspF bmF) 1 bmS bmD (1 + 1 / 100) := ⟨bmK, bmP, h, rfl⟩
    rw [hS] at this; exact this.2
  obtain ⟨-, -, kl, hkl, hk', -⟩ := hlow k' p' h' (by linarith)
  obtain ⟨hmono, hmono'⟩ := IsSystemPath.mono bmContext h' h hlt
  have hK1 : ∀ t, 1 < bmK t := fun t => by simp only [bmK]; linarith [bmX_pos t]
  have hkl1 : 1 ≤ kl :=
    ge_of_tendsto hk' (Eventually.of_forall fun t => ((hK1 t).trans_le (hmono t).1).le)
  rw [bm_steadyStates] at hkl
  simp only [mem_insert_iff, mem_singleton_iff] at hkl
  rcases hkl with rfl | rfl | rfl
  · norm_num at hkl1
  · -- `κ₂ = 1` is unstable
    have hI : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 1) → ∀ᶠ t in atTop, u t ∈ Icc (49 / 50 : ℝ) (51 / 50) :=
      fun hu => hu.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (((hI tendsto_bmK).and (hI hk')).and
      (eventually_ge_atTop 1))
    set Δ : ℕ → ℝ := fun t => k' t - bmK t with hΔ
    have hstep : ∀ t, T ≤ t → 201 / 200 * Δ t ≤ Δ (t + 1) := by
      intro t ht
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, -⟩ := hT t ht
      have e1 := bm_k_succ h t
      have e2 := bm_k_succ h' t
      have hexp := bmM_expand h1 (hmono t).1 h4
      have hp := (hmono t).2
      simp only [hΔ]
      linarith
    have hΔT : 0 < Δ T := by
      obtain ⟨-, hT1⟩ := hT T le_rfl
      obtain ⟨j, rfl⟩ : ∃ j, T = j + 1 := ⟨T - 1, by omega⟩
      simp only [hΔ]; linarith [hmono' j]
    have hgrow : ∀ n, (201 / 200 : ℝ) ^ n * Δ T ≤ Δ (T + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hstep (T + n) (by omega)
        rw [pow_succ, ← add_assoc]
        nlinarith
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 201 / 200)).eventually_gt_atTop (1 / 25 / Δ T)).exists
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, -⟩ := hT (T + n) (by omega)
    have h5 := hgrow n
    rw [div_lt_iff₀ hΔT] at hn
    simp only [hΔ] at h5
    linarith
  · -- `f'(13/10) < 3/5 < G_d` contradicts the long-run bound `f'(k) ≥ G_d`
    have hc' : perWorker' (perspF bmF) (13 / 10) < 3 / 5 := by
      rw [bm_perWorker' (by norm_num)]; exact bmR_thirteen_tenths
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (IsSystemPath.eventually_D_le bmContext bmD_nonneg h' hk' (by norm_num) hc')
    obtain ⟨n, hn1, hn2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 6241 / 6000)).eventually_gt_atTop 40000).and
      (eventually_ge_atTop T)).exists
    have h1 := hT (n + 1) (by omega)
    have h2 := (bmD_bounds n).1
    have h3 := bmX_ge_pow n
    have h4 : ((79 / 100 : ℝ) ^ n / 100) ^ 2 ≤ bmX n ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have e : ((79 / 100 : ℝ) ^ n / 100) ^ 2 = (6241 / 6000 : ℝ) ^ n * (3 / 5) ^ n / 10000 := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
    rw [e] at h4
    have hB : (0 : ℝ) < (3 / 5) ^ n := by positivity
    have := mul_lt_mul_of_pos_right hn1 hB
    rw [pow_succ] at h1
    nlinarith

/-- **The minimum equilibrium price need not be bubbleless.** There is an economy that
satisfies all the hypotheses of the trichotomy (`G = 1`, log utility with `β = 19/20`, and the
technology `bmF`), is in the indeterminacy case, and whose equilibrium with the lowest initial
price `p̲₀ = min 𝒫₀` is bubbly but asymptotically bubbleless. -/
theorem bubbly_lower_endpoint :
    ∃ (U F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ),
      SystemContext U F G s ∧ (∀ t, 0 ≤ D t) ∧ 0 < K₀ ∧ Summable (detD G D) ∧
      (∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0) ∧
      (∀ k ∈ steadyStates F G s, perWorker' F k < G) ∧
      Indeterminacy F G s D K₀ ∧
      ∃ k p, IsSystemPath F G s D K₀ k p ∧ IsLeast (equilibriumSet F G s D K₀) (p 0) ∧
        ¬ IsBubbleless (pathR F k) D (pathP G p) ∧
        Tendsto (pathB F G D k p) atTop (𝓝 0) :=
  ⟨_, _, 1, _, bmD, 1 + 1 / 100, bmContext, bmD_nonneg, by norm_num,
    by rw [bm_detD]; exact summable_bmD, bm_small, bm_over, bm_indeterminacy, bmK, bmP,
    bm_isSystemPath, bm_isLeast, bm_not_isBubbleless, bm_tendsto_pathB⟩

end Tirole.JET
