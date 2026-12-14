import Tirole.JET.Separable
import Tirole.JET.EquilibriumSystem
import Tirole.ECMA.Model
import Tirole.ECMA.Phi

/-!
# The economy of Proposition 1 as a JET stationary economy

Pham and Toda (2026), Section 3: log utility (2.5) and production per worker
`f(k) = A φ(k)` with `φ(k) = k log(1 + 1/k)` (3.1). Here we write the production function
in the JET form `F(K, L) = A K log(1 + L/K)`, so that `F(k, 1) = A φ(k)`, and check the
JET assumptions:

* `cexF_isNeoclassical`: `F` is neoclassical;
* `cexF_isStationaryTech`: `f'(0) = ∞`, `f'(∞) = 0 < G`, `f'` strictly decreasing;
* `logUtility_isUtility`, `logSystemContext`: log utility is a utility function with
  saving `s(w, R) = β w`, strictly increasing in `w` and increasing in `R`.

We also prove a general criterion (`isNeoclassical_of_interior`): a function that is
homogeneous, nonnegative, zero on the boundary of `ℝ₊²`, and concave and `C¹` with
positive partial derivatives on `ℝ₊₊²` is neoclassical.
-/

open Set Filter Topology Real

namespace Tirole.JET

/-! ## A criterion for neoclassical production functions -/

section Criterion

variable {F : ℝ → ℝ → ℝ}

/-- `partialK F K L` is the derivative of `K ↦ F K L` when `F` is `C¹` near `(K, L)`. -/
lemma partialK_eq_of_hasDerivAt
    (hdiff : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => F x.1 x.2) (Ioi 0 ×ˢ Ioi 0)) {K L d : ℝ}
    (hK : 0 < K) (hL : 0 < L) (h : HasDerivAt (fun K' => F K' L) d K) : partialK F K L = d := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hF := ((hdiff.differentiableOn one_ne_zero).differentiableAt
    (hopen.mem_nhds (show ((K, L) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hK, hL⟩))).hasFDerivAt
  have h2 := hF.comp_hasDerivAt K ((hasDerivAt_id K).prodMk (hasDerivAt_const K L))
  simp only [Function.comp_def] at h2
  exact h2.unique (by simpa using h)

lemma partialL_eq_of_hasDerivAt
    (hdiff : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => F x.1 x.2) (Ioi 0 ×ˢ Ioi 0)) {K L d : ℝ}
    (hK : 0 < K) (hL : 0 < L) (h : HasDerivAt (fun L' => F K L') d L) : partialL F K L = d := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hF := ((hdiff.differentiableOn one_ne_zero).differentiableAt
    (hopen.mem_nhds (show ((K, L) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hK, hL⟩))).hasFDerivAt
  have h2 := hF.comp_hasDerivAt L ((hasDerivAt_const L K).prodMk (hasDerivAt_id L))
  simp only [Function.comp_def] at h2
  exact h2.unique (by simpa using h)

/-- **Criterion for a neoclassical production function.** -/
theorem isNeoclassical_of_interior
    (hhom : ∀ a K L, 0 ≤ a → 0 ≤ K → 0 ≤ L → F (a * K) (a * L) = a * F K L)
    (hnn : ∀ K L, 0 ≤ K → 0 ≤ L → 0 ≤ F K L)
    (hbd : ∀ K L, 0 ≤ K → 0 ≤ L → (K = 0 ∨ L = 0) → F K L = 0)
    (hconc : ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun x : ℝ × ℝ => F x.1 x.2))
    (hdiff : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => F x.1 x.2) (Ioi 0 ×ˢ Ioi 0))
    (hFK : ∀ K L, 0 < K → 0 < L → 0 < partialK F K L)
    (hFL : ∀ K L, 0 < K → 0 < L → 0 < partialL F K L) : IsNeoclassical F := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  -- `F` is increasing on the interior
  have hmono : ∀ w z : ℝ × ℝ, 0 < w.1 → 0 < w.2 → w.1 ≤ z.1 → w.2 ≤ z.2 →
      F w.1 w.2 ≤ F z.1 z.2 := by
    intro w z hw1 hw2 h1 h2
    have hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hw1.trans_le h1, hw2.trans_le h2⟩
    have hD := ((hdiff.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds hz)).hasFDerivAt
    have hg := ConcaveOn.le_add_fderiv hconc hD hz (show w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      from ⟨hw1, hw2⟩)
    obtain ⟨z1, z2⟩ := z
    obtain ⟨w1, w2⟩ := w
    simp only [Prod.mk_sub_mk] at hg
    rw [fderiv_apply_pair] at hg
    have a := hFK z1 z2 hz.1 hz.2
    have b := hFL z1 z2 hz.1 hz.2
    simp only [partialK, partialL] at a b
    simp only at h1 h2 ⊢
    nlinarith
  refine ⟨hnn, hhom, ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩, hdiff, hFK, hFL⟩
  rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩ ⟨y1, y2⟩ ⟨hy1, hy2⟩ a b ha hb hab
  simp only [mem_Ici] at hx1 hx2 hy1 hy2
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  have hz1 : 0 ≤ a * x1 + b * y1 := by positivity
  have hz2 : 0 ≤ a * x2 + b * y2 := by positivity
  have hzz := hnn _ _ hz1 hz2
  by_cases hxI : 0 < x1 ∧ 0 < x2 <;> by_cases hyI : 0 < y1 ∧ 0 < y2
  · have := hconc.2 (x := (x1, x2)) (y := (y1, y2)) hxI hyI ha hb hab
    simpa [smul_eq_mul] using this
  · have hFy : F y1 y2 = 0 := hbd y1 y2 hy1 hy2 (by
      by_contra h; push Not at h; exact hyI ⟨lt_of_le_of_ne hy1 (Ne.symm h.1),
        lt_of_le_of_ne hy2 (Ne.symm h.2)⟩)
    rw [hFy, mul_zero, add_zero]
    rcases ha.lt_or_eq with ha' | ha'
    · have h1 := hmono (a * x1, a * x2) (a * x1 + b * y1, a * x2 + b * y2)
        (mul_pos ha' hxI.1) (mul_pos ha' hxI.2) (by simp; positivity) (by simp; positivity)
      rw [hhom a x1 x2 ha hx1 hx2] at h1
      exact h1
    · subst ha'; simp only [zero_mul, zero_add]; exact hnn _ _ (by positivity) (by positivity)
  · have hFx : F x1 x2 = 0 := hbd x1 x2 hx1 hx2 (by
      by_contra h; push Not at h; exact hxI ⟨lt_of_le_of_ne hx1 (Ne.symm h.1),
        lt_of_le_of_ne hx2 (Ne.symm h.2)⟩)
    rw [hFx, mul_zero, zero_add]
    rcases hb.lt_or_eq with hb' | hb'
    · have h1 := hmono (b * y1, b * y2) (a * x1 + b * y1, a * x2 + b * y2)
        (mul_pos hb' hyI.1) (mul_pos hb' hyI.2) (by simp; positivity) (by simp; positivity)
      rw [hhom b y1 y2 hb hy1 hy2] at h1
      exact h1
    · subst hb'; simp only [zero_mul, add_zero]; exact hnn _ _ (by positivity) (by positivity)
  · have hFx : F x1 x2 = 0 := hbd x1 x2 hx1 hx2 (by
      by_contra h; push Not at h; exact hxI ⟨lt_of_le_of_ne hx1 (Ne.symm h.1),
        lt_of_le_of_ne hx2 (Ne.symm h.2)⟩)
    have hFy : F y1 y2 = 0 := hbd y1 y2 hy1 hy2 (by
      by_contra h; push Not at h; exact hyI ⟨lt_of_le_of_ne hy1 (Ne.symm h.1),
        lt_of_le_of_ne hy2 (Ne.symm h.2)⟩)
    rw [hFx, hFy]; simpa using hzz

end Criterion

/-! ## The production function of Proposition 1 -/

/-- `F(K, L) = A K log(1 + L/K)`, so that `F(k, 1) = A φ(k)`. -/
noncomputable def cexF (A K L : ℝ) : ℝ := A * (K * log (1 + L / K))

variable {A G : ℝ}

lemma cexF_eq_phi {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cexF A K L = A * (L * phi (K / L)) := by
  simp only [cexF, phi]
  congr 1
  have : 1 / (K / L) = L / K := by field_simp
  rw [this]; field_simp

lemma phi_concaveOn : ConcaveOn ℝ (Ioi 0) phi := by
  have hc : ContinuousOn phi (Ioi 0) := fun k hk =>
    (hasDerivAt_phi hk).continuousAt.continuousWithinAt
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hc ?_).concaveOn
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [deriv_phi hx, deriv_phi hy]
  exact phiDeriv_strictAntiOn hx hy hxy

lemma hasDerivAt_cexF_K {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K' => cexF A K' L) (A * phiDeriv (K / L)) K := by
  have hin : HasDerivAt (fun K' => 1 + L / K') (-(L / K ^ 2)) K := by
    have := ((hasDerivAt_inv hK.ne').const_mul L).const_add 1
    convert this using 1
    · funext K'; simp [div_eq_mul_inv]
    · field_simp
  have hpos : 0 < 1 + L / K := by positivity
  have h := (hasDerivAt_id K).mul (hin.log hpos.ne')
  have := h.const_mul A
  simp only [cexF]
  convert this using 1
  · funext K'; simp
  · unfold phiDeriv
    simp only [id_eq]
    have e1 : 1 / (K / L) = L / K := by field_simp
    rw [e1]
    field_simp
    ring

lemma hasDerivAt_cexF_L {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun L' => cexF A K L') (A * (K / (K + L))) L := by
  have hin : HasDerivAt (fun L' => 1 + L' / K) (1 / K) L := by
    simpa using ((hasDerivAt_id L).div_const K).const_add 1
  have hpos : 0 < 1 + L / K := by positivity
  have h := ((hin.log hpos.ne').const_mul K).const_mul A
  simp only [cexF]
  convert h using 1
  field_simp

lemma cexF_contDiffOn :
    ContDiffOn ℝ 1 (fun x : ℝ × ℝ => cexF A x.1 x.2) (Ioi 0 ×ˢ Ioi 0) := by
  simp only [cexF]
  apply contDiffOn_const.mul
  apply contDiff_fst.contDiffOn.mul
  apply ContDiffOn.log
  · exact contDiffOn_const.add (contDiff_snd.contDiffOn.div contDiff_fst.contDiffOn
      fun x hx => hx.1.ne')
  · intro x hx
    have h1 : 0 < x.1 := hx.1
    have h2 : 0 < x.2 := hx.2
    have : 0 < 1 + x.2 / x.1 := by positivity
    exact this.ne'

theorem cexF_isNeoclassical (hA : 0 < A) : IsNeoclassical (cexF A) := by
  refine isNeoclassical_of_interior ?_ ?_ ?_ ?_ cexF_contDiffOn ?_ ?_
  · intro a K L ha hK hL
    simp only [cexF]
    rcases ha.lt_or_eq with ha' | ha'
    · rw [mul_div_mul_left _ _ ha'.ne']; ring
    · rw [← ha']; simp
  · intro K L hK hL
    simp only [cexF]
    have : 0 ≤ log (1 + L / K) := Real.log_nonneg (by have := div_nonneg hL hK; linarith)
    positivity
  · rintro K L - - (h | h) <;> simp [cexF, h]
  · refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
    rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩ ⟨y1, y2⟩ ⟨hy1, hy2⟩ a b ha hb hab
    simp only [mem_Ioi] at hx1 hx2 hy1 hy2
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    have hL : 0 < a * x2 + b * y2 := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' hx2; nlinarith
      · rw [← ha'] at hab; rw [← ha', zero_mul, zero_add]; rw [zero_add] at hab
        rw [hab, one_mul]; exact hy2
    have hK : 0 < a * x1 + b * y1 := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' hx1; nlinarith
      · rw [← ha'] at hab; rw [← ha', zero_mul, zero_add]; rw [zero_add] at hab
        rw [hab, one_mul]; exact hy1
    rw [cexF_eq_phi hx1 hx2, cexF_eq_phi hy1 hy2, cexF_eq_phi hK hL]
    -- concavity of the perspective `L φ(K/L)`
    set α := a * x2 / (a * x2 + b * y2)
    set γ := b * y2 / (a * x2 + b * y2)
    have hα : 0 ≤ α := by positivity
    have hγ : 0 ≤ γ := by positivity
    have hαγ : α + γ = 1 := by simp only [α, γ]; field_simp
    have hmix : α * (x1 / x2) + γ * (y1 / y2) = (a * x1 + b * y1) / (a * x2 + b * y2) := by
      simp only [α, γ]; field_simp
    have hc := phi_concaveOn.2 (show x1 / x2 ∈ Ioi (0 : ℝ) from div_pos hx1 hx2)
      (show y1 / y2 ∈ Ioi (0 : ℝ) from div_pos hy1 hy2) hα hγ hαγ
    simp only [smul_eq_mul] at hc
    rw [hmix] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hL.le
    have e : (a * x2 + b * y2) * (α * phi (x1 / x2) + γ * phi (y1 / y2)) =
        a * (x2 * phi (x1 / x2)) + b * (y2 * phi (y1 / y2)) := by
      simp only [α, γ]; field_simp
    rw [e] at hc'
    nlinarith
  · intro K L hK hL
    rw [partialK_eq_of_hasDerivAt cexF_contDiffOn hK hL (hasDerivAt_cexF_K hK hL)]
    exact mul_pos hA (phiDeriv_pos (div_pos hK hL))
  · intro K L hK hL
    rw [partialL_eq_of_hasDerivAt cexF_contDiffOn hK hL (hasDerivAt_cexF_L hK hL)]
    have : 0 < K / (K + L) := by positivity
    positivity

lemma cex_perWorker (k : ℝ) : perWorker (cexF A) k = A * phi k := by
  simp [perWorker, cexF, phi]

lemma cex_perWorker' {k : ℝ} (hk : 0 < k) : perWorker' (cexF A) k = A * phiDeriv k := by
  simp only [perWorker']
  rw [partialK_eq_of_hasDerivAt cexF_contDiffOn hk one_pos (hasDerivAt_cexF_K hk one_pos),
    div_one]

lemma cex_wageFn {k : ℝ} (hk : 0 < k) : wageFn (cexF A) k = A * (k / (1 + k)) := by
  simp only [wageFn]
  rw [cex_perWorker, cex_perWorker' hk, ← phi_sub_mul_phiDeriv hk]
  ring

theorem cexF_isStationaryTech (hA : 0 < A) (hG : 0 < G) : IsStationaryTech (cexF A) G := by
  refine ⟨cexF_isNeoclassical hA, ?_, ?_, ?_⟩
  · -- `f'(k) ≥ A (log(1/k) - 1) → ∞`
    have hlim : Tendsto (fun k => A * (-log k - 1)) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_const_right _ (-1) (tendsto_neg_atBot_atTop.comp
        tendsto_log_nhdsGT_zero)).const_mul_atTop hA
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk : 0 < k := hk
    rw [cex_perWorker' hk]
    have := log_inv_sub_one_le_phiDeriv hk
    rw [one_div, Real.log_inv] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  · refine ⟨2 * A / G, by positivity, ?_⟩
    have hk : 0 < 2 * A / G := by positivity
    rw [cex_perWorker' hk]
    have h1 := phiDeriv_lt_log hk
    have h2 : log (1 + 1 / (2 * A / G)) ≤ 1 / (2 * A / G) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * A / G) by positivity)
      linarith
    have h3 : A * (1 / (2 * A / G)) = G / 2 := by field_simp
    nlinarith
  · intro x hx y hy hxy
    rw [cex_perWorker' hx, cex_perWorker' hy]
    exact mul_lt_mul_of_pos_left (phiDeriv_strictAntiOn hx hy hxy) hA

/-! ## Log utility -/

lemma isSeparableComponent_mul_log {a : ℝ} (ha : 0 < a) :
    IsSeparableComponent (fun c => a * log c) := by
  have hd : ∀ c, 0 < c → deriv (fun c => a * log c) c = a / c := by
    intro c hc
    rw [deriv_const_mul _ (differentiableAt_log hc.ne'), Real.deriv_log]
    ring
  refine ⟨fun c hc => ((differentiableAt_log (ne_of_gt hc)).const_mul a).differentiableWithinAt,
    fun c hc => by rw [hd c hc]; positivity, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    rw [hd x hx, hd y hy]
    exact div_lt_div_of_pos_left ha hx hxy
  · have : Tendsto (fun c : ℝ => a * c⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [hd c hc, div_eq_mul_inv]

variable {β : ℝ}

theorem logUtility_isUtility (hβ0 : 0 < β) (hβ1 : β < 1) : IsUtility (logUtility β) :=
  separable_isUtility (isSeparableComponent_mul_log (sub_pos.2 hβ1))
    (isSeparableComponent_mul_log hβ0)

lemma logUtility_isOptimalSaving_iff (hβ0 : 0 < β) (hβ1 : β < 1) {w R s : ℝ} (hw : 0 < w)
    (hR : 0 < R) : IsOptimalSaving (logUtility β) w R s ↔ s = β * w :=
  isOptimalSaving_logUtility_iff hβ0 hβ1 hw hR

/-- Log utility with `s(w, R) = β w` satisfies the hypotheses of the equilibrium system. -/
theorem logSystemContext (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hG : 0 < G) :
    SystemContext (logUtility β) (cexF A) G (fun w _ => β * w) where
  hG := hG
  tech := cexF_isStationaryTech hA hG
  utility := logUtility_isUtility hβ0 hβ1
  saving := ⟨fun _ _ hw hR => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).2 rfl,
    fun _ _ _ hw hR h => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).1 h⟩
  monotone := ⟨fun _ _ _ _ _ _ hlt => mul_lt_mul_of_pos_left hlt hβ0,
    fun _ _ _ _ _ _ _ => le_rfl⟩

end Tirole.JET
