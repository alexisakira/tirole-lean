import Tirole.ECMA.Technology
import Tirole.JET.CapitalCollapse

/-!
# Cobb-Douglas production and log utility

JET paper, section "Analytical examples": Cobb-Douglas production `F(K, L) = A K^α L^{1-α}`
(full depreciation, `f(k) = A k^α`) and log utility `U = (1-β) log c^y + β log c^o`, so
`s(w, R) = β w`.

Main results:
* `cdF_isNeoclassical`, `cdF_isStationaryTech`, `cdSystemContext`: the assumptions hold.
* `cd_perWorker'`, `cd_wageFn`: `f'(k) = A α k^{α-1}`, `ω(k) = A (1-α) k^α`.
* `cd_isSystemPath_iff`: the equilibrium system in closed form.
* Change-of-variables lemma: `cd_x_of_isSystemPath` (part 1), `cd_isSystemPath_of_x` (part 2),
  with `cdK_closed`, `cdd_succ`, `cdd_div_cdP` (the three formulas).
* Convergence of capital: `tendsto_cdK` (`x_t → x < ∞`) and `tendsto_cdK_zero` (`x_t → ∞`).
* Examples: `cd_example_collapse` (unique bubbleless equilibrium with `k_t → 0`),
  `cd_example_bubbly` (unique asymptotically bubbly equilibrium),
  `cd_example_asymBubbleless` (bubbly but asymptotically bubbleless; indeterminacy case).

The example `x_t = C σ^t` uses a direct bound `k_t ≤ M σ^{-t/(1-α)}` for the summability of
dividends instead of the asymptotics of `log d_t` in the paper.
-/

open Set Filter Topology Real

namespace Tirole.JET

/-- Cobb-Douglas production `F(K, L) = A K^α L^{1-α}`. -/
noncomputable def cdF (A α K L : ℝ) : ℝ := A * (K ^ α * L ^ (1 - α))

variable {A α : ℝ}

lemma cdF_eq_perspective {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdF A α K L = L * (A * (K / L) ^ α) := by
  simp only [cdF]
  rw [Real.div_rpow hK.le hL.le, Real.rpow_sub hL, Real.rpow_one]
  have := Real.rpow_pos_of_pos hL α
  field_simp

lemma hasDerivAt_cdF_K {K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K' => cdF A α K' L) (A * (α * K ^ (α - 1) * L ^ (1 - α))) K := by
  simp only [cdF]
  exact (((Real.hasDerivAt_rpow_const (Or.inl hK.ne')).mul_const _)).const_mul A

lemma hasDerivAt_cdF_L {K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => cdF A α K L') (A * (K ^ α * ((1 - α) * L ^ (1 - α - 1)))) L := by
  simp only [cdF]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hL.ne')).const_mul _).const_mul A

lemma cdF_contDiffOn : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => cdF A α x.1 x.2) (Ioi 0 ×ˢ Ioi 0) := by
  simp only [cdF]
  apply contDiffOn_const.mul
  apply ContDiffOn.mul
  · exact contDiff_fst.contDiffOn.rpow_const_of_ne fun x hx => (show (0 : ℝ) < x.1 from hx.1).ne'
  · exact contDiff_snd.contDiffOn.rpow_const_of_ne fun x hx => (show (0 : ℝ) < x.2 from hx.2).ne'

theorem cdF_isNeoclassical (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) : IsNeoclassical (cdF A α) := by
  refine isNeoclassical_of_interior ?_ ?_ ?_ ?_ cdF_contDiffOn ?_ ?_
  · intro a K L ha hK hL
    simp only [cdF]
    rw [Real.mul_rpow ha hK, Real.mul_rpow ha hL]
    rcases ha.lt_or_eq with ha' | ha'
    · have : a ^ α * a ^ (1 - α) = a := by
        rw [← Real.rpow_add ha', add_sub_cancel, Real.rpow_one]
      calc A * (a ^ α * K ^ α * (a ^ (1 - α) * L ^ (1 - α)))
          = A * ((a ^ α * a ^ (1 - α)) * (K ^ α * L ^ (1 - α))) := by ring
        _ = a * (A * (K ^ α * L ^ (1 - α))) := by rw [this]; ring
    · rw [← ha', Real.zero_rpow hα0.ne']; ring
  · intro K L hK hL
    simp only [cdF]
    have := Real.rpow_nonneg hK α
    have := Real.rpow_nonneg hL (1 - α)
    positivity
  · rintro K L - - (h | h)
    · simp [cdF, h, Real.zero_rpow hα0.ne']
    · simp [cdF, h, Real.zero_rpow (show 1 - α ≠ 0 by linarith)]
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
    rw [cdF_eq_perspective hx1 hx2, cdF_eq_perspective hy1 hy2,
      cdF_eq_perspective hK hL]
    set phi : ℝ → ℝ := fun x => A * x ^ α with hphi
    have phi_conc : ConcaveOn ℝ (Ici 0) phi :=
      (Real.concaveOn_rpow hα0.le hα1.le).smul hA.le
    set c := a * x2 / (a * x2 + b * y2)
    set γ := b * y2 / (a * x2 + b * y2)
    have hc0 : 0 ≤ c := by positivity
    have hγ : 0 ≤ γ := by positivity
    have hcγ : c + γ = 1 := by simp only [c, γ]; field_simp
    have hmix : c * (x1 / x2) + γ * (y1 / y2) = (a * x1 + b * y1) / (a * x2 + b * y2) := by
      simp only [c, γ]; field_simp
    have hcc := phi_conc.2 (show x1 / x2 ∈ Ici (0 : ℝ) from (div_pos hx1 hx2).le)
      (show y1 / y2 ∈ Ici (0 : ℝ) from (div_pos hy1 hy2).le) hc0 hγ hcγ
    simp only [smul_eq_mul] at hcc
    rw [hmix] at hcc
    have hc' := mul_le_mul_of_nonneg_left hcc hL.le
    have e : (a * x2 + b * y2) * (c * phi (x1 / x2) + γ * phi (y1 / y2)) =
        a * (x2 * phi (x1 / x2)) + b * (y2 * phi (y1 / y2)) := by
      simp only [c, γ]; field_simp
    rw [e] at hc'
    simp only [hphi] at hc' ⊢
    nlinarith
  · intro K L hK hL
    rw [partialK_eq_of_hasDerivAt cdF_contDiffOn hK hL (hasDerivAt_cdF_K hK)]
    have := Real.rpow_pos_of_pos hK (α - 1)
    have := Real.rpow_pos_of_pos hL (1 - α)
    positivity
  · intro K L hK hL
    rw [partialL_eq_of_hasDerivAt cdF_contDiffOn hK hL (hasDerivAt_cdF_L hL)]
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hL (1 - α - 1)
    have : 0 < 1 - α := by linarith
    positivity

lemma cd_perWorker (k : ℝ) : perWorker (cdF A α) k = A * k ^ α := by
  simp [perWorker, cdF]

lemma cd_perWorker' {k : ℝ} (hk : 0 < k) : perWorker' (cdF A α) k = A * α * k ^ (α - 1) := by
  simp only [perWorker']
  rw [partialK_eq_of_hasDerivAt cdF_contDiffOn hk one_pos (hasDerivAt_cdF_K hk)]
  simp only [Real.one_rpow, mul_one]
  ring

lemma cd_wageFn {k : ℝ} (hk : 0 < k) : wageFn (cdF A α) k = A * (1 - α) * k ^ α := by
  simp only [wageFn]
  rw [cd_perWorker, cd_perWorker' hk, Real.rpow_sub_one hk.ne']
  field_simp

theorem cdF_isStationaryTech (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) {G : ℝ} (hG : 0 < G) :
    IsStationaryTech (cdF A α) G := by
  refine ⟨cdF_isNeoclassical hA hα0 hα1, ?_, ?_, ?_⟩
  · have h := (tendsto_rpow_neg_nhdsGT_zero (show α - 1 < 0 by linarith)).const_mul_atTop
      (show 0 < A * α by positivity)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [cd_perWorker' hk]
  · set k₁ := (2 * A * α / G) ^ (1 / (1 - α)) with hk₁
    have hb : 0 < 2 * A * α / G := by positivity
    have hk₁0 : 0 < k₁ := Real.rpow_pos_of_pos hb _
    refine ⟨k₁, hk₁0, ?_⟩
    rw [cd_perWorker' hk₁0, hk₁, ← Real.rpow_mul hb.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      field_simp [show (1 - α) ≠ 0 by linarith]; ring
    rw [this, Real.rpow_neg_one]
    field_simp
    nlinarith [mul_pos hA hα0]
  · intro x hx y hy hxy
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    rw [cd_perWorker' hx, cd_perWorker' hy]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith))
      (by positivity)

variable {β G : ℝ}

/-- Cobb-Douglas production with log utility satisfies the hypotheses of the equilibrium
system. -/
theorem cdSystemContext (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hG : 0 < G) : SystemContext (logUtility β) (cdF A α) G (fun w _ => β * w) where
  hG := hG
  tech := cdF_isStationaryTech hA hα0 hα1 hG
  utility := logUtility_isUtility hβ0 hβ1
  saving := ⟨fun _ _ hw hR => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).2 rfl,
    fun _ _ _ hw hR h => (logUtility_isOptimalSaving_iff hβ0 hβ1 hw hR).1 h⟩
  monotone := ⟨fun _ _ _ _ _ _ hlt => mul_lt_mul_of_pos_left hlt hβ0,
    fun _ _ _ _ _ _ _ => le_rfl⟩

/-! ## The equilibrium system in closed form -/

/-- `ρ = R/G = α/(β(1-α))`, the steady-state interest rate relative to `G`. -/
noncomputable def cdRho (α β : ℝ) : ℝ := α / (β * (1 - α))

lemma cd_saving_eq (hβ0 : 0 < β) (hα0 : 0 < α) (hα1 : α < 1) (k : ℝ) :
    β * (A * (1 - α) * k ^ α) = A * α * k ^ α / cdRho α β := by
  simp only [cdRho]
  have : 0 < 1 - α := by linarith
  field_simp

section System

variable {D : ℕ → ℝ} {K₀ : ℝ} {k p : ℕ → ℝ}

/-- **The equilibrium system with Cobb-Douglas production and log utility**:
`G k_{t+1} + p_t = β A (1-α) k_t^α` and `p_{t+1} = A α k_{t+1}^{α-1} p_t / G - d_{t+1}`. -/
theorem cd_isSystemPath_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hG : 0 < G) :
    IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ k p ↔
      k 0 = K₀ ∧ (∀ t, 0 < k t) ∧ (∀ t, 0 ≤ p t) ∧
      (∀ t, G * k (t + 1) + p t = β * (A * (1 - α) * k t ^ α)) ∧
      (∀ t, p (t + 1) = A * α * k (t + 1) ^ (α - 1) * p t / G - D (t + 1) / G ^ (t + 1)) := by
  have hc := cdSystemContext hβ0 hβ1 hA hα0 hα1 hG
  constructor
  · intro h
    refine ⟨h.k_zero, h.k_pos, h.p_nonneg, fun t => ?_, fun t => ?_⟩
    · have hr := hc.resid_g (h.mem t)
      rw [← h.k_succ t] at hr
      simp only [gResid] at hr
      rw [cd_wageFn (h.k_pos t)] at hr
      linarith
    · rw [h.p_succ t, cd_perWorker' (h.k_pos (t + 1))]
  · rintro ⟨h0, hk, hp, hkk, hpp⟩
    have hres : ∀ t, gResid (cdF A α) G (fun w _ => β * w) (k (t + 1)) (k t) (p t) = 0 := by
      intro t
      simp only [gResid]
      rw [cd_wageFn (hk t)]
      linarith [hkk t]
    exact ⟨h0, hk, hp, fun t => (hc.eq_g (hk t) (hp t) (hk (t + 1)) (hres t)).1,
      fun t => (hc.eq_g (hk t) (hp t) (hk (t + 1)) (hres t)).2,
      fun t => by rw [hpp t, cd_perWorker' (hk (t + 1))]⟩

end System

/-! ## The change of variables -/

section Change

variable {D : ℕ → ℝ} {K₀ : ℝ}

/-- Capital from the auxiliary sequence: `k_0 = K₀`, `k_{t+1} = A α k_t^α / (G x_t)`. -/
noncomputable def cdK (A α G K₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => A * α * cdK A α G K₀ x t ^ α / (G * x t)

/-- The price `p_t = (A α/ρ) k_t^α - G k_{t+1}`. -/
noncomputable def cdP (A α β G K₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  A * α * cdK A α G K₀ x t ^ α / cdRho α β - G * cdK A α G K₀ x (t + 1)

/-- Detrended dividends `d_{t+1} = (A α/G) k_{t+1}^{α-1} p_t - p_{t+1}` (and `d_0 = 0`). -/
noncomputable def cdd (A α β G K₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => A * α / G * cdK A α G K₀ x (t + 1) ^ (α - 1) * cdP A α β G K₀ x t -
      cdP A α β G K₀ x (t + 1)

/-- Aggregate dividends `D_t = d_t G^t`. -/
noncomputable def cdD (A α β G K₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ := cdd A α β G K₀ x t * G ^ t

set_option linter.unusedSectionVars false

variable (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hG : 0 < G) (hβ0 : 0 < β)
include hA hα0 hα1 hG hβ0

lemma cdRho_pos : 0 < cdRho α β := by
  simp only [cdRho]; have : 0 < 1 - α := by linarith
  positivity

omit hβ0 in
lemma cdK_pos (hK₀ : 0 < K₀) {x : ℕ → ℝ} (hx : ∀ t, 0 < x t) (t : ℕ) : 0 < cdK A α G K₀ x t := by
  induction t with
  | zero => exact hK₀
  | succ t ih =>
    simp only [cdK]
    have := Real.rpow_pos_of_pos ih α
    have := hx t
    positivity

/-- `p_t = A α k_t^α (1/ρ - 1/x_t)`. -/
lemma cdP_eq {x : ℕ → ℝ} (hx : ∀ t, 0 < x t) (t : ℕ) :
    cdP A α β G K₀ x t = A * α * cdK A α G K₀ x t ^ α * (1 / cdRho α β - 1 / x t) := by
  simp only [cdP, cdK]
  have := hx t
  field_simp

/-- `d_{t+1} = (A α/ρ) k_{t+1}^α (x_t + ρ/x_{t+1} - 1 - ρ)`. -/
lemma cdd_succ (hK₀ : 0 < K₀) {x : ℕ → ℝ} (hx : ∀ t, 0 < x t) (t : ℕ) :
    cdd A α β G K₀ x (t + 1) = A * α / cdRho α β * cdK A α G K₀ x (t + 1) ^ α *
      (x t + cdRho α β / x (t + 1) - 1 - cdRho α β) := by
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  have hk1 := hk (t + 1)
  simp only [cdd]
  rw [cdP_eq hA hα0 hα1 hG hβ0 hx, cdP_eq hA hα0 hα1 hG hβ0 hx,
    Real.rpow_sub_one hk1.ne']
  -- `k_{t+1} = A α k_t^α / (G x_t)`
  have hkt : cdK A α G K₀ x (t + 1) = A * α * cdK A α G K₀ x t ^ α / (G * x t) := rfl
  have hxt := hx t
  have hxt1 := hx (t + 1)
  have hkα := Real.rpow_pos_of_pos (hk t) α
  have hkα1 := Real.rpow_pos_of_pos hk1 α
  set u := cdK A α G K₀ x t ^ α
  set v := cdK A α G K₀ x (t + 1) ^ α
  set κ := cdK A α G K₀ x (t + 1)
  rw [hkt]
  field_simp
  ring

/-- **Change of variables, part 2.** If `x_t > ρ` and `x_t + ρ/x_{t+1} ≥ 1 + ρ` for all `t`,
then `(k, p)` defined from `x` is an equilibrium with dividends `D_t = d_t G^t`, and
`p_t > 0`, `d_t ≥ 0`. -/
theorem cd_isSystemPath_of_x (hβ1 : β < 1) (hK₀ : 0 < K₀) {x : ℕ → ℝ}
    (hx1 : ∀ t, cdRho α β < x t) (hx2 : ∀ t, 1 + cdRho α β ≤ x t + cdRho α β / x (t + 1)) :
    IsSystemPath (cdF A α) G (fun w _ => β * w) (cdD A α β G K₀ x) K₀
      (cdK A α G K₀ x) (cdP A α β G K₀ x) ∧
    (∀ t, 0 < cdP A α β G K₀ x t) ∧ (∀ t, 0 ≤ cdd A α β G K₀ x t) ∧
    (∀ t, 0 ≤ cdD A α β G K₀ x t) := by
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0
  have hx : ∀ t, 0 < x t := fun t => hρ.trans (hx1 t)
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  have hp : ∀ t, 0 < cdP A α β G K₀ x t := by
    intro t
    rw [cdP_eq hA hα0 hα1 hG hβ0 hx]
    have := Real.rpow_pos_of_pos (hk t) α
    have : 1 / x t < 1 / cdRho α β := one_div_lt_one_div_of_lt hρ (hx1 t)
    have : 0 < 1 / cdRho α β - 1 / x t := by linarith
    positivity
  have hd : ∀ t, 0 ≤ cdd A α β G K₀ x t := by
    intro t
    cases t with
    | zero => simp [cdd]
    | succ t =>
      rw [cdd_succ hA hα0 hα1 hG hβ0 hK₀ hx]
      have := Real.rpow_pos_of_pos (hk (t + 1)) α
      have : 0 ≤ x t + cdRho α β / x (t + 1) - 1 - cdRho α β := by linarith [hx2 t]
      positivity
  refine ⟨(cd_isSystemPath_iff hβ0 hβ1 hA hα0 hα1 hG).2 ⟨rfl, hk, fun t => (hp t).le,
    fun t => ?_, fun t => ?_⟩, hp, hd, fun t => mul_nonneg (hd t) (pow_pos hG t).le⟩
  · rw [cd_saving_eq hβ0 hα0 hα1]
    simp only [cdP]
    ring
  · simp only [cdD, cdd]
    have := pow_pos hG (t + 1)
    field_simp
    ring

/-- **Change of variables, part 1.** In any equilibrium with `p_t > 0` and `d_t ≥ 0`,
`x_t = A α k_t^α / (G k_{t+1})` satisfies `x_t > ρ` and `x_t + ρ/x_{t+1} ≥ 1 + ρ`. -/
theorem cd_x_of_isSystemPath (hβ1 : β < 1) {k p : ℕ → ℝ}
    (h : IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ k p) (hD : ∀ t, 0 ≤ D t)
    (hp : ∀ t, 0 < p t) :
    let x := fun t => A * α * k t ^ α / (G * k (t + 1))
    ∀ t, cdRho α β < x t ∧ 1 + cdRho α β ≤ x t + cdRho α β / x (t + 1) := by
  intro x t
  obtain ⟨-, hk, -, hkk, hpp⟩ := (cd_isSystemPath_iff hβ0 hβ1 hA hα0 hα1 hG).1 h
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0
  set ρ := cdRho α β
  have hu : ∀ t, 0 < A * α * k t ^ α := fun t => by
    have := Real.rpow_pos_of_pos (hk t) α; positivity
  have hx : ∀ t, 0 < x t := fun t => div_pos (hu t) (mul_pos hG (hk (t + 1)))
  -- `G k_{t+1} = u_t / x_t` and `p_t = u_t (1/ρ - 1/x_t)`
  have hGk : ∀ t, G * k (t + 1) = A * α * k t ^ α / x t := fun t => by
    simp only [x]; have := hk (t + 1); have := Real.rpow_pos_of_pos (hk t) α; field_simp
  have hpx : ∀ t, p t = A * α * k t ^ α * (1 / ρ - 1 / x t) := fun t => by
    have e := hkk t
    rw [cd_saving_eq hβ0 hα0 hα1, hGk t] at e
    rw [mul_sub, mul_one_div, mul_one_div]
    linarith
  have h1 : ∀ t, ρ < x t := fun t => by
    have := hp t
    rw [hpx t] at this
    have h2 : 0 < 1 / ρ - 1 / x t := pos_of_mul_pos_right this (hu t).le
    have : 1 / x t < 1 / ρ := by linarith
    exact (one_div_lt_one_div (hx t) hρ).1 this
  refine ⟨h1 t, ?_⟩
  -- `d_{t+1} = (u_{t+1}/ρ)(x_t + ρ/x_{t+1} - 1 - ρ) ≥ 0`
  have hd := hD (t + 1)
  have hdt : D (t + 1) / G ^ (t + 1) = A * α / ρ * k (t + 1) ^ α *
      (x t + ρ / x (t + 1) - 1 - ρ) := by
    have e := hpp t
    have hk1 := hk (t + 1)
    rw [hpx t, hpx (t + 1), Real.rpow_sub_one hk1.ne'] at e
    have hxt : x t = A * α * k t ^ α / (G * k (t + 1)) := rfl
    have := hx t
    have := hx (t + 1)
    have := hu t
    have hG' := hG
    have e2 : A * α * (k (t + 1) ^ α / k (t + 1)) * (A * α * k t ^ α * (1 / ρ - 1 / x t)) / G
        = A * α * k (t + 1) ^ α * (x t * (1 / ρ - 1 / x t)) := by
      rw [hxt]; field_simp
    rw [e2] at e
    have : D (t + 1) / G ^ (t + 1) = A * α * k (t + 1) ^ α * (x t * (1 / ρ - 1 / x t)) -
        A * α * k (t + 1) ^ α * (1 / ρ - 1 / x (t + 1)) := by linarith
    rw [this]
    field_simp
    ring
  have hDt : 0 ≤ D (t + 1) / G ^ (t + 1) := div_nonneg hd (pow_pos hG _).le
  rw [hdt] at hDt
  have hpos : 0 < A * α / ρ * k (t + 1) ^ α := by
    have := Real.rpow_pos_of_pos (hk (t + 1)) α; positivity
  have := nonneg_of_mul_nonneg_right (by linarith [hDt] : 0 ≤ A * α / ρ * k (t + 1) ^ α *
    (x t + ρ / x (t + 1) - 1 - ρ)) hpos
  linarith

/-- `d_t / p_t = (x_{t-1} + ρ/x_t - 1 - ρ) / (1 - ρ/x_t)` for `t ≥ 1`. -/
lemma cdd_div_cdP (hK₀ : 0 < K₀) {x : ℕ → ℝ} (hx1 : ∀ t, cdRho α β < x t) (t : ℕ) :
    cdd A α β G K₀ x (t + 1) / cdP A α β G K₀ x (t + 1) =
      (x t + cdRho α β / x (t + 1) - 1 - cdRho α β) / (1 - cdRho α β / x (t + 1)) := by
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  have hx : ∀ t, 0 < x t := fun t => hρ.trans (hx1 t)
  rw [cdd_succ hA hα0 hα1 hG hβ0 hK₀ hx, cdP_eq hA hα0 hα1 hG hβ0 hx]
  have := Real.rpow_pos_of_pos (cdK_pos hA hα0 hα1 hG hK₀ hx (t + 1)) α
  have h1 := hx (t + 1)
  have h2 : x (t + 1) - cdRho α β ≠ 0 := (sub_pos.2 (hx1 (t + 1))).ne'
  field_simp

omit hβ0 in
/-- **Closed form for capital**:
`k_{t+1} = (A α/G)^{(1-α^{t+1})/(1-α)} k_0^{α^{t+1}} / (x_t x_{t-1}^α ⋯ x_0^{α^t})`. -/
lemma cdK_closed (hK₀ : 0 < K₀) {x : ℕ → ℝ} (hx : ∀ t, 0 < x t) (t : ℕ) :
    cdK A α G K₀ x (t + 1) = (A * α / G) ^ ((1 - α ^ (t + 1)) / (1 - α)) *
      K₀ ^ (α ^ (t + 1)) / ∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t - j)) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hAG : 0 < A * α / G := by positivity
  induction t with
  | zero =>
    simp only [zero_add, pow_one, Finset.range_one, Finset.prod_singleton, Nat.sub_self,
      pow_zero, Real.rpow_one, div_self h1α, cdK]
    field_simp
  | succ t ih =>
    have hP : ∀ j ∈ Finset.range (t + 1), 0 ≤ x j ^ (α ^ (t - j)) :=
      fun j _ => (Real.rpow_pos_of_pos (hx j) _).le
    have hPpos : 0 < ∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t - j)) :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _
    have hkα : cdK A α G K₀ x (t + 1) ^ α = (A * α / G) ^ ((1 - α ^ (t + 1)) / (1 - α) * α) *
        K₀ ^ (α ^ (t + 2)) / ∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t + 1 - j)) := by
      have hprod : (∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t - j))) ^ α =
          ∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t + 1 - j)) := by
        rw [← Real.finsetProd_rpow _ _ hP]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [← Real.rpow_mul (hx j).le]
        have : t + 1 - j = (t - j) + 1 := by
          have := Finset.mem_range.1 hj; omega
        rw [this, pow_succ]
      have hK : (K₀ ^ (α ^ (t + 1))) ^ α = K₀ ^ (α ^ (t + 2)) := by
        rw [← Real.rpow_mul hK₀.le, ← pow_succ]
      rw [ih, Real.div_rpow (by positivity) hPpos.le, Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul hAG.le, hK, hprod]
    have hsplit : ∏ j ∈ Finset.range (t + 1 + 1), x j ^ (α ^ (t + 1 - j)) =
        (∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t + 1 - j))) * x (t + 1) := by
      rw [Finset.prod_range_succ, Nat.sub_self, pow_zero, Real.rpow_one]
    have hexp : (1 - α ^ (t + 1 + 1)) / (1 - α) = 1 + (1 - α ^ (t + 1)) / (1 - α) * α := by
      field_simp; ring
    have hQ : 0 < ∏ j ∈ Finset.range (t + 1), x j ^ (α ^ (t + 1 - j)) :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _
    show A * α * cdK A α G K₀ x (t + 1) ^ α / (G * x (t + 1)) = _
    rw [hkα, hsplit, hexp, Real.rpow_add hAG, Real.rpow_one]
    have := hx (t + 1)
    field_simp

end Change

/-! ## Convergence of capital -/

/-- A linear recursion `y_{t+1} = α y_t + c_t` with `0 ≤ α < 1` and `c_t → c` converges to
`c/(1-α)`. -/
lemma tendsto_of_linear_rec {α c : ℝ} {y cs : ℕ → ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hy : ∀ t, y (t + 1) = α * y t + cs t) (hc : Tendsto cs atTop (𝓝 c)) :
    Tendsto y atTop (𝓝 (c / (1 - α))) := by
  have h1α : 0 < 1 - α := by linarith
  set L := c / (1 - α) with hL
  set e := fun t => y t - L with he
  have hrec : ∀ t, e (t + 1) = α * e t + (cs t - c) := fun t => by
    simp only [he, hy t, hL]; field_simp; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hc (ε * (1 - α) / 2) (by positivity)
  -- `|e_{T+n}| ≤ α^n |e_T| + ε/2`
  have bound : ∀ n, |e (T + n)| ≤ α ^ n * |e T| + ε / 2 := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      have h1 := hT (T + n) (by omega)
      rw [Real.dist_eq] at h1
      rw [show T + (n + 1) = T + n + 1 by ring, hrec]
      calc |α * e (T + n) + (cs (T + n) - c)| ≤ |α * e (T + n)| + |cs (T + n) - c| :=
            abs_add_le _ _
        _ = α * |e (T + n)| + |cs (T + n) - c| := by rw [abs_mul, abs_of_nonneg hα0]
        _ ≤ α * (α ^ n * |e T| + ε / 2) + ε * (1 - α) / 2 := by
            gcongr
        _ = α ^ (n + 1) * |e T| + ε / 2 := by ring
  have hpow : Tendsto (fun n => α ^ n * |e T|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const |e T|
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow (ε / 2) (half_pos hε)
  refine ⟨T + N, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = T + n := ⟨t - T, by omega⟩
  have h1 := hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq]
  have := bound n
  simp only [he] at this
  linarith

/-- A linear recursion `y_{t+1} = α y_t + c_t` with `0 ≤ α < 1` and `c_t → -∞` tends to `-∞`. -/
lemma tendsto_atBot_of_linear_rec {α : ℝ} {y cs : ℕ → ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hy : ∀ t, y (t + 1) = α * y t + cs t) (hc : Tendsto cs atTop atBot) :
    Tendsto y atTop atBot := by
  rw [tendsto_atBot]
  intro M
  set M' := -M + 1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.eventually (eventually_le_atBot (-M' * (1 - α))))
  set e := fun t => y t + M'
  have step : ∀ n, e (T + n) ≤ α ^ n * max (e T) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hT (T + n) (by omega)
      have : e (T + n + 1) ≤ α * e (T + n) := by
        simp only [e]; rw [hy]; nlinarith
      calc e (T + (n + 1)) = e (T + n + 1) := by rw [Nat.add_succ]
        _ ≤ α * e (T + n) := this
        _ ≤ α * (α ^ n * max (e T) 0) := mul_le_mul_of_nonneg_left ih hα0
        _ = α ^ (n + 1) * max (e T) 0 := by ring
  have hpow : Tendsto (fun n => α ^ n * max (e T) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (max (e T) 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds one_pos))
  refine eventually_atTop.2 ⟨T + N, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = T + n := ⟨t - T, by omega⟩
  have h1 := hN n (by omega)
  have h2 := step n
  simp only [e, M'] at h2
  linarith

section Convergence

variable {K₀ : ℝ} {x : ℕ → ℝ}
variable (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hG : 0 < G) (hK₀ : 0 < K₀)
  (hx : ∀ t, 0 < x t)
include hA hα0 hα1 hG hK₀ hx

/-- `log k_{t+1} = α log k_t + log(A α / (G x_t))`. -/
lemma log_cdK_succ (t : ℕ) : Real.log (cdK A α G K₀ x (t + 1)) =
    α * Real.log (cdK A α G K₀ x t) + Real.log (A * α / (G * x t)) := by
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx t
  have := hx t
  have hkα := Real.rpow_pos_of_pos hk α
  have e : cdK A α G K₀ x (t + 1) = A * α / (G * x t) * cdK A α G K₀ x t ^ α := by
    simp only [cdK]; ring
  rw [e, Real.log_mul (by positivity) hkα.ne', Real.log_rpow hk]
  ring

/-- **Convergence of capital** (finite limit). If `x_t → x ∈ (0, ∞)`, then
`k_t → (A α / (G x))^{1/(1-α)}`. -/
theorem tendsto_cdK {xl : ℝ} (hxl : 0 < xl) (hlim : Tendsto x atTop (𝓝 xl)) :
    Tendsto (cdK A α G K₀ x) atTop (𝓝 ((A * α / (G * xl)) ^ (1 / (1 - α)))) := by
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  have hc : Tendsto (fun t => Real.log (A * α / (G * x t))) atTop
      (𝓝 (Real.log (A * α / (G * xl)))) := by
    have h1 : Tendsto (fun t => A * α / (G * x t)) atTop (𝓝 (A * α / (G * xl))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hlim) (by positivity)
    exact (Real.continuousAt_log (by positivity)).tendsto.comp h1
  have hy := tendsto_of_linear_rec (y := fun t => Real.log (cdK A α G K₀ x t)) hα0.le hα1
    (log_cdK_succ hA hα0 hα1 hG hK₀ hx) hc
  have he := (Real.continuous_exp.tendsto _).comp hy
  rw [Real.rpow_def_of_pos (by positivity)]
  convert he using 1
  · funext t; simp [Real.exp_log (hk t)]
  · congr 1; ring_nf

/-- **Convergence of capital** (infinite limit). If `x_t → ∞`, then `k_t → 0`. -/
theorem tendsto_cdK_zero (hlim : Tendsto x atTop atTop) :
    Tendsto (cdK A α G K₀ x) atTop (𝓝 0) := by
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  have hc : Tendsto (fun t => Real.log (A * α / (G * x t))) atTop atBot := by
    have h1 : Tendsto (fun t => A * α / (G * x t)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
      · have := (hlim.const_mul_atTop hG).inv_tendsto_atTop
        simpa [div_eq_mul_inv] using this.const_mul (A * α)
      · have := hx t; show 0 < A * α / (G * x t); positivity
    exact Real.tendsto_log_nhdsGT_zero.comp h1
  have hy := tendsto_atBot_of_linear_rec (y := fun t => Real.log (cdK A α G K₀ x t)) hα0.le hα1
    (log_cdK_succ hA hα0 hα1 hG hK₀ hx) hc
  have he := Real.tendsto_exp_atBot.comp hy
  refine he.congr fun t => ?_
  simp [Real.exp_log (hk t)]

end Convergence

/-! ## Example: capital collapse -/

section Examples

variable {K₀ : ℝ}

lemma detD_cdD (hG : 0 < G) {β K₀ : ℝ} {x : ℕ → ℝ} (t : ℕ) :
    detD G (cdD A α β G K₀ x) t = cdd A α β G K₀ x t := by
  simp only [detD, cdD]; have := pow_pos hG t; field_simp

/-- **Unique bubbleless equilibrium with `k_t → 0`.** Let `1/2 < α < 1`, `C ≥ 1 + ρ`,
`σ > 1`, and `x_t = C σ^t`. Then the path `(k, p)` built from `x` is the unique equilibrium of
the economy with dividends `d`; it is bubbleless and `(k_t, p_t) → (0, 0)`. Moreover, detrended
dividends are summable (Assumption 4). -/
theorem cd_example_collapse (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα : 1 / 2 < α)
    (hα1 : α < 1) (hG : 0 < G) (hK₀ : 0 < K₀) {C σ : ℝ} (hC : 1 + cdRho α β ≤ C)
    (hσ : 1 < σ) :
    let x : ℕ → ℝ := fun t => C * σ ^ t
    let k := cdK A α G K₀ x
    let p := cdP A α β G K₀ x
    let D := cdD A α β G K₀ x
    IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ k p ∧
      (∀ k' p', IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ k' p' → k' = k ∧ p' = p) ∧
      IsBubbleless (pathR (cdF A α) k) D (pathP G p) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧ Summable (detD G D) := by
  intro x k p D
  have hα0 : 0 < α := by linarith
  have hc := cdSystemContext hβ0 hβ1 hA hα0 hα1 hG
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  set ρ := cdRho α β
  have hC0 : 0 < C := by linarith
  have hσt : ∀ t, 1 ≤ σ ^ t := fun t => one_le_pow₀ hσ.le
  have hx : ∀ t, 0 < x t := fun t => by simp only [x]; positivity
  have hxC : ∀ t, C ≤ x t := fun t => by
    simp only [x]; nlinarith [hσt t]
  have hx1 : ∀ t, ρ < x t := fun t => by linarith [hxC t]
  have hx2 : ∀ t, 1 + ρ ≤ x t + ρ / x (t + 1) := fun t => by
    have := div_pos hρ (hx (t + 1)); linarith [hxC t]
  obtain ⟨h, hp, hd, hD⟩ := cd_isSystemPath_of_x hA hα0 hα1 hG hβ0 hβ1 hK₀ hx1 hx2
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  -- `x_t → ∞`, so `k_t → 0`
  have hxinf : Tendsto x atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hσ).const_mul_atTop hC0
  have hk0 : Tendsto k atTop (𝓝 0) := tendsto_cdK_zero hA hα0 hα1 hG hK₀ hx hxinf
  -- uniqueness and no bubble
  obtain ⟨hb, hu⟩ := IsSystemPath.unique_bubbleless_limsup hc hD hK₀ h (Or.inl hk0.limsup_eq)
  -- `p_t → 0`
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => k t ^ α) atTop (𝓝 0) := by
      have := hk0.rpow_const (p := α) (Or.inr hα0.le)
      rwa [Real.zero_rpow hα0.ne'] at this
    have h2 : Tendsto (fun t => k (t + 1)) atTop (𝓝 0) := hk0.comp (tendsto_add_atTop_nat 1)
    have := ((h1.const_mul (A * α)).div_const ρ).sub (h2.const_mul G)
    simp only [mul_zero, zero_div, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [p, cdP, k]; ring
  refine ⟨h, hu, hb, hk0, hp0, ?_⟩
  -- summability: `k_t ≤ M θ^t` with `θ = σ^{-1/(1-α)}`
  have h1α : 0 < 1 - α := by linarith
  set θ := σ ^ (-(1 / (1 - α))) with hθ_def
  have hσ0 : 0 < σ := by linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hσ0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hσ (by
    have : 0 < 1 / (1 - α) := by positivity
    linarith)
  have hθσ : θ ^ (1 - α) * σ = 1 := by
    rw [hθ_def, ← Real.rpow_mul hσ0.le]
    have : -(1 / (1 - α)) * (1 - α) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]; field_simp
  set Z := A * α / (G * C * θ) with hZ
  have hZ0 : 0 < Z := by positivity
  set M := max K₀ (Z ^ (1 / (1 - α))) with hM_def
  have hM0 : 0 < M := lt_max_of_lt_left hK₀
  have hMZ : Z ≤ M ^ (1 - α) := by
    have h1 : Z ^ (1 / (1 - α)) ≤ M := le_max_right _ _
    have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hZ0 _).le h1 h1α.le
    rwa [← Real.rpow_mul hZ0.le, one_div_mul_cancel h1α.ne', Real.rpow_one] at h2
  have hMM : M ^ α * M ^ (1 - α) = M := by
    rw [← Real.rpow_add hM0, add_sub_cancel, Real.rpow_one]
  have hkb : ∀ t, k t ≤ M * θ ^ t := by
    intro t
    induction t with
    | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
    | succ t ih =>
      have hkt := hk t
      have e1 : k (t + 1) = A * α * k t ^ α / (G * (C * σ ^ t)) := rfl
      have e2 : k t ^ α ≤ M ^ α * (θ ^ α) ^ t := by
        calc k t ^ α ≤ (M * θ ^ t) ^ α := Real.rpow_le_rpow hkt.le ih hα0.le
          _ = M ^ α * (θ ^ α) ^ t := by
              rw [Real.mul_rpow hM0.le (by positivity), Real.rpow_pow_comm hθ0.le]
      have e3 : (θ ^ α) ^ t / σ ^ t = θ ^ t := by
        rw [div_eq_iff (by positivity), ← mul_pow]
        congr 1
        have : θ ^ α * (θ ^ (1 - α) * σ) = θ * σ := by
          rw [← mul_assoc, ← Real.rpow_add hθ0, add_sub_cancel, Real.rpow_one]
        rw [hθσ, mul_one] at this
        rw [this]
      rw [e1]
      have hσt0 : 0 < σ ^ t := by positivity
      calc A * α * k t ^ α / (G * (C * σ ^ t))
          ≤ A * α * (M ^ α * (θ ^ α) ^ t) / (G * (C * σ ^ t)) := by gcongr
        _ = Z * θ * M ^ α * ((θ ^ α) ^ t / σ ^ t) := by rw [hZ]; field_simp
        _ = Z * θ * M ^ α * θ ^ t := by rw [e3]
        _ ≤ M ^ (1 - α) * θ * M ^ α * θ ^ t := by gcongr
        _ = (M ^ α * M ^ (1 - α)) * θ ^ (t + 1) := by ring
        _ = M * θ ^ (t + 1) := by rw [hMM]
  -- `d_{t+1} ≤ (2 A α C/ρ) M^α θ^α q^t` with `q = θ^α σ < 1`
  set q := θ ^ α * σ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have hinv : θ ^ (1 - α) = σ⁻¹ := eq_inv_of_mul_eq_one_left hθσ
    have : q = θ ^ (2 * α - 1) := by
      rw [hq, show 2 * α - 1 = α - (1 - α) by ring, Real.rpow_sub hθ0, hinv, div_inv_eq_mul]
    rw [this]
    exact Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  set K := 2 * A * α * C / ρ * M ^ α * θ ^ α
  have hdb : ∀ t, cdd A α β G K₀ x (t + 1) ≤ K * q ^ t := by
    intro t
    rw [cdd_succ hA hα0 hα1 hG hβ0 hK₀ hx]
    have hk1 := hk (t + 1)
    have hxt := hx t
    have hρx : ρ / x (t + 1) ≤ x t := by
      have : ρ / x (t + 1) ≤ 1 := (div_le_one (hx (t + 1))).2 (hx1 (t + 1)).le
      have : 1 ≤ x t := by linarith [hxC t]
      linarith
    have e1 : x t + ρ / x (t + 1) - 1 - ρ ≤ 2 * (C * σ ^ t) := by
      have : x t = C * σ ^ t := rfl
      linarith
    have e2 : k (t + 1) ^ α ≤ M ^ α * θ ^ α * (θ ^ α) ^ t := by
      calc k (t + 1) ^ α ≤ (M * θ ^ (t + 1)) ^ α := Real.rpow_le_rpow hk1.le (hkb _) hα0.le
        _ = M ^ α * θ ^ α * (θ ^ α) ^ t := by
            rw [Real.mul_rpow hM0.le (by positivity), ← Real.rpow_pow_comm hθ0.le, pow_succ]
            ring
    have hpos : 0 ≤ x t + ρ / x (t + 1) - 1 - ρ := by linarith [hx2 t]
    calc A * α / ρ * cdK A α G K₀ x (t + 1) ^ α * (x t + ρ / x (t + 1) - 1 - ρ)
        ≤ A * α / ρ * (M ^ α * θ ^ α * (θ ^ α) ^ t) * (2 * (C * σ ^ t)) := by
          gcongr
      _ = K * q ^ t := by simp only [K, hq]; rw [mul_pow]; ring
  have hsum : Summable (fun t => cdd A α β G K₀ x (t + 1)) :=
    Summable.of_nonneg_of_le (fun t => hd (t + 1)) hdb
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left K)
  have : Summable (cdd A α β G K₀ x) := (summable_nat_add_iff 1).1 hsum
  exact this.congr fun t => (detD_cdD hG t).symm

end Examples

/-! ## Diamond steady states -/

/-- `g(k, 0) = A α k^α / (ρ G)`. -/
lemma cd_gFun_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    gFun (cdF A α) G (fun w _ => β * w) k 0 = A * α * k ^ α / (cdRho α β * G) := by
  have hc := cdSystemContext hβ0 hβ1 hA hα0 hα1 hG
  have hm := hc.mem_gDom_zero (F := cdF A α) (s := fun w _ => β * w) hk
  have hr := hc.resid_g hm
  simp only [gResid] at hr
  rw [cd_wageFn hk, cd_saving_eq hβ0 hα0 hα1] at hr
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  have e : G * gFun (cdF A α) G (fun w _ => β * w) k 0 = A * α * k ^ α / cdRho α β := by
    linarith
  rw [eq_div_iff (by positivity)]
  calc gFun (cdF A α) G (fun w _ => β * w) k 0 * (cdRho α β * G)
      = (G * gFun (cdF A α) G (fun w _ => β * w) k 0) * cdRho α β := by ring
    _ = A * α * k ^ α := by rw [e]; field_simp

/-- At every Diamond steady state, `f'(k) = ρ G`. -/
lemma cd_perWorker'_steady (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hG : 0 < G) {kl : ℝ} (hkl : kl ∈ steadyStates (cdF A α) G (fun w _ => β * w)) :
    perWorker' (cdF A α) kl = cdRho α β * G := by
  obtain ⟨hk, hfix⟩ := hkl
  rw [cd_gFun_zero hβ0 hβ1 hA hα0 hα1 hG hk] at hfix
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  rw [cd_perWorker' hk, Real.rpow_sub_one hk.ne']
  field_simp at hfix ⊢
  linarith

section Examples2

variable {K₀ : ℝ}

/-- **Unique asymptotically bubbly equilibrium.** Let `α < β/(1+β)` (so `ρ < 1`), `C > 0`,
`σ ∈ (ρ, 1)`, and `x_t = 1 + C σ^t`. Then the path built from `x` is an equilibrium, and the
economy is in the bubble necessity case of the trichotomy: the equilibrium is unique and
asymptotically bubbly, and it converges to `(k, p, G)` with `p > 0`. Detrended dividends are
summable. -/
theorem cd_example_bubbly (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α)
    (hαβ : α < β / (1 + β)) (hG : 0 < G) (hK₀ : 0 < K₀) {C σ : ℝ} (hC : 0 < C)
    (hσρ : cdRho α β < σ) (hσ1 : σ < 1) :
    let x : ℕ → ℝ := fun t => 1 + C * σ ^ t
    let D := cdD A α β G K₀ x
    IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ (cdK A α G K₀ x) (cdP A α β G K₀ x) ∧
      BubbleNecessity (cdF A α) G (fun w _ => β * w) D K₀ ∧ Summable (detD G D) := by
  intro x D
  have hα1 : α < 1 := by
    have : β / (1 + β) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hc := cdSystemContext hβ0 hβ1 hA hα0 hα1 hG
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  set ρ := cdRho α β with hρ_def
  have hσ0 : 0 < σ := hρ.trans hσρ
  have hx : ∀ t, 0 < x t := fun t => by simp only [x]; positivity
  have hx1' : ∀ t, 1 ≤ x t := fun t => by
    simp only [x]; have : 0 < C * σ ^ t := by positivity
    linarith
  have hρ1 : ρ < 1 := hσρ.trans hσ1
  have hx1 : ∀ t, ρ < x t := fun t => hρ1.trans_le (hx1' t)
  -- the bracket `x_t + ρ/x_{t+1} - 1 - ρ` is between `C σ^t (1 - ρσ)` and `C σ^t`
  have hbr : ∀ t, C * σ ^ t * (1 - ρ * σ) ≤ x t + ρ / x (t + 1) - 1 - ρ ∧
      x t + ρ / x (t + 1) - 1 - ρ ≤ C * σ ^ t := by
    intro t
    have hxt1 := hx1' (t + 1)
    have hx0 := hx (t + 1)
    have e : x t + ρ / x (t + 1) - 1 - ρ = C * σ ^ t - ρ * (C * σ ^ (t + 1)) / x (t + 1) := by
      simp only [x]; field_simp; ring
    rw [e]
    have hpos : 0 ≤ ρ * (C * σ ^ (t + 1)) / x (t + 1) := by positivity
    refine ⟨?_, by linarith⟩
    have : ρ * (C * σ ^ (t + 1)) / x (t + 1) ≤ ρ * (C * σ ^ (t + 1)) :=
      div_le_self (by positivity) hxt1
    have e2 : ρ * (C * σ ^ (t + 1)) = C * σ ^ t * (ρ * σ) := by ring
    nlinarith
  have hx2 : ∀ t, 1 + ρ ≤ x t + ρ / x (t + 1) := fun t => by
    have := (hbr t).1
    have : 0 ≤ C * σ ^ t * (1 - ρ * σ) := by
      have : ρ * σ < 1 := by nlinarith
      have := pow_pos hσ0 t
      positivity
    linarith
  obtain ⟨h, hp, hd, hD⟩ := cd_isSystemPath_of_x hA hα0 hα1 hG hβ0 hβ1 hK₀ hx1 hx2
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  -- `x_t → 1`, so `k_t → k̄ > 0`
  have hxlim : Tendsto x atTop (𝓝 1) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C).const_add 1
    simpa using this
  set kbar := (A * α / (G * 1)) ^ (1 / (1 - α))
  have hkbar : 0 < kbar := Real.rpow_pos_of_pos (by positivity) _
  have hklim := tendsto_cdK hA hα0 hα1 hG hK₀ hx one_pos hxlim
  have hkα : Tendsto (fun t => cdK A α G K₀ x t ^ α) atTop (𝓝 (kbar ^ α)) :=
    hklim.rpow_const (Or.inr hα0.le)
  -- bounds on `k_t^α`
  obtain ⟨B, hB⟩ := hkα.bddAbove_range
  have hkαpos := Real.rpow_pos_of_pos hkbar α
  have hkα_low : ∀ᶠ t in atTop, kbar ^ α / 2 ≤ cdK A α G K₀ x (t + 1) ^ α :=
    ((hkα.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_nhds (half_lt_self hkαpos))).mono fun t ht => ht
  -- `d_{t+1} = (A α/ρ) k_{t+1}^α · bracket`
  have hdd := cdd_succ hA hα0 hα1 hG hβ0 hK₀ hx (β := β)
  -- summability
  have hdb : ∀ t, cdd A α β G K₀ x (t + 1) ≤ (A * α / ρ * B * C) * σ ^ t := by
    intro t
    rw [hdd]
    have hb1 : cdK A α G K₀ x (t + 1) ^ α ≤ B := hB ⟨t + 1, rfl⟩
    have := Real.rpow_pos_of_pos (hk (t + 1)) α
    have hbrnn : 0 ≤ x t + ρ / x (t + 1) - 1 - ρ := by linarith [hx2 t]
    have hB0 : 0 ≤ B := this.le.trans hb1
    calc A * α / ρ * cdK A α G K₀ x (t + 1) ^ α * (x t + ρ / x (t + 1) - 1 - ρ)
        ≤ A * α / ρ * B * (C * σ ^ t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) (hbr t).2 hbrnn
            (by positivity)
      _ = A * α / ρ * B * C * σ ^ t := by ring
  have hsum1 : Summable (fun t => cdd A α β G K₀ x (t + 1)) :=
    Summable.of_nonneg_of_le (fun t => hd (t + 1)) hdb
      ((summable_geometric_of_lt_one hσ0.le hσ1).mul_left _)
  have hdsum : Summable (detD G D) :=
    ((summable_nat_add_iff 1).1 hsum1).congr fun t => (detD_cdD hG t).symm
  -- the bubble necessity condition `f'(k) < G_d` on `𝒦*`
  have hnec : ∀ kl ∈ steadyStates (cdF A α) G (fun w _ => β * w),
      RateBelowGd D (perWorker' (cdF A α) kl) := by
    intro kl hkl
    rw [cd_perWorker'_steady hβ0 hβ1 hA hα0 hα1 hG hkl]
    set σ' := (ρ + σ) / 2
    have hσ'0 : 0 < σ' := by positivity
    have hσ'1 : ρ < σ' := by simp only [σ']; linarith
    have hσ'2 : σ' < σ := by simp only [σ']; linarith
    refine ⟨σ' * G, by nlinarith, ?_⟩
    -- eventually `σ'^{t+1} < d_{t+1}`
    set κ := A * α / ρ * (kbar ^ α / 2) * (C * (1 - ρ * σ))
    have hκ : 0 < κ := by
      have : ρ * σ < 1 := by nlinarith
      have : 0 < 1 - ρ * σ := by linarith
      positivity
    have hratio : Tendsto (fun t => (σ' / σ) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hσ0).2 hσ'2)
    have hev : ∀ᶠ t in atTop, σ' ^ (t + 1) < cdd A α β G K₀ x (t + 1) := by
      filter_upwards [hkα_low, hratio.eventually (gt_mem_nhds (show 0 < κ / σ' by positivity))]
        with t ht hr
      rw [hdd]
      have hσt := pow_pos hσ0 t
      have e1 : σ' ^ (t + 1) < κ * σ ^ t := by
        rw [div_pow, div_lt_div_iff₀ hσt hσ'0] at hr
        rw [pow_succ]
        linarith
      have e2 : κ * σ ^ t ≤ A * α / ρ * cdK A α G K₀ x (t + 1) ^ α *
          (x t + ρ / x (t + 1) - 1 - ρ) := by
        have hb := (hbr t).1
        have := Real.rpow_pos_of_pos (hk (t + 1)) α
        have : 0 ≤ C * σ ^ t * (1 - ρ * σ) := by
          have : ρ * σ < 1 := by nlinarith
          positivity
        calc κ * σ ^ t = A * α / ρ * (kbar ^ α / 2) * (C * σ ^ t * (1 - ρ * σ)) := by
              simp only [κ]; ring
          _ ≤ A * α / ρ * cdK A α G K₀ x (t + 1) ^ α * (x t + ρ / x (t + 1) - 1 - ρ) := by
              gcongr
      linarith
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    refine ⟨max N T + 1, by omega, ?_⟩
    have h1 := hT (max N T) (le_max_right _ _)
    simp only [D, cdD]
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right h1 (pow_pos hG _)
  refine ⟨h, ?_, hdsum⟩
  rcases collapse_or_bubble' hc hD hK₀ hdsum hnec with ⟨k', p', h', hu', -, hk'0, -⟩ | hBN
  · exfalso
    obtain ⟨rfl, rfl⟩ := hu' _ _ h
    exact hkbar.ne' (tendsto_nhds_unique hklim hk'0)
  · exact hBN

/-- **Bubbly but asymptotically bubbleless equilibrium.** Let `α < β/(1+β)` (so `ρ < 1`),
`C > 0`, and `x_t = ρ + C ρ^t`. Then the path built from `x` is a bubbly but asymptotically
bubbleless equilibrium, with `d_t/p_t = C ρ^{t-1}`. All assumptions of the trichotomy hold, and
the economy is in the indeterminacy case. -/
theorem cd_example_asymBubbleless (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hα0 : 0 < α)
    (hαβ : α < β / (1 + β)) (hG : 0 < G) (hK₀ : 0 < K₀) {C : ℝ} (hC : 0 < C) :
    let x : ℕ → ℝ := fun t => cdRho α β + C * cdRho α β ^ t
    let k := cdK A α G K₀ x
    let p := cdP A α β G K₀ x
    let D := cdD A α β G K₀ x
    IsSystemPath (cdF A α) G (fun w _ => β * w) D K₀ k p ∧
      ¬ IsBubbleless (pathR (cdF A α) k) D (pathP G p) ∧
      Tendsto (pathB (cdF A α) G D k p) atTop (𝓝 0) ∧
      (∀ t, cdd A α β G K₀ x (t + 1) / p (t + 1) = C * cdRho α β ^ t) ∧
      Summable (detD G D) ∧
      (∃ a > 0, ∀ k, 0 < k → k < a → k < gFun (cdF A α) G (fun w _ => β * w) k 0) ∧
      (∀ kl ∈ steadyStates (cdF A α) G (fun w _ => β * w), perWorker' (cdF A α) kl < G) ∧
      Indeterminacy (cdF A α) G (fun w _ => β * w) D K₀ := by
  intro x k p D
  have hα1 : α < 1 := by
    have : β / (1 + β) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hc := cdSystemContext hβ0 hβ1 hA hα0 hα1 hG
  have hρ := cdRho_pos hA hα0 hα1 hG hβ0 (β := β)
  set ρ := cdRho α β with hρ_def
  have hρ1 : ρ < 1 := by
    simp only [hρ_def, cdRho]
    have : 0 < 1 - α := by linarith
    rw [div_lt_one (by positivity)]
    rw [lt_div_iff₀ (by linarith)] at hαβ
    nlinarith
  have hy : ∀ t, 0 < C * ρ ^ t := fun t => by positivity
  have hx : ∀ t, 0 < x t := fun t => by simp only [x]; linarith [hy t]
  have hx1 : ∀ t, ρ < x t := fun t => by simp only [x]; linarith [hy t]
  have hxs : ∀ t, x (t + 1) = ρ * (1 + C * ρ ^ t) := fun t => by simp only [x]; ring
  -- the bracket equals `(C ρ^t)^2 / (1 + C ρ^t)`
  have hbr : ∀ t, x t + ρ / x (t + 1) - 1 - ρ = (C * ρ ^ t) ^ 2 / (1 + C * ρ ^ t) := by
    intro t
    rw [hxs]
    have := hy t
    simp only [x]
    field_simp
    ring
  have hx2 : ∀ t, 1 + ρ ≤ x t + ρ / x (t + 1) := fun t => by
    have := hbr t
    have : 0 ≤ (C * ρ ^ t) ^ 2 / (1 + C * ρ ^ t) := by have := hy t; positivity
    linarith
  obtain ⟨h, hp, hd, hD⟩ := cd_isSystemPath_of_x hA hα0 hα1 hG hβ0 hβ1 hK₀ hx1 hx2
  have hk := cdK_pos hA hα0 hα1 hG hK₀ hx
  -- `d_{t+1}/p_{t+1} = C ρ^t`
  have hdp : ∀ t, cdd A α β G K₀ x (t + 1) / p (t + 1) = C * ρ ^ t := by
    intro t
    rw [cdd_succ hA hα0 hα1 hG hβ0 hK₀ hx, hbr t]
    simp only [p]
    rw [cdP_eq hA hα0 hα1 hG hβ0 hx, hxs]
    simp only [← hρ_def]
    have := Real.rpow_pos_of_pos (hk (t + 1)) α
    have := hy t
    field_simp
    ring
  -- `x_t → ρ`, so `k_t → k*` and `p_t → 0`
  have hxlim : Tendsto x atTop (𝓝 ρ) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul C).const_add ρ
    simpa using this
  set kstar := (A * α / (G * ρ)) ^ (1 / (1 - α))
  have hkstar : 0 < kstar := Real.rpow_pos_of_pos (by positivity) _
  have hklim := tendsto_cdK hA hα0 hα1 hG hK₀ hx hρ hxlim
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => cdK A α G K₀ x t ^ α) atTop (𝓝 (kstar ^ α)) :=
      hklim.rpow_const (Or.inr hα0.le)
    have h2 : Tendsto (fun t => 1 / ρ - 1 / x t) atTop (𝓝 (1 / ρ - 1 / ρ)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div hxlim hρ.ne')
    have := (h1.const_mul (A * α)).mul h2
    rw [sub_self, mul_zero] at this
    refine this.congr fun t => ?_
    simp only [p]
    rw [cdP_eq hA hα0 hα1 hG hβ0 hx]
  have hb0 : Tendsto (pathB (cdF A α) G D k p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp0
      (fun t => IsSystemPath.pathB_nonneg hc hD h t) (fun t => IsSystemPath.pathB_le hc hD h t)
  -- bubbly: `∑ D_t / P_t = ∑ d_t / p_t < ∞`
  have hPpos : ∀ t, 0 < pathP G p t := fun t => mul_pos (pow_pos hG t) (hp t)
  have hnb : ¬ IsBubbleless (pathR (cdF A α) k) D (pathP G p) := by
    rw [isBubbleless_iff_not_summable (IsSystemPath.pathR_pos hc h) hD
      (IsSystemPath.noArbitrage hc h) hPpos, not_not]
    have e : ∀ t, D (t + 1) / pathP G p (t + 1) = C * ρ ^ t := fun t => by
      rw [← hdp t]
      simp only [D, cdD, pathP]
      have := pow_pos hG (t + 1)
      have := hp (t + 1)
      field_simp
    refine (summable_nat_add_iff 1).1 ?_
    exact ((summable_geometric_of_lt_one hρ.le hρ1).mul_left C).congr fun t => (e t).symm
  -- summable dividends: `d_{t+1} = C ρ^t p_{t+1} ≤ C ρ^t P̄`
  obtain ⟨Pb, hPb⟩ := hp0.bddAbove_range
  have hdsum : Summable (detD G D) := by
    have hle : ∀ t, cdd A α β G K₀ x (t + 1) ≤ C * Pb * ρ ^ t := fun t => by
      have e := hdp t
      rw [div_eq_iff (hp (t + 1)).ne'] at e
      rw [e]
      have : p (t + 1) ≤ Pb := hPb ⟨t + 1, rfl⟩
      have := hy t
      nlinarith
    have h1 : Summable (fun t => cdd A α β G K₀ x (t + 1)) :=
      Summable.of_nonneg_of_le (fun t => hd (t + 1)) hle
        ((summable_geometric_of_lt_one hρ.le hρ1).mul_left _)
    exact ((summable_nat_add_iff 1).1 h1).congr fun t => (detD_cdD hG t).symm
  -- `g(k, 0) > k` below `k*`
  have hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun (cdF A α) G (fun w _ => β * w) k 0 := by
    refine ⟨kstar, hkstar, fun k hk0 hka => ?_⟩
    rw [cd_gFun_zero hβ0 hβ1 hA hα0 hα1 hG hk0]
    have h1α : 0 < 1 - α := by linarith
    have hks : kstar ^ (1 - α) = A * α / (G * ρ) := by
      simp only [kstar]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
    have h1 : k ^ (1 - α) < kstar ^ (1 - α) := Real.rpow_lt_rpow hk0.le hka h1α
    rw [hks] at h1
    have hkk : k = k ^ (1 - α) * k ^ α := by
      rw [← Real.rpow_add hk0, sub_add_cancel, Real.rpow_one]
    have hkα := Real.rpow_pos_of_pos hk0 α
    rw [lt_div_iff₀ (by positivity)]
    calc k * (ρ * G) = k ^ (1 - α) * (G * ρ) * k ^ α := by
          conv_lhs => rw [hkk]
          ring
      _ < A * α / (G * ρ) * (G * ρ) * k ^ α := by gcongr
      _ = A * α * k ^ α := by field_simp
  have hover : ∀ kl ∈ steadyStates (cdF A α) G (fun w _ => β * w), perWorker' (cdF A α) kl < G :=
    fun kl hkl => by
      rw [cd_perWorker'_steady hβ0 hβ1 hA hα0 hα1 hG hkl]
      nlinarith
  refine ⟨h, hnb, hb0, hdp, hdsum, hsmall, hover, ?_⟩
  rcases trichotomy hc hD hK₀ hdsum hsmall hover with
    ⟨k', p', h', hu, -, hk'0, -⟩ | ⟨k', p', h', hu, ⟨ε, hε, hev⟩, -⟩ | hI
  · exfalso
    obtain ⟨rfl, rfl⟩ := hu _ _ h
    exact hkstar.ne' (tendsto_nhds_unique hklim hk'0)
  · exfalso
    obtain ⟨rfl, rfl⟩ := hu _ _ h
    obtain ⟨t, ht1, ht2⟩ := (hev.and (hb0.eventually (gt_mem_nhds hε))).exists
    linarith
  · exact hI

end Examples2

end Tirole.JET
