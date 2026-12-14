import Tirole.ECMA.Proposition1
import Tirole.JET.CobbDouglas
import Tirole.JET.Trichotomy

/-!
# Two technologies for the capital-collapse theorem

JET paper, the two examples after the capital-collapse theorem.

* Cobb-Douglas with partial depreciation, `f(k) = A k^α + (1-δ) k`:
  `cdDepF_isStationaryTech`, `cdDep_perWorker'`, `cdDep_wageFn` (`ω(k) = A (1-α) k^α`, so the
  wage bound holds with `C = A (1-α)`), `cdDep_capital_collapse`, and
  `cdDep_no_overaccumulation`: if `α > 1/2`, then `f'(k) > G` at every Diamond steady state,
  for every utility and saving function.
* The technology of the ECMA comment, `f(k) = A k log(1 + 1/k)`: `cex_wage_le`
  (`ω(k) ≤ A k`, so the wage bound holds with `α = 1` and `C = A`), and
  `cex_example_collapse`: under log utility, `D_t = D G_d^t`, and the conditions on `A` of
  Proposition 1 of the ECMA comment, capital over-accumulation holds, and the economy is in the
  capital-collapse case of the trichotomy when `k_0` is small.

A general lemma, `capitalCollapse_of_tendsto_zero`, says that under the hypotheses of the
trichotomy, if capital goes to zero in every equilibrium, the economy is in the
capital-collapse case.
-/

open Set Filter Topology Real

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ}

/-! ## Two general lemmas -/

/-- At a Diamond steady state, `G k = s(ω(k), f'(k)) < ω(k)`. -/
lemma SystemContext.steady_lt_wage (hc : SystemContext U F G s) {k : ℝ}
    (hk : k ∈ steadyStates F G s) : G * k < wageFn F k := by
  obtain ⟨hk0, hfix⟩ := hk
  have hr := hc.resid_g (hc.mem_gDom_zero (F := F) (s := s) hk0)
  rw [hfix] at hr
  simp only [gResid] at hr
  have := hc.s_lt (hc.tech.neo.wageFn_pos hk0) (hc.tech.neo.perWorker'_pos hk0)
  linarith

/-- Under the hypotheses of the trichotomy, if capital goes to zero in every equilibrium, the
economy is in the capital-collapse case. -/
theorem capitalCollapse_of_tendsto_zero (hc : SystemContext U F G s) {D : ℕ → ℝ} {K₀ : ℝ}
    (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) (hd : Summable (detD G D))
    (hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun F G s k 0)
    (hover : ∀ k ∈ steadyStates F G s, perWorker' F k < G)
    (hzero : ∀ k p, IsSystemPath F G s D K₀ k p → Tendsto k atTop (𝓝 0)) :
    CapitalCollapse F G s D K₀ := by
  rcases trichotomy hc hD hK₀ hd hsmall hover with h | h | h
  · exact h
  · exfalso
    obtain ⟨k, p, hp, -, -, kl, pl, hkl, -, hk, -⟩ := h
    exact hkl.ne' (tendsto_nhds_unique hk (hzero k p hp))
  · exfalso
    obtain ⟨a, b, hab, hS, -, hlow, -⟩ := h
    have ha : a ∈ equilibriumSet F G s D K₀ := hS ▸ ⟨le_rfl, hab.le⟩
    obtain ⟨k, p, hp, hpa⟩ := ha
    obtain ⟨-, -, kl, hkl, hk, -⟩ := hlow k p hp (hpa ▸ hab)
    exact hkl.1.ne' (tendsto_nhds_unique hk (hzero k p hp))

/-! ## Cobb-Douglas with partial depreciation -/

/-- Cobb-Douglas production with partial depreciation:
`F(K, L) = A K^α L^{1-α} + (1-δ) K`, so `f(k) = A k^α + (1-δ) k`. -/
noncomputable def cdDepF (A α δ K L : ℝ) : ℝ := cdF A α K L + (1 - δ) * K

variable {A α δ : ℝ}

lemma cdDepF_contDiffOn :
    ContDiffOn ℝ 1 (fun x : ℝ × ℝ => cdDepF A α δ x.1 x.2) (Ioi 0 ×ˢ Ioi 0) := by
  simp only [cdDepF]
  exact cdF_contDiffOn.add (contDiff_const.mul contDiff_fst).contDiffOn

lemma hasDerivAt_cdDepF_K {K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K' => cdDepF A α δ K' L)
      (A * (α * K ^ (α - 1) * L ^ (1 - α)) + (1 - δ)) K := by
  simp only [cdDepF]
  convert (hasDerivAt_cdF_K (A := A) (α := α) (L := L) hK).add
    ((hasDerivAt_id' K).const_mul (1 - δ)) using 1
  ring

lemma hasDerivAt_cdDepF_L {K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => cdDepF A α δ K L') (A * (K ^ α * ((1 - α) * L ^ (1 - α - 1)))) L := by
  simp only [cdDepF]
  exact (hasDerivAt_cdF_L hL).add_const _

theorem cdDepF_isNeoclassical (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hδ : δ ≤ 1) :
    IsNeoclassical (cdDepF A α δ) := by
  have hF := cdF_isNeoclassical hA hα0 hα1
  refine ⟨fun K L hK hL => ?_, fun a K L ha hK hL => ?_, ?_, cdDepF_contDiffOn, ?_, ?_⟩
  · simp only [cdDepF]
    have := hF.nonneg K L hK hL
    have : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK
    linarith
  · simp only [cdDepF]
    rw [hF.homogeneous a K L ha hK hL]
    ring
  · have hlin : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun x : ℝ × ℝ => (1 - δ) * x.1) := by
      refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
      ring
    exact hF.concaveOn.add hlin
  · intro K L hK hL
    rw [partialK_eq_of_hasDerivAt cdDepF_contDiffOn hK hL (hasDerivAt_cdDepF_K hK)]
    have := Real.rpow_pos_of_pos hK (α - 1)
    have := Real.rpow_pos_of_pos hL (1 - α)
    have : 0 < A * (α * K ^ (α - 1) * L ^ (1 - α)) := by positivity
    linarith
  · intro K L hK hL
    rw [partialL_eq_of_hasDerivAt cdDepF_contDiffOn hK hL (hasDerivAt_cdDepF_L hL)]
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hL (1 - α - 1)
    have : 0 < 1 - α := by linarith
    positivity

lemma cdDep_perWorker (k : ℝ) : perWorker (cdDepF A α δ) k = A * k ^ α + (1 - δ) * k := by
  simp [perWorker, cdDepF, cdF]

/-- `f'(k) = A α k^{α-1} + 1 - δ`. -/
lemma cdDep_perWorker' {k : ℝ} (hk : 0 < k) :
    perWorker' (cdDepF A α δ) k = A * α * k ^ (α - 1) + (1 - δ) := by
  simp only [perWorker']
  rw [partialK_eq_of_hasDerivAt cdDepF_contDiffOn hk one_pos (hasDerivAt_cdDepF_K hk)]
  simp only [Real.one_rpow, mul_one]
  ring

/-- `ω(k) = A (1-α) k^α`, so the wage bound of the capital-collapse theorem holds with
`C = A (1-α)`. -/
lemma cdDep_wageFn {k : ℝ} (hk : 0 < k) : wageFn (cdDepF A α δ) k = A * (1 - α) * k ^ α := by
  simp only [wageFn]
  rw [cdDep_perWorker, cdDep_perWorker' hk, Real.rpow_sub_one hk.ne']
  field_simp
  ring

/-- The technology assumption holds when `δ ≤ 1` and `1 - δ < G` (so `f'(∞) < G`). -/
theorem cdDepF_isStationaryTech (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hδ : δ ≤ 1)
    (hδG : 1 - δ < G) : IsStationaryTech (cdDepF A α δ) G := by
  refine ⟨cdDepF_isNeoclassical hA hα0 hα1 hδ, ?_, ?_, ?_⟩
  · have h := tendsto_atTop_add_const_right _ (1 - δ)
      ((tendsto_rpow_neg_nhdsGT_zero (show α - 1 < 0 by linarith)).const_mul_atTop
        (show 0 < A * α by positivity))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [cdDep_perWorker' hk]
  · set η := G - (1 - δ) with hη
    have hη0 : 0 < η := by linarith
    set k₁ := (2 * A * α / η) ^ (1 / (1 - α)) with hk₁
    have hb : 0 < 2 * A * α / η := by positivity
    have hk₁0 : 0 < k₁ := Real.rpow_pos_of_pos hb _
    refine ⟨k₁, hk₁0, ?_⟩
    rw [cdDep_perWorker' hk₁0, hk₁, ← Real.rpow_mul hb.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by
      field_simp [show (1 - α) ≠ 0 by linarith]; ring
    rw [this, Real.rpow_neg_one]
    have e : A * α * (2 * A * α / η)⁻¹ = η / 2 := by
      have : A * α ≠ 0 := by positivity
      field_simp
    rw [e]
    linarith
  · intro x hx y hy hxy
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    rw [cdDep_perWorker' hx, cdDep_perWorker' hy]
    have := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith : α - 1 < 0))
      (show 0 < A * α by positivity)
    linarith

/-- **Capital collapse with Cobb-Douglas technology.** For any preferences that satisfy the
assumptions, if `α > 1/2` and `d_t ≥ D r^t` with `D > 0` and `r ∈ (0, 1)`, capital goes to zero
in every equilibrium when `k_0` is small. -/
theorem cdDep_capital_collapse (hc : SystemContext U (cdDepF A α δ) G s)
    (hα : 1 / 2 < α) {D : ℕ → ℝ} {dl r : ℝ} (hdl : 0 < dl) (hr0 : 0 < r) (hr1 : r < 1)
    (hd : ∀ t, dl * r ^ t ≤ detD G D t) :
    ∃ κ > 0, ∀ {K₀ : ℝ} {k p : ℕ → ℝ}, K₀ ≤ κ → IsSystemPath (cdDepF A α δ) G s D K₀ k p →
      Tendsto k atTop (𝓝 0) :=
  capital_collapse hc hα one_pos (fun _ hk _ => (cdDep_wageFn hk).le) hdl hr0 hr1 hd

/-- **Cobb-Douglas with `α > 1/2` rules out capital over-accumulation.** For any utility and
saving function that satisfy the assumptions, `f'(k) > G` at every Diamond steady state `k`. -/
theorem cdDep_no_overaccumulation (hc : SystemContext U (cdDepF A α δ) G s)
    (hα : 1 / 2 < α) (hα1 : α < 1) (hδ : δ ≤ 1) {k : ℝ}
    (hk : k ∈ steadyStates (cdDepF A α δ) G s) : G < perWorker' (cdDepF A α δ) k := by
  have hG := hc.hG
  have hk0 : 0 < k := hk.1
  have hlt := hc.steady_lt_wage hk
  rw [cdDep_wageFn hk0] at hlt
  rw [cdDep_perWorker' hk0]
  -- `G k < A (1-α) k^α` gives `A α k^{α-1} > α G/(1-α) > G`
  have h1α : 0 < 1 - α := by linarith
  have hkα : k ^ (α - 1) = k ^ α / k := Real.rpow_sub_one hk0.ne' α
  have key : α * G < A * α * k ^ (α - 1) * (1 - α) := by
    rw [hkα]
    have : α * (G * k) < α * (A * (1 - α) * k ^ α) := mul_lt_mul_of_pos_left hlt (by linarith)
    rw [show A * α * (k ^ α / k) * (1 - α) = α * (A * (1 - α) * k ^ α) / k by
      field_simp]
    rw [lt_div_iff₀ hk0]
    linarith
  have hG1 : G * (1 - α) < α * G := by nlinarith
  have : G < A * α * k ^ (α - 1) := by
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle h1α.le
    linarith
  linarith

/-! ## The technology of the ECMA comment -/

/-- `ω(k) = A k/(1+k) ≤ A k`, so the wage bound of the capital-collapse theorem holds with
`α = 1` and `C = A`. -/
lemma cex_wage_le (hA : 0 < A) {k : ℝ} (hk : 0 < k) : wageFn (cexF A) k ≤ A * k ^ (1 : ℝ) := by
  rw [cex_wageFn hk, Real.rpow_one]
  have : k / (1 + k) ≤ k := div_le_self hk.le (by linarith)
  exact mul_le_mul_of_nonneg_left this hA.le

variable {β : ℝ}

lemma cex_gFun_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    G * gFun (cexF A) G (fun w _ => β * w) k 0 = β * (A * (k / (1 + k))) := by
  have hc := logSystemContext hβ0 hβ1 hA hG
  have hr := hc.resid_g (hc.mem_gDom_zero (F := cexF A) (s := fun w _ => β * w) hk)
  simp only [gResid] at hr
  rw [cex_wageFn hk] at hr
  linarith

/-- Under log utility, the Diamond steady states of the ECMA technology: `k* = βA/G - 1`. -/
lemma cex_mem_steadyStates_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hG : 0 < G) {k : ℝ} :
    k ∈ steadyStates (cexF A) G (fun w _ => β * w) ↔ 0 < k ∧ k = β * A / G - 1 := by
  constructor
  · rintro ⟨hk, hfix⟩
    refine ⟨hk, ?_⟩
    have e := cex_gFun_zero hβ0 hβ1 hA hG hk
    rw [hfix] at e
    field_simp at e ⊢
    nlinarith
  · rintro ⟨hk, rfl⟩
    refine ⟨hk, ?_⟩
    have e := cex_gFun_zero hβ0 hβ1 hA hG hk
    have h1 : 0 < 1 + (β * A / G - 1) := by linarith
    have : β * (A * ((β * A / G - 1) / (1 + (β * A / G - 1)))) = G * (β * A / G - 1) := by
      rw [show 1 + (β * A / G - 1) = β * A / G by ring]
      field_simp
    rw [this] at e
    exact mul_left_cancel₀ hG.ne' e

/-- **The ECMA technology leads to capital collapse under capital over-accumulation.** Under
log utility, `D_t = D G_d^t` with `D > 0` and `G_d ∈ (0, G)`, and
`A ≥ max {2G/β, (G/β)^2/G_d}`, the Diamond economy has the unique steady state
`k* = βA/G - 1 > 0` with `f'(k*) < G_d < G`, so the hypotheses of the trichotomy hold, and there
is `κ > 0` such that the economy is in the capital-collapse case for every `k_0 ∈ (0, κ]`. -/
theorem cex_example_collapse (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) {Gd D₀ : ℝ}
    (hGd : 0 < Gd) (hGdG : Gd < G) (hD₀ : 0 < D₀)
    (hA : max (2 * G / β) ((G / β) ^ 2 / Gd) ≤ A) :
    steadyStates (cexF A) G (fun w _ => β * w) = {β * A / G - 1} ∧ 0 < β * A / G - 1 ∧
      perWorker' (cexF A) (β * A / G - 1) < Gd ∧
      ∃ κ > 0, ∀ K₀, 0 < K₀ → K₀ ≤ κ →
        CapitalCollapse (cexF A) G (fun w _ => β * w) (fun t => D₀ * Gd ^ t) K₀ := by
  obtain ⟨-, hks, hf⟩ := prop1_i_jet hG hβ0 hβ1 hGd hA
  have hA0 : 0 < A := by
    have : 0 < 2 * G / β := by positivity
    exact this.trans_le ((le_max_left _ _).trans hA)
  have hc := logSystemContext hβ0 hβ1 hA0 hG
  set ks := β * A / G - 1 with hks_def
  have hsteady : steadyStates (cexF A) G (fun w _ => β * w) = {ks} := by
    ext k
    rw [cex_mem_steadyStates_iff hβ0 hβ1 hA0 hG, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hks, h⟩⟩
  refine ⟨hsteady, hks, hf, ?_⟩
  set D : ℕ → ℝ := fun t => D₀ * Gd ^ t with hD_def
  have hdet : ∀ t, detD G D t = D₀ * (Gd / G) ^ t := fun t => by
    simp only [detD, hD_def, div_pow]; ring
  have hr0 : 0 < Gd / G := div_pos hGd hG
  have hr1 : Gd / G < 1 := (div_lt_one hG).2 hGdG
  obtain ⟨κ, hκ, hcol⟩ := capital_collapse hc (show (1 : ℝ) / 2 < 1 by norm_num) one_pos
    (fun k hk _ => cex_wage_le hA0 hk) hD₀ hr0 hr1 (fun t => (hdet t).ge)
  refine ⟨κ, hκ, fun K₀ hK₀ hle => ?_⟩
  have hDnn : ∀ t, 0 ≤ D t := fun t => by simp only [D]; positivity
  have hsum : Summable (detD G D) := by
    rw [show detD G D = fun t => D₀ * (Gd / G) ^ t from funext hdet]
    exact (summable_geometric_of_lt_one hr0.le hr1).mul_left D₀
  have hsmall : ∃ a > 0, ∀ k, 0 < k → k < a → k < gFun (cexF A) G (fun w _ => β * w) k 0 := by
    refine ⟨ks, hks, fun k hk hka => ?_⟩
    have e := cex_gFun_zero hβ0 hβ1 hA0 hG hk
    have h1 : 0 < 1 + k := by linarith
    -- `G k < β A k/(1+k)` because `G (1+k) < β A`
    have hlt : G * (1 + k) < β * A := by
      have : k + 1 < β * A / G := by linarith
      rw [lt_div_iff₀ hG] at this
      linarith
    have : G * k < β * (A * (k / (1 + k))) := by
      rw [show β * (A * (k / (1 + k))) = k * (β * A) / (1 + k) by field_simp, lt_div_iff₀ h1]
      nlinarith
    rw [← e] at this
    exact lt_of_mul_lt_mul_left this hG.le
  have hover : ∀ k ∈ steadyStates (cexF A) G (fun w _ => β * w), perWorker' (cexF A) k < G := by
    intro k hk
    rw [hsteady, mem_singleton_iff] at hk
    rw [hk]
    exact hf.trans hGdG
  exact capitalCollapse_of_tendsto_zero hc hDnn hK₀ hsum hsmall hover
    fun k p h => hcol hle h

end Tirole.JET
