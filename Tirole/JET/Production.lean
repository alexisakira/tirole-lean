import Tirole.JET.Model
import Tirole.Common.Concave

/-!
# Facts about neoclassical production functions
-/

open Set Filter Topology

namespace Tirole.JET

variable {F : ℝ → ℝ → ℝ}

lemma IsNeoclassical.hasFDerivAt (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasFDerivAt (fun x : ℝ × ℝ => F x.1 x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) (K, L)) (K, L) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hmem : ((K, L) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hK, hL⟩
  exact ((hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    (hopen.mem_nhds hmem)).hasFDerivAt

lemma fderiv_apply_pair (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- With factor prices equal to marginal products, `(K, L)` maximizes profit
(by concavity and constant returns to scale). -/
theorem IsNeoclassical.maximizesProfit (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : MaximizesProfit F (partialK F K L) (partialL F K L) K L := by
  refine ⟨hK.le, hL.le, fun K' L' hK' hL' => ?_⟩
  have hg := ConcaveOn.le_add_fderiv hF.concaveOn (hF.hasFDerivAt hK hL)
    (show ((K, L) : ℝ × ℝ) ∈ Ici 0 ×ˢ Ici 0 from ⟨hK.le, hL.le⟩)
    (show ((K', L') : ℝ × ℝ) ∈ Ici 0 ×ˢ Ici 0 from ⟨hK', hL'⟩)
  simp only [Prod.mk_sub_mk] at hg
  rw [fderiv_apply_pair] at hg
  simp only [profit, partialK, partialL]
  nlinarith

/-- Euler's theorem: `F(K, L) = F_K K + F_L L`. -/
theorem IsNeoclassical.euler (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    F K L = partialK F K L * K + partialL F K L * L := by
  have := profit_eq_zero hF (hF.maximizesProfit hK hL)
  simp only [profit] at this
  linarith

/-- Gradient inequality in the capital direction. -/
lemma IsNeoclassical.le_add_partialK (hF : IsNeoclassical F) {K L K' : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hK' : 0 ≤ K') : F K' L ≤ F K L + partialK F K L * (K' - K) := by
  have hg := ConcaveOn.le_add_fderiv hF.concaveOn (hF.hasFDerivAt hK hL)
    (show ((K, L) : ℝ × ℝ) ∈ Ici 0 ×ˢ Ici 0 from ⟨hK.le, hL.le⟩)
    (show ((K', L) : ℝ × ℝ) ∈ Ici 0 ×ˢ Ici 0 from ⟨hK', hL.le⟩)
  simp only [Prod.mk_sub_mk, sub_self] at hg
  rw [fderiv_apply_pair] at hg
  simp only [partialK]
  linarith

/-- The marginal product of capital is decreasing in capital. -/
theorem IsNeoclassical.partialK_antitone (hF : IsNeoclassical F) {L K₁ K₂ : ℝ} (hL : 0 < L)
    (h₁ : 0 < K₁) (h₁₂ : K₁ ≤ K₂) : partialK F K₂ L ≤ partialK F K₁ L := by
  have h₂ : 0 < K₂ := lt_of_lt_of_le h₁ h₁₂
  have a := hF.le_add_partialK h₁ hL h₂.le
  have b := hF.le_add_partialK h₂ hL h₁.le
  rcases eq_or_lt_of_le h₁₂ with h | h
  · rw [h]
  · nlinarith

/-- Output is increasing in capital (also from `K₁ = 0`). -/
theorem IsNeoclassical.mono_K (hF : IsNeoclassical F) {L K₁ K₂ : ℝ} (hL : 0 < L)
    (h₁ : 0 ≤ K₁) (h₁₂ : K₁ ≤ K₂) : F K₁ L ≤ F K₂ L := by
  rcases eq_or_lt_of_le h₁₂ with h | h
  · rw [h]
  · have h₂ : 0 < K₂ := lt_of_le_of_lt h₁ h
    have b := hF.le_add_partialK h₂ hL h₁
    have := hF.partialK_pos K₂ L h₂ hL
    nlinarith

/-- Partial derivatives are continuous in capital. -/
theorem IsNeoclassical.continuousOn_partialK (hF : IsNeoclassical F) {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun K => partialK F K L) (Ioi 0) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hc := hF.contDiffOn.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hmap : MapsTo (fun K : ℝ => ((K, L) : ℝ × ℝ)) (Ioi 0) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun K hK => ⟨hK, hL⟩
  have := (hc.comp (by fun_prop) hmap).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  exact this

theorem IsNeoclassical.continuousOn_partialL (hF : IsNeoclassical F) {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun K => partialL F K L) (Ioi 0) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hc := hF.contDiffOn.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hmap : MapsTo (fun K : ℝ => ((K, L) : ℝ × ℝ)) (Ioi 0) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun K hK => ⟨hK, hL⟩
  exact (hc.comp (by fun_prop) hmap).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))

/-- Output is continuous in capital on `(0, ∞)`. -/
theorem IsNeoclassical.continuousOn_K (hF : IsNeoclassical F) {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun K => F K L) (Ioi 0) := by
  have hmap : MapsTo (fun K : ℝ => ((K, L) : ℝ × ℝ)) (Ioi 0) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun K hK => ⟨hK, hL⟩
  exact hF.contDiffOn.continuousOn.comp (f := fun K : ℝ => ((K, L) : ℝ × ℝ)) (by fun_prop) hmap

/-! ## Derivatives along one input -/

theorem IsNeoclassical.hasDerivAt_K (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : HasDerivAt (fun K' => F K' L) (partialK F K L) K := by
  have h := (hF.hasFDerivAt hK hL).comp_hasDerivAt K
    ((hasDerivAt_id K).prodMk (hasDerivAt_const K L))
  simpa [partialK, Function.comp_def] using h

theorem IsNeoclassical.hasDerivAt_L (hF : IsNeoclassical F) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : HasDerivAt (fun L' => F K L') (partialL F K L) L := by
  have h := (hF.hasFDerivAt hK hL).comp_hasDerivAt L
    ((hasDerivAt_const L K).prodMk (hasDerivAt_id L))
  simpa [partialL, Function.comp_def] using h

/-- **First-order conditions.** If `(K, L)` with `K, L > 0` maximizes profit at `(R, w)`,
then `R = F_K(K, L)` and `w = F_L(K, L)`. -/
theorem IsNeoclassical.foc (hF : IsNeoclassical F) {R w K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h : MaximizesProfit F R w K L) : R = partialK F K L ∧ w = partialL F K L := by
  obtain ⟨_, _, hmax⟩ := h
  constructor
  · have hloc : IsLocalMax (fun K' => profit F R w K' L) K := by
      filter_upwards [Ioi_mem_nhds hK] with K' hK'
      exact hmax K' L (le_of_lt hK') hL.le
    have hd : HasDerivAt (fun K' => profit F R w K' L) (partialK F K L - R) K := by
      have := ((hF.hasDerivAt_K hK hL).sub ((hasDerivAt_id K).const_mul R)).sub_const (w * L)
      simpa [profit] using this
    linarith [hloc.hasDerivAt_eq_zero hd]
  · have hloc : IsLocalMax (fun L' => profit F R w K L') L := by
      filter_upwards [Ioi_mem_nhds hL] with L' hL'
      exact hmax K L' hK.le (le_of_lt hL')
    have hd : HasDerivAt (fun L' => profit F R w K L') (partialL F K L - w) L := by
      have := ((hF.hasDerivAt_L hK hL).sub_const (R * K)).sub ((hasDerivAt_id L).const_mul w)
      simp only [mul_one] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun L' => by simp [profit])
    linarith [hloc.hasDerivAt_eq_zero hd]

/-- The partial derivative `F_K` is homogeneous of degree zero. -/
theorem IsNeoclassical.partialK_smul (hF : IsNeoclassical F) {a K L : ℝ} (ha : 0 < a)
    (hK : 0 < K) (hL : 0 < L) : partialK F (a * K) (a * L) = partialK F K L := by
  have h1 : HasDerivAt (fun K' => F (a * K') (a * L)) (partialK F (a * K) (a * L) * a) K :=
    (hF.hasDerivAt_K (mul_pos ha hK) (mul_pos ha hL)).comp K
      ((hasDerivAt_id K).const_mul a |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun K' => F (a * K') (a * L)) (a * partialK F K L) K := by
    have h3 := (hF.hasDerivAt_K hK hL).const_mul a
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hK] with K' hK'
    exact hF.homogeneous a K' L ha.le (le_of_lt hK') hL.le
  have := h1.unique h2
  have ha' : a ≠ 0 := ha.ne'
  field_simp at this
  linarith

/-- The partial derivative `F_L` is homogeneous of degree zero. -/
theorem IsNeoclassical.partialL_smul (hF : IsNeoclassical F) {a K L : ℝ} (ha : 0 < a)
    (hK : 0 < K) (hL : 0 < L) : partialL F (a * K) (a * L) = partialL F K L := by
  have h1 : HasDerivAt (fun L' => F (a * K) (a * L')) (partialL F (a * K) (a * L) * a) L :=
    (hF.hasDerivAt_L (mul_pos ha hK) (mul_pos ha hL)).comp L
      ((hasDerivAt_id L).const_mul a |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun L' => F (a * K) (a * L')) (a * partialL F K L) L := by
    have h3 := (hF.hasDerivAt_L hK hL).const_mul a
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hL] with L' hL'
    exact hF.homogeneous a K L' ha.le hK.le (le_of_lt hL')
  have := h1.unique h2
  have ha' : a ≠ 0 := ha.ne'
  field_simp at this
  linarith

end Tirole.JET
