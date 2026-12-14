module

public import Mathlib

@[expose] public section

/-!
# Gradient inequality for concave functions

If `φ` is concave on a convex set `S` and differentiable at `x₀ ∈ S`, then
`φ y ≤ φ x₀ + φ'(x₀) (y - x₀)` for all `y ∈ S`.
-/

open Filter Topology Set

namespace Tirole

theorem ConcaveOn.le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ) {x₀ y : E} {D : E →L[ℝ] ℝ}
    (hD : HasFDerivAt φ D x₀) (hx₀ : x₀ ∈ S) (hy : y ∈ S) :
    φ y ≤ φ x₀ + D (y - x₀) := by
  set g : ℝ → ℝ := fun θ => φ (x₀ + θ • (y - x₀)) with hg
  have hline : HasDerivAt (fun θ : ℝ => x₀ + θ • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have hgd : HasDerivAt g (D (y - x₀)) 0 := by
    have hD' : HasFDerivAt φ D (x₀ + (0 : ℝ) • (y - x₀)) := by simpa using hD
    exact hD'.comp_hasDerivAt (0 : ℝ) hline
  -- slopes of g at 0 tend to the derivative
  have hslope := hgd.tendsto_slope_zero_right
  -- for θ ∈ (0, 1], the slope is at least g 1 - g 0
  have hbound : ∀ᶠ θ in 𝓝[>] (0 : ℝ), φ y - φ x₀ ≤ θ⁻¹ • (g (0 + θ) - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    obtain ⟨h0, h1⟩ := hθ
    have hconc := hφ.2 hx₀ hy (show (0 : ℝ) ≤ 1 - θ by linarith) h0.le (by ring)
    have e : (1 - θ) • x₀ + θ • y = x₀ + θ • (y - x₀) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e] at hconc
    simp only [hg, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ h0]
    simp only [smul_eq_mul] at hconc
    nlinarith
  have := ge_of_tendsto hslope hbound
  linarith

end Tirole
