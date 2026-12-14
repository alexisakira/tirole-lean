module

public import Mathlib

@[expose] public section

/-!
# The production function of the counterexample

Pham and Toda (2026), Section 3, eq. (3.1): `φ(k) = k log(1 + 1/k)` and `f(k) = A φ(k)`.
-/

open Real Set Filter Topology

namespace Tirole

/-- `φ(k) = k log(1 + 1/k)`, eq. (3.1). -/
noncomputable def phi (k : ℝ) : ℝ := k * log (1 + 1 / k)

/-- `φ'(k) = log(1 + 1/k) - 1/(1+k)`, eq. (3.2a). -/
noncomputable def phiDeriv (k : ℝ) : ℝ := log (1 + 1 / k) - 1 / (1 + k)

lemma hasDerivAt_phi {k : ℝ} (hk : 0 < k) : HasDerivAt phi (phiDeriv k) k := by
  have h1 : HasDerivAt (fun k : ℝ => 1 + 1 / k) (-(1 / k ^ 2)) k := by
    have := (hasDerivAt_inv hk.ne').const_add 1
    simpa [one_div] using this
  have hpos : 0 < 1 + 1 / k := by positivity
  have h2 := h1.log hpos.ne'
  have h3 := (hasDerivAt_id' k).mul h2
  have e : k * (-(1 / k ^ 2) / (1 + 1 / k)) = -(1 / (1 + k)) := by
    field_simp; ring
  unfold phi phiDeriv
  convert h3 using 1
  rw [e]; ring

lemma deriv_phi {k : ℝ} (hk : 0 < k) : deriv phi k = phiDeriv k := (hasDerivAt_phi hk).deriv

/-- The wage `φ(k) - k φ'(k) = k/(1+k)`, eq. (3.2c). -/
lemma phi_sub_mul_phiDeriv {k : ℝ} (hk : 0 < k) : phi k - k * phiDeriv k = k / (1 + k) := by
  unfold phi phiDeriv
  field_simp
  ring

/-- `φ'(k) > 0`. -/
lemma phiDeriv_pos {k : ℝ} (hk : 0 < k) : 0 < phiDeriv k := by
  unfold phiDeriv
  have hx : 0 < 1 + 1 / k := by positivity
  have hne : (k / (1 + k)) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    linarith
  have := Real.log_lt_sub_one_of_pos (by positivity : 0 < k / (1 + k)) hne
  have heq : k / (1 + k) = (1 + 1 / k)⁻¹ := by field_simp; ring
  rw [heq, Real.log_inv] at this
  have h2 : 1 / (1 + k) = 1 - (1 + 1 / k)⁻¹ := by rw [← heq]; field_simp; ring
  linarith

/-- `φ'(k) < log(1 + 1/k)`. -/
lemma phiDeriv_lt_log {k : ℝ} (hk : 0 < k) : phiDeriv k < log (1 + 1 / k) := by
  unfold phiDeriv
  have : 0 < 1 / (1 + k) := by positivity
  linarith

/-- `φ'(k) ≥ log(1/k) - 1`. -/
lemma log_inv_sub_one_le_phiDeriv {k : ℝ} (hk : 0 < k) : log (1 / k) - 1 ≤ phiDeriv k := by
  unfold phiDeriv
  have h1 : log (1 / k) ≤ log (1 + 1 / k) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : 1 / (1 + k) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

lemma hasDerivAt_phiDeriv {k : ℝ} (hk : 0 < k) :
    HasDerivAt phiDeriv (-(1 / (k * (1 + k) ^ 2))) k := by
  have h1 : HasDerivAt (fun k : ℝ => 1 + 1 / k) (-(1 / k ^ 2)) k := by
    have := (hasDerivAt_inv hk.ne').const_add 1
    simpa [one_div] using this
  have hpos : 0 < 1 + 1 / k := by positivity
  have h2 := h1.log hpos.ne'
  have h3 : HasDerivAt (fun k : ℝ => 1 / (1 + k)) (-(1 / (1 + k) ^ 2)) k := by
    have := ((hasDerivAt_id k).const_add 1).inv (by simp; linarith)
    simp only [one_div]
    convert this using 1
    · ext x; simp
    · simp [neg_div]
  have h4 := h2.sub h3
  unfold phiDeriv
  convert h4 using 1
  field_simp
  ring

/-- `φ'` is strictly decreasing on `(0, ∞)`, i.e. `φ'' < 0` (eq. (3.2b)). -/
lemma phiDeriv_strictAntiOn : StrictAntiOn phiDeriv (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro k hk
    exact (hasDerivAt_phiDeriv hk).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioi] at hk
    rw [(hasDerivAt_phiDeriv hk).deriv]
    have : 0 < 1 / (k * (1 + k) ^ 2) := by have := hk.out; positivity
    linarith

end Tirole
