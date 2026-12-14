import Tirole.Common.Bubble

/-!
# Tirole (1985)'s model in the detrended form of the comment

The model of Pham and Toda (2026), Section 2, in the form the comment uses: the system
(2.1) with the per-worker production function `f` as primitive. This is a working form
for the estimates in `Counterexample.lean`. The final ECMA results are stated on the JET
definitions (`Lemmas.lean`, `Proposition1.lean`); `toECMA` in `Proposition1.lean` turns
every JET equilibrium of the counterexample economy into a solution of this system.

Time is `t = 0, 1, …`. Agents live two periods. The population of generation `t` is
`N_t = G^t`. Agents supply one unit of labor when young. Production per worker is `f(k)`
(the paper's `f(k) = F(k, 1)`, including undepreciated capital). There is a unit supply
of an asset that pays the exogenous dividend `D_t ≥ 0`.

## Modeling choices of this working form

* We take the per-worker production function `f` as the primitive, not `F(K, L)`.
* Factor prices are given directly by the first-order conditions (2.1b):
  `R_t = f'(k_t)` and `w_t = f(k_t) - k_t f'(k_t)`, where `k_t = K_t / G^t`.
* Saving is chosen in the open interval `(0, w)`, as in eq. (UMP) of the JET paper.
  (The ECMA comment writes `[0, w]`; with the Inada condition both give the same
  solution, and the open interval avoids `log 0`.)
* We require `K_t > 0` for all `t` (the comment's `g(k, p) > 0`).
* `f'` is Mathlib's `deriv f`.
-/

open Filter Topology

namespace Tirole

/-- The primitives of a (stationary) Tirole economy. -/
structure Economy where
  /-- Gross population growth rate. -/
  G : ℝ
  /-- Utility function `U(c^y, c^o)`. -/
  U : ℝ → ℝ → ℝ
  /-- Production per worker `f(k) = F(k, 1)`. -/
  f : ℝ → ℝ
  /-- Dividend `D_t`. -/
  D : ℕ → ℝ

/-- `s` solves the saving problem (2.1a): it maximizes `U(w - s, R s)` over `s ∈ (0, w)`. -/
def IsOptimalSaving (U : ℝ → ℝ → ℝ) (w R s : ℝ) : Prop :=
  s ∈ Set.Ioo 0 w ∧ ∀ s' ∈ Set.Ioo 0 w, U (w - s') (R * s') ≤ U (w - s) (R * s)

/-- A perfect foresight equilibrium with initial capital `K₀` (Pham and Toda (2026),
eq. (2.1)): a sequence `(P_t, R_t, w_t, s_t, K_t)` of asset price, interest rate, wage,
saving, and aggregate capital. -/
@[ext]
structure Equilibrium (E : Economy) (K₀ : ℝ) where
  P : ℕ → ℝ
  R : ℕ → ℝ
  w : ℕ → ℝ
  s : ℕ → ℝ
  K : ℕ → ℝ
  K_zero : K 0 = K₀
  K_pos : ∀ t, 0 < K t
  P_nonneg : ∀ t, 0 ≤ P t
  /-- (2.1a) utility maximization -/
  saving : ∀ t, IsOptimalSaving E.U (w t) (R (t + 1)) (s t)
  /-- (2.1b) profit maximization: interest rate -/
  rent : ∀ t, R t = deriv E.f (K t / E.G ^ t)
  /-- (2.1b) profit maximization: wage -/
  wage : ∀ t, w t = E.f (K t / E.G ^ t) - K t / E.G ^ t * deriv E.f (K t / E.G ^ t)
  /-- (2.1c) no-arbitrage -/
  noArb : NoArbitrage R E.D P
  /-- (2.1d) asset market clearing -/
  clear : ∀ t, E.G ^ t * s t = K (t + 1) + P t

namespace Equilibrium

variable {E : Economy} {K₀ : ℝ} (e : Equilibrium E K₀)

/-- Detrended capital `k_t = K_t / G^t`. -/
noncomputable def k (t : ℕ) : ℝ := e.K t / E.G ^ t

/-- Detrended asset price `p_t = P_t / G^t`. -/
noncomputable def p (t : ℕ) : ℝ := e.P t / E.G ^ t

/-- The equilibrium is bubbleless: `P_t = V_t` for all `t`. -/
def IsBubbleless : Prop := Tirole.IsBubbleless e.R E.D e.P

end Equilibrium

/-- Detrended dividend `d_t = D_t / G^t`. -/
noncomputable def Economy.d (E : Economy) (t : ℕ) : ℝ := E.D t / E.G ^ t

/-! ## Logarithmic utility (Example 1) -/

/-- Logarithmic utility `U(c^y, c^o) = (1 - β) log c^y + β log c^o`, eq. (2.5). -/
noncomputable def logUtility (β : ℝ) (cy co : ℝ) : ℝ :=
  (1 - β) * Real.log cy + β * Real.log co

/-- With log utility, the optimal saving is `s(w, R) = β w`. -/
theorem isOptimalSaving_logUtility_iff {β w R s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw : 0 < w) (hR : 0 < R) :
    IsOptimalSaving (logUtility β) w R s ↔ s = β * w := by
  -- key inequality: for s' ∈ (0, w), U(w - s', R s') ≤ U((1-β)w, Rβw), strictly if s' ≠ βw
  have key : ∀ s' ∈ Set.Ioo 0 w,
      logUtility β (w - s') (R * s') ≤ logUtility β (w - β * w) (R * (β * w)) ∧
      (s' ≠ β * w → logUtility β (w - s') (R * s') < logUtility β (w - β * w) (R * (β * w))) := by
    intro s' ⟨hs0, hsw⟩
    have hy : 0 < w - s' := by linarith
    have hy' : 0 < (1 - β) * w := by nlinarith
    have hβw : 0 < β * w := by positivity
    set a := (w - s') / ((1 - β) * w) with ha
    set b := s' / (β * w) with hb
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have e1 : Real.log (w - s') = Real.log a + Real.log ((1 - β) * w) := by
      rw [← Real.log_mul ha0.ne' hy'.ne', ha, div_mul_cancel₀ _ hy'.ne']
    have e2 : Real.log (R * s') = Real.log b + Real.log (R * (β * w)) := by
      rw [← Real.log_mul hb0.ne' (by positivity), hb]
      congr 1; field_simp
    have e3 : w - β * w = (1 - β) * w := by ring
    have hsum : (1 - β) * (a - 1) + β * (b - 1) = 0 := by
      rw [ha, hb]; field_simp; ring
    have la := Real.log_le_sub_one_of_pos ha0
    have lb := Real.log_le_sub_one_of_pos hb0
    unfold logUtility
    rw [e1, e2, e3]
    refine ⟨by nlinarith, fun hne => ?_⟩
    have hb1 : b ≠ 1 := by
      intro h; apply hne; rw [hb, div_eq_one_iff_eq hβw.ne'] at h; exact h
    have lb' := Real.log_lt_sub_one_of_pos hb0 hb1
    have h1β : 0 < 1 - β := by linarith
    nlinarith
  constructor
  · rintro ⟨hs, hmax⟩
    by_contra hne
    have := (key s hs).2 hne
    have hmem : β * w ∈ Set.Ioo 0 w := ⟨by positivity, by nlinarith⟩
    have := hmax _ hmem
    linarith
  · rintro rfl
    refine ⟨⟨by positivity, by nlinarith⟩, fun s' hs' => (key s' hs').1⟩

end Tirole
