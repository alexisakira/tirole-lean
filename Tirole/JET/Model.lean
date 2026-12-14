module

public import Mathlib

@[expose] public section

/-!
# The model of the JET paper (Section 2)

This file states the primitives and the definition of a rational expectations equilibrium
exactly as in the model section of the JET paper. Everything is allowed to depend on time:
utility `U_t`, production `F_t`, and population `N_t`.

All assumptions that the paper states in words are spelled out here:

* `IsUtility`: `U_t : ℝ₊₊² → ℝ` is continuous, quasi-concave, and strictly increasing.
* `IsNeoclassical`: `F_t : ℝ₊² → ℝ₊` is homogeneous of degree 1, concave, and
  continuously differentiable on `ℝ₊₊²` with positive partial derivatives.
-/

open Set

namespace Tirole.JET

/-! ## Preferences and technology -/

/-- `x ≥ y` coordinatewise and `x ≠ y`. -/
def StrictlyGreater (a b a' b' : ℝ) : Prop := a ≤ a' ∧ b ≤ b' ∧ (a, b) ≠ (a', b')

/-- A utility function `U : ℝ₊₊² → ℝ` that is continuous, quasi-concave, and strictly
increasing (the model section, "Agents"). -/
structure IsUtility (U : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (fun c : ℝ × ℝ => U c.1 c.2) (Ioi 0 ×ˢ Ioi 0)
  quasiconcaveOn : QuasiconcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun c : ℝ × ℝ => U c.1 c.2)
  strictMono : ∀ a b a' b', 0 < a → 0 < b → StrictlyGreater a b a' b' → U a b < U a' b'

/-- Partial derivative `F_K(K, L)`. -/
noncomputable def partialK (F : ℝ → ℝ → ℝ) (K L : ℝ) : ℝ :=
  fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) (K, L) (1, 0)

/-- Partial derivative `F_L(K, L)`. -/
noncomputable def partialL (F : ℝ → ℝ → ℝ) (K L : ℝ) : ℝ :=
  fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) (K, L) (0, 1)

/-- A neoclassical production function (the model section, "Production"):
`F : ℝ₊² → ℝ₊` is homogeneous of degree 1, concave, and continuously differentiable on
`ℝ₊₊²` with positive partial derivatives. -/
structure IsNeoclassical (F : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ K L, 0 ≤ K → 0 ≤ L → 0 ≤ F K L
  homogeneous : ∀ a K L, 0 ≤ a → 0 ≤ K → 0 ≤ L → F (a * K) (a * L) = a * F K L
  concaveOn : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun x : ℝ × ℝ => F x.1 x.2)
  contDiffOn : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => F x.1 x.2) (Ioi 0 ×ˢ Ioi 0)
  partialK_pos : ∀ K L, 0 < K → 0 < L → 0 < partialK F K L
  partialL_pos : ∀ K L, 0 < K → 0 < L → 0 < partialL F K L

/-! ## The economy -/

/-- The primitives of the economy. Population `N_t` is defined for `t ≥ -1`; we store
`N_{-1}` separately as `Ninit`. -/
structure Economy where
  /-- Population of the initial old, `N_{-1}`. -/
  Ninit : ℝ
  /-- Population of the young at time `t ≥ 0`. -/
  N : ℕ → ℝ
  /-- Utility function `U_t(c^y_t, c^o_{t+1})` of generation `t`. -/
  U : ℕ → ℝ → ℝ → ℝ
  /-- Production function `F_t(K, L)`. -/
  F : ℕ → ℝ → ℝ → ℝ
  /-- Dividend `D_t`. -/
  D : ℕ → ℝ

/-- The standing assumptions of the model section. -/
structure Economy.Standing (E : Economy) : Prop where
  Ninit_pos : 0 < E.Ninit
  N_pos : ∀ t, 0 < E.N t
  utility : ∀ t, IsUtility (E.U t)
  production : ∀ t, IsNeoclassical (E.F t)
  D_nonneg : ∀ t, 0 ≤ E.D t

/-- Population of the old at time `t`: `N_{t-1}`. -/
def Economy.Nold (E : Economy) : ℕ → ℝ
  | 0 => E.Ninit
  | t + 1 => E.N t

/-! ## Agents and firms -/

/-- A plan `(c^y, c^o, i, x)` is feasible for a young agent facing wage `w`, capital rent
`R` next period, asset prices `P` today and `P'` next period, and dividend `D'` next period:
the budget constraints hold, consumption is positive, and investment is nonnegative.
Asset holdings `x ∈ ℝ` are unrestricted. -/
def Feasible (w R P P' D' cy co i x : ℝ) : Prop :=
  0 < cy ∧ 0 < co ∧ 0 ≤ i ∧ cy + i + P * x = w ∧ co = R * i + (P' + D') * x

/-- The plan maximizes utility subject to the budget constraints. -/
def IsOptimalPlan (U : ℝ → ℝ → ℝ) (w R P P' D' cy co i x : ℝ) : Prop :=
  Feasible w R P P' D' cy co i x ∧
    ∀ cy' co' i' x', Feasible w R P P' D' cy' co' i' x' → U cy' co' ≤ U cy co

/-- Profit. -/
def profit (F : ℝ → ℝ → ℝ) (R w K L : ℝ) : ℝ := F K L - R * K - w * L

/-- `(K, L)` maximizes profit over `K, L ≥ 0`. -/
def MaximizesProfit (F : ℝ → ℝ → ℝ) (R w K L : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ L ∧ ∀ K' L', 0 ≤ K' → 0 ≤ L' → profit F R w K' L' ≤ profit F R w K L

/-! ## Definition of equilibrium -/

/-- **Definition of equilibrium.** A rational expectations equilibrium with initial capital `K₀`:
a nonnegative sequence `(P_t, R_t, w_t, c^y_t, c^o_t, i_t, x_t, K_t, L_t)` with `R_t > 0`
and `w_t > 0` that satisfies conditions 1-5. -/
structure Equilibrium (E : Economy) (K₀ : ℝ) where
  P : ℕ → ℝ
  R : ℕ → ℝ
  w : ℕ → ℝ
  cy : ℕ → ℝ
  co : ℕ → ℝ
  i : ℕ → ℝ
  x : ℕ → ℝ
  K : ℕ → ℝ
  L : ℕ → ℝ
  P_nonneg : ∀ t, 0 ≤ P t
  R_pos : ∀ t, 0 < R t
  w_pos : ∀ t, 0 < w t
  x_nonneg : ∀ t, 0 ≤ x t
  K_nonneg : ∀ t, 0 ≤ K t
  K_zero : K 0 = K₀
  /-- 1. Utility maximization of the initial old. -/
  co_zero : co 0 = (E.F 0 (K 0) (L 0) - w 0 * L 0 + P 0 + E.D 0) / E.Ninit
  /-- 1. Utility maximization of generation `t ≥ 0`. -/
  optimal : ∀ t, IsOptimalPlan (E.U t) (w t) (R (t + 1)) (P t) (P (t + 1)) (E.D (t + 1))
    (cy t) (co (t + 1)) (i t) (x t)
  /-- 2. Profit maximization. -/
  profitMax : ∀ t, MaximizesProfit (E.F t) (R t) (w t) (K t) (L t)
  /-- 3. Commodity market clearing. -/
  goods : ∀ t, E.N t * (cy t + i t) + E.Nold t * co t = E.F t (K t) (L t) + E.D t
  /-- 4. Labor market clearing. -/
  labor : ∀ t, L t = E.N t
  /-- 5. Capital market clearing. -/
  capital : ∀ t, E.N t * i t = K (t + 1)
  /-- 5. Asset market clearing. -/
  asset : ∀ t, E.N t * x t = 1

/-! ## The reduced system -/

/-- `s` solves the saving problem: it maximizes `U(w - s, R s)` over `s ∈ (0, w)`. -/
def IsOptimalSaving (U : ℝ → ℝ → ℝ) (w R s : ℝ) : Prop :=
  s ∈ Ioo 0 w ∧ ∀ s' ∈ Ioo 0 w, U (w - s') (R * s') ≤ U (w - s) (R * s)

/-- The reduced system: a sequence `(P_t, R_t, w_t, s_t, K_t)` with utility
maximization, profit maximization, no-arbitrage, and market clearing. -/
structure ReducedEquilibrium (E : Economy) (K₀ : ℝ) where
  P : ℕ → ℝ
  R : ℕ → ℝ
  w : ℕ → ℝ
  s : ℕ → ℝ
  K : ℕ → ℝ
  P_nonneg : ∀ t, 0 ≤ P t
  R_pos : ∀ t, 0 < R t
  w_pos : ∀ t, 0 < w t
  K_nonneg : ∀ t, 0 ≤ K t
  K_zero : K 0 = K₀
  saving : ∀ t, IsOptimalSaving (E.U t) (w t) (R (t + 1)) (s t)
  profitMax : ∀ t, MaximizesProfit (E.F t) (R t) (w t) (K t) (E.N t)
  noArb : ∀ t, P t = (P (t + 1) + E.D (t + 1)) / R (t + 1)
  clear : ∀ t, E.N t * s t = K (t + 1) + P t

/-! ## Zero profit -/

/-- With constant returns to scale, maximized profit is zero. -/
lemma profit_eq_zero {F : ℝ → ℝ → ℝ} (hF : IsNeoclassical F) {R w K L : ℝ}
    (h : MaximizesProfit F R w K L) : profit F R w K L = 0 := by
  obtain ⟨hK, hL, hmax⟩ := h
  have h00 : F 0 0 = 0 := by
    have := hF.homogeneous 0 K L le_rfl hK hL
    simpa using this
  have h1 := hmax 0 0 le_rfl le_rfl
  have h2 := hmax (2 * K) (2 * L) (by linarith) (by linarith)
  have h3 := hF.homogeneous 2 K L (by norm_num) hK hL
  simp only [profit] at h1 h2 ⊢
  rw [h3] at h2
  rw [h00] at h1
  linarith

/-! ## Reduced system gives an equilibrium -/

/-- **Reduced system gives an equilibrium.** A solution of the reduced system defines a
rational expectations equilibrium. This is the direction used in the proof of
existence of equilibrium. -/
noncomputable def ReducedEquilibrium.toEquilibrium {E : Economy} (hE : E.Standing) {K₀ : ℝ}
    (r : ReducedEquilibrium E K₀) : Equilibrium E K₀ where
  P := r.P
  R := r.R
  w := r.w
  cy := fun t => r.w t - r.s t
  co := fun t => match t with
    | 0 => (E.F 0 (r.K 0) (E.N 0) - r.w 0 * E.N 0 + r.P 0 + E.D 0) / E.Ninit
    | t + 1 => r.R (t + 1) * r.s t
  i := fun t => r.K (t + 1) / E.N t
  x := fun t => 1 / E.N t
  K := r.K
  L := E.N
  P_nonneg := r.P_nonneg
  R_pos := r.R_pos
  w_pos := r.w_pos
  x_nonneg := fun t => by have := hE.N_pos t; positivity
  K_nonneg := r.K_nonneg
  K_zero := r.K_zero
  co_zero := rfl
  optimal := by
    intro t
    have hN := hE.N_pos t
    have hR := r.R_pos (t + 1)
    obtain ⟨⟨hs0, hsw⟩, hmax⟩ := r.saving t
    have hna := r.noArb t
    rw [eq_div_iff hR.ne'] at hna
    have hcl := r.clear t
    refine ⟨⟨by linarith, by positivity, div_nonneg (r.K_nonneg _) hN.le, ?_, ?_⟩, ?_⟩
    · show r.w t - r.s t + r.K (t + 1) / E.N t + r.P t * (1 / E.N t) = r.w t
      field_simp
      linarith
    · show r.R (t + 1) * r.s t = r.R (t + 1) * (r.K (t + 1) / E.N t) +
        (r.P (t + 1) + E.D (t + 1)) * (1 / E.N t)
      field_simp
      nlinarith
    · rintro cy' co' i' x' ⟨hcy, hco, hi, hb1, hb2⟩
      -- the alternative plan has saving s' = i' + P x', and c^o = R s' by no-arbitrage
      set s' := i' + r.P t * x' with hs'
      have hco' : co' = r.R (t + 1) * s' := by rw [hb2, hs', ← hna]; ring
      have hcy' : cy' = r.w t - s' := by rw [hs']; linarith
      have hs'0 : 0 < s' := by
        rw [hco'] at hco; exact pos_of_mul_pos_right hco hR.le
      have hs'w : s' < r.w t := by linarith
      rw [hcy', hco']
      exact hmax s' ⟨hs'0, hs'w⟩
  profitMax := r.profitMax
  goods := by
    intro t
    have hN := hE.N_pos t
    have hz := profit_eq_zero (hE.production t) (r.profitMax t)
    simp only [profit] at hz
    have hcl := r.clear t
    cases t with
    | zero =>
      simp only [Economy.Nold]
      have hN0 := hE.Ninit_pos
      field_simp
      linarith
    | succ t =>
      simp only [Economy.Nold]
      have hNt := hE.N_pos t
      have hR := r.R_pos (t + 1)
      have hna := r.noArb t
      rw [eq_div_iff hR.ne'] at hna
      have hclt := r.clear t
      field_simp
      nlinarith
  labor := fun _ => rfl
  capital := fun t => by have := hE.N_pos t; field_simp
  asset := fun t => by have := hE.N_pos t; field_simp

end Tirole.JET
