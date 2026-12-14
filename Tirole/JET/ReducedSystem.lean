import Tirole.JET.Model

/-!
# Every equilibrium gives a solution of the reduced system

JET paper, the lemma that reduces the definition of equilibrium to the system
(utility maximization over `s ∈ (0, w)`, profit maximization, no-arbitrage, and
`N_t s_t = K_{t+1} + P_t`). `Model.lean` proves that a solution of the reduced system
gives an equilibrium (`ReducedEquilibrium.toEquilibrium`). This file proves the other
direction (`Equilibrium.toReduced`) and the equivalence (`nonempty_equilibrium_iff`).

The proof follows the paper. Fix generation `t` and write `P = P_t`, `R = R_{t+1}`, and
`R' = (P_{t+1} + D_{t+1}) / P_t` for the asset return.

* If `P = 0`, then `P_{t+1} + D_{t+1} = 0`: otherwise buying one more unit of the asset
  is free and raises old consumption.
* `R P ≤ P_{t+1} + D_{t+1}`: otherwise selling the asset and investing in capital raises
  old consumption (asset holdings are unrestricted).
* If `P > 0` and `i_t > 0`, then `R' = R`: otherwise moving investment into the asset
  raises old consumption.
* If `P > 0` and `i_t = 0` (so `K_{t+1} = 0`), the rent `R_{t+1}` is not pinned down by
  profit maximization. As in the paper's footnote, we replace it by the asset return
  `R' ≥ R`. Profit maximization at `K = 0` still holds at the higher rent.
-/

open Set

namespace Tirole.JET

/-! ## One generation -/

section Generation

variable {U : ℝ → ℝ → ℝ} {w R P P' D' cy co i x : ℝ}

/-- A plan with the same young consumption and strictly more old consumption is strictly
better, so it cannot be feasible when the current plan is optimal. -/
lemma not_feasible_of_more_co (hU : IsUtility U)
    (h : IsOptimalPlan U w R P P' D' cy co i x) {co' i' x' : ℝ} (hlt : co < co') :
    ¬ Feasible w R P P' D' cy co' i' x' := by
  intro hf
  have hle := h.2 cy co' i' x' hf
  have hcy := h.1.1
  have hco := h.1.2.1
  have hgt := hU.strictMono cy co cy co' hcy hco
    ⟨le_rfl, hlt.le, fun he => by simp at he; linarith⟩
  linarith

/-- If the asset is free today, it pays nothing tomorrow. -/
lemma ret_eq_zero_of_price_zero (hU : IsUtility U)
    (h : IsOptimalPlan U w R P P' D' cy co i x) (hP : P = 0) (hret : 0 ≤ P' + D') :
    P' + D' = 0 := by
  by_contra hne
  have hpos : 0 < P' + D' := lt_of_le_of_ne hret (Ne.symm hne)
  obtain ⟨hcy, hco, hi, hb1, hb2⟩ := h.1
  apply not_feasible_of_more_co hU h (co' := co + (P' + D')) (i' := i) (x' := x + 1)
    (by linarith)
  refine ⟨hcy, by linarith, hi, ?_, ?_⟩
  · rw [hP] at hb1 ⊢; linarith
  · rw [hb2]; ring

/-- Capital cannot pay more than the asset: `R P ≤ P' + D'`. -/
lemma rent_mul_price_le (hU : IsUtility U)
    (h : IsOptimalPlan U w R P P' D' cy co i x) (hP : 0 ≤ P) :
    R * P ≤ P' + D' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hcy, hco, hi, hb1, hb2⟩ := h.1
  apply not_feasible_of_more_co hU h (co' := co + (R * P - (P' + D'))) (i' := i + P)
    (x' := x - 1) (by linarith)
  refine ⟨hcy, by linarith, by linarith, ?_, ?_⟩
  · linarith
  · rw [hb2]; ring

/-- If the agent invests in capital and the asset has a positive price, the asset cannot
pay more than capital: `P' + D' ≤ R P`. -/
lemma ret_le_rent_mul_price (hU : IsUtility U)
    (h : IsOptimalPlan U w R P P' D' cy co i x) (hP : 0 < P) (hi : 0 < i) :
    P' + D' ≤ R * P := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hcy, hco, hi0, hb1, hb2⟩ := h.1
  -- Move all investment into the asset.
  have hgain : R * i < (P' + D') * (i / P) := by
    rw [mul_div_assoc', lt_div_iff₀ hP]
    nlinarith
  apply not_feasible_of_more_co hU h (co' := (P' + D') * (x + i / P)) (i' := 0)
    (x' := x + i / P) (by rw [hb2]; nlinarith)
  refine ⟨hcy, by linarith, le_rfl, ?_, by ring⟩
  field_simp
  linarith

end Generation

/-! ## Profit maximization at a higher rent when capital is zero -/

lemma maximizesProfit_of_le {F : ℝ → ℝ → ℝ} {R R' w L : ℝ} (hRR : R ≤ R')
    (h : MaximizesProfit F R w 0 L) : MaximizesProfit F R' w 0 L := by
  obtain ⟨_, hL, hmax⟩ := h
  refine ⟨le_rfl, hL, fun K' L' hK' hL' => ?_⟩
  have := hmax K' L' hK' hL'
  simp only [profit] at this ⊢
  nlinarith

/-! ## The reduced system from an equilibrium -/

variable {E : Economy} {K₀ : ℝ}

namespace Equilibrium

/-- The capital rent after the redefinition in the paper's footnote: at dates `t + 1` with
`P_t > 0`, use the asset return `(P_{t+1} + D_{t+1}) / P_t`. -/
noncomputable def Rred (e : Equilibrium E K₀) : ℕ → ℝ
  | 0 => e.R 0
  | t + 1 => if 0 < e.P t then (e.P (t + 1) + E.D (t + 1)) / e.P t else e.R (t + 1)

/-- Saving `s_t = i_t + P_t x_t`. -/
def sav (e : Equilibrium E K₀) (t : ℕ) : ℝ := e.i t + e.P t * e.x t

section

variable (hE : E.Standing) (e : Equilibrium E K₀)
include hE

lemma ret_nonneg (t : ℕ) : 0 ≤ e.P (t + 1) + E.D (t + 1) :=
  add_nonneg (e.P_nonneg _) (hE.D_nonneg _)

lemma rent_le_Rred (t : ℕ) : e.R (t + 1) ≤ e.Rred (t + 1) := by
  simp only [Rred]
  split_ifs with hP
  · rw [le_div_iff₀ hP]
    exact rent_mul_price_le (hE.utility t) (e.optimal t) hP.le
  · exact le_rfl

lemma Rred_pos (t : ℕ) : 0 < e.Rred t := by
  cases t with
  | zero => exact e.R_pos 0
  | succ t => exact (e.R_pos (t + 1)).trans_le (e.rent_le_Rred hE t)

/-- When investment is positive, the rent is not changed. -/
lemma Rred_eq_of_i_pos (t : ℕ) (hi : 0 < e.i t) : e.Rred (t + 1) = e.R (t + 1) := by
  simp only [Rred]
  split_ifs with hP
  · rw [div_eq_iff hP.ne']
    exact le_antisymm (ret_le_rent_mul_price (hE.utility t) (e.optimal t) hP hi)
      (rent_mul_price_le (hE.utility t) (e.optimal t) hP.le)
  · rfl

lemma noArb (t : ℕ) : e.P t = (e.P (t + 1) + E.D (t + 1)) / e.Rred (t + 1) := by
  rcases (e.P_nonneg t).lt_or_eq with hP | hP
  · have hret : 0 < e.P (t + 1) + E.D (t + 1) := by
      have h1 := rent_mul_price_le (hE.utility t) (e.optimal t) hP.le
      have := mul_pos (e.R_pos (t + 1)) hP
      linarith
    simp only [Rred, hP, ↓reduceIte]
    field_simp
  · have h0 := ret_eq_zero_of_price_zero (hE.utility t) (e.optimal t) hP.symm
      (e.ret_nonneg hE t)
    rw [h0, ← hP, zero_div]

/-- Old consumption equals `R_{t+1} s_t` with the redefined rent. -/
lemma co_eq (t : ℕ) : e.co (t + 1) = e.Rred (t + 1) * e.sav t := by
  obtain ⟨_, _, hi, _, hb2⟩ := (e.optimal t).1
  rw [hb2]
  simp only [sav]
  rcases (e.P_nonneg t).lt_or_eq with hP | hP
  · rcases hi.lt_or_eq with hi' | hi'
    · rw [e.Rred_eq_of_i_pos hE t hi']
      have := le_antisymm (ret_le_rent_mul_price (hE.utility t) (e.optimal t) hP hi')
        (rent_mul_price_le (hE.utility t) (e.optimal t) hP.le)
      rw [this]; ring
    · simp only [Rred, hP, ↓reduceIte, ← hi']
      field_simp
      ring
  · have h0 := ret_eq_zero_of_price_zero (hE.utility t) (e.optimal t) hP.symm
      (e.ret_nonneg hE t)
    simp only [Rred, ← hP, lt_irrefl, ite_false]
    rw [h0]; ring

lemma saving (t : ℕ) :
    IsOptimalSaving (E.U t) (e.w t) (e.Rred (t + 1)) (e.sav t) := by
  obtain ⟨⟨hcy, hco, hi, hb1, hb2⟩, hmax⟩ := e.optimal t
  have hco_eq := e.co_eq hE t
  have hRp := e.Rred_pos hE (t + 1)
  have hcy_eq : e.cy t = e.w t - e.sav t := by simp only [sav]; linarith
  refine ⟨⟨?_, ?_⟩, fun s' hs' => ?_⟩
  · rw [hco_eq] at hco; exact pos_of_mul_pos_right hco hRp.le
  · linarith
  rw [← hcy_eq, ← hco_eq]
  rcases (e.P_nonneg t).lt_or_eq with hP | hP
  · -- Save only in the asset.
    apply hmax (e.w t - s') (e.Rred (t + 1) * s') 0 (s' / e.P t)
    refine ⟨by linarith [hs'.2], mul_pos hRp hs'.1, le_rfl, by field_simp; ring, ?_⟩
    simp only [Rred, hP, ↓reduceIte]
    field_simp
    ring
  · -- Save only in capital.
    have h0 := ret_eq_zero_of_price_zero (hE.utility t) (e.optimal t) hP.symm
      (e.ret_nonneg hE t)
    have hR : e.Rred (t + 1) = e.R (t + 1) := by simp [Rred, ← hP]
    apply hmax (e.w t - s') (e.Rred (t + 1) * s') s' 0
    refine ⟨by linarith [hs'.2], mul_pos hRp hs'.1, hs'.1.le, by ring, ?_⟩
    rw [hR, h0]; ring

lemma profitMax' (t : ℕ) :
    MaximizesProfit (E.F t) (e.Rred t) (e.w t) (e.K t) (E.N t) := by
  have h := e.profitMax t
  rw [e.labor t] at h
  cases t with
  | zero => exact h
  | succ t =>
    rcases (e.optimal t).1.2.2.1.lt_or_eq with hi | hi
    · rw [e.Rred_eq_of_i_pos hE t hi]; exact h
    · have hK : e.K (t + 1) = 0 := by rw [← e.capital t, ← hi, mul_zero]
      rw [hK] at h ⊢
      exact maximizesProfit_of_le (e.rent_le_Rred hE t) h

omit hE in
lemma clear (t : ℕ) : E.N t * e.sav t = e.K (t + 1) + e.P t := by
  simp only [sav]
  have h1 := e.capital t
  have h2 := e.asset t
  calc E.N t * (e.i t + e.P t * e.x t) = E.N t * e.i t + e.P t * (E.N t * e.x t) := by ring
    _ = e.K (t + 1) + e.P t := by rw [h1, h2, mul_one]

end

/-- **Every equilibrium gives a solution of the reduced system**, with saving
`s_t = i_t + P_t x_t` and the same prices, wages, and capital. The capital rent is
unchanged at every date with positive investment. -/
noncomputable def toReduced (hE : E.Standing) (e : Equilibrium E K₀) :
    ReducedEquilibrium E K₀ where
  P := e.P
  R := e.Rred
  w := e.w
  s := e.sav
  K := e.K
  P_nonneg := e.P_nonneg
  R_pos := e.Rred_pos hE
  w_pos := e.w_pos
  K_nonneg := e.K_nonneg
  K_zero := e.K_zero
  saving := e.saving hE
  profitMax := e.profitMax' hE
  noArb := e.noArb hE
  clear := e.clear

end Equilibrium

/-- **Equilibrium ⇔ reduced system.** An equilibrium exists if and only if the reduced
system has a solution. -/
theorem nonempty_equilibrium_iff (hE : E.Standing) :
    Nonempty (Equilibrium E K₀) ↔ Nonempty (ReducedEquilibrium E K₀) :=
  ⟨fun ⟨e⟩ => ⟨e.toReduced hE⟩, fun ⟨r⟩ => ⟨r.toEquilibrium hE⟩⟩

end Tirole.JET
