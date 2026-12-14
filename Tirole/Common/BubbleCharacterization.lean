import Tirole.Common.Bubble

/-!
# Bubble characterization (Montrucchio, 2004, Proposition 7)

JET paper, the bubble characterization lemma: if `P_t > 0` for all `t`, the asset has a
bubble (`P_t > V_t`) if and only if `∑ D_t / P_t < ∞`.

Proof. By no-arbitrage, `R_{t+1} = (P_{t+1} + D_{t+1}) / P_t`, so the discounted price is
`P_{t+n} / (R_{t+1} ⋯ R_{t+n}) = P_t / ∏_{j=1}^n (1 + D_{t+j} / P_{t+j})`.
Iterating no-arbitrage, this discounted price tends to `P_t - V_t`. With `a_j = D_j / P_j ≥ 0`,
`1 + ∑ a_j ≤ ∏ (1 + a_j) ≤ exp (∑ a_j)`, so the product stays bounded if and only if
`∑ a_j < ∞`.

Main results:
* `fundValue_lt_iff_summable`: `V_t < P_t ↔ Summable (D_j / P_j)`, for each `t`.
* `isBubbleless_iff_not_summable`: the price is bubbleless iff `∑ D_t / P_t = ∞`.
-/

open Finset Filter Topology

namespace Tirole

variable {R D P : ℕ → ℝ}

/-- `1 + ∑ a_j ≤ ∏ (1 + a_j)` for `a_j ≥ 0`. -/
lemma one_add_sum_le_prod {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    1 + ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1 + a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 := ha n
    have h2 : 0 ≤ ∑ j ∈ range n, a j := sum_nonneg fun j _ => ha j
    nlinarith

/-- `∏ (1 + a_j) ≤ exp (∑ a_j)` for `a_j ≥ 0`. -/
lemma prod_le_exp_sum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    ∏ j ∈ range n, (1 + a j) ≤ Real.exp (∑ j ∈ range n, a j) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun j _ => by linarith [ha j])
    fun j _ => by linarith [Real.add_one_le_exp (a j)]

/-- The discounted price as a product: `P_{t+n} / (R_{t+1} ⋯ R_{t+n}) =
P_t / ∏_{j<n} (1 + D_{t+j+1} / P_{t+j+1})`. -/
lemma discPrice_eq_prod (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (h : NoArbitrage R D P)
    (hP : ∀ j, 0 < P j) (t n : ℕ) :
    P (t + n) / disc R t n = P t / ∏ j ∈ range n, (1 + D (t + j + 1) / P (t + j + 1)) := by
  induction n with
  | zero => simp [disc]
  | succ n ih =>
    have hPn := hP (t + n)
    have hPn1 := hP (t + n + 1)
    have hRn := hR (t + n + 1)
    have hd := disc_pos hR t n
    have hQ : 0 < ∏ j ∈ range n, (1 + D (t + j + 1) / P (t + j + 1)) :=
      prod_pos fun j _ => by
        have := div_nonneg (hD (t + j + 1)) (hP (t + j + 1)).le
        linarith
    rw [div_eq_div_iff hd.ne' hQ.ne'] at ih
    have hRel : P (t + n) * R (t + n + 1) = P (t + n + 1) + D (t + n + 1) := by
      have := h (t + n)
      field_simp at this
      linarith
    have e : P (t + n + 1) * (1 + D (t + n + 1) / P (t + n + 1)) =
        P (t + n + 1) + D (t + n + 1) := by
      field_simp
    have hq1 : 0 < 1 + D (t + n + 1) / P (t + n + 1) := by
      have := div_nonneg (hD (t + n + 1)) hPn1.le
      linarith
    rw [prod_range_succ, disc_succ, show t + (n + 1) = t + n + 1 by ring,
      div_eq_div_iff (by positivity) (by positivity)]
    rw [show P (t + n + 1) * ((∏ j ∈ range n, (1 + D (t + j + 1) / P (t + j + 1))) *
        (1 + D (t + n + 1) / P (t + n + 1))) =
        (∏ j ∈ range n, (1 + D (t + j + 1) / P (t + j + 1))) *
          (P (t + n + 1) * (1 + D (t + n + 1) / P (t + n + 1))) by ring, e, ← hRel]
    linear_combination R (t + n + 1) * ih

/-- **Bubble characterization** (Montrucchio, 2004). If prices are positive, then at each
date `V_t < P_t` if and only if `∑ D_j / P_j < ∞`. -/
theorem fundValue_lt_iff_summable (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j)
    (h : NoArbitrage R D P) (hP : ∀ j, 0 < P j) (t : ℕ) :
    fundValue R D t < P t ↔ Summable (fun j => D j / P j) := by
  set b : ℕ → ℝ := fun j => D (t + j + 1) / P (t + j + 1) with hb_def
  have hb : ∀ j, 0 ≤ b j := fun j => div_nonneg (hD _) (hP _).le
  have hQpos : ∀ n, 0 < ∏ j ∈ range n, (1 + b j) := fun n =>
    prod_pos fun j _ => by linarith [hb j]
  -- the discounted price tends to `P_t - V_t`
  have hsum := summable_pvTerm hR hD h (fun j => (hP j).le) t
  have hlim : Tendsto (fun n => P t / ∏ j ∈ range n, (1 + b j)) atTop
      (𝓝 (P t - fundValue R D t)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : (fun n => P t / ∏ j ∈ range n, (1 + b j)) =
        fun n => P t - ∑ s ∈ range n, pvTerm R D t s := by
      funext n
      rw [← discPrice_eq_prod hR hD h hP t n]
      have := noArbitrage_iterate hR h t n
      linarith
    rw [h2]
    exact tendsto_const_nhds.sub h1
  have hshift : Summable (fun j => D j / P j) ↔ Summable b := by
    rw [show b = fun j => (fun j => D j / P j) (j + (t + 1)) from
      funext fun j => by simp only [hb_def]; ring_nf]
    exact (summable_nat_add_iff (t + 1)).symm
  rw [hshift]
  constructor
  · intro hlt
    by_contra hns
    have htop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hb).1 hns
    have h0 : Tendsto (fun n => P t / (1 + ∑ j ∈ range n, b j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 htop)
    have hle := le_of_tendsto_of_tendsto' hlim h0 fun n => by
      have hS : 0 < 1 + ∑ j ∈ range n, b j := by
        linarith [sum_nonneg fun j (_ : j ∈ range n) => hb j]
      exact div_le_div_of_nonneg_left (hP t).le hS (one_add_sum_le_prod hb n)
    linarith
  · intro hs
    set T := ∑' j, b j
    have hge := ge_of_tendsto' hlim fun n => by
      have h1 : ∑ j ∈ range n, b j ≤ T := hs.sum_le_tsum _ fun j _ => hb j
      have h2 : ∏ j ∈ range n, (1 + b j) ≤ Real.exp T :=
        (prod_le_exp_sum hb n).trans (Real.exp_le_exp.2 h1)
      exact div_le_div_of_nonneg_left (hP t).le (hQpos n) h2
    have : 0 < P t / Real.exp T := div_pos (hP t) (Real.exp_pos T)
    linarith

/-- **Bubbleless iff `∑ D_t / P_t = ∞`**, when prices are positive. -/
theorem isBubbleless_iff_not_summable (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j)
    (h : NoArbitrage R D P) (hP : ∀ j, 0 < P j) :
    IsBubbleless R D P ↔ ¬ Summable (fun j => D j / P j) := by
  constructor
  · intro hb hs
    have := (fundValue_lt_iff_summable hR hD h hP 0).2 hs
    rw [fundValue_eq_of_isBubbleless hb 0] at this
    exact lt_irrefl _ this
  · intro hns t
    have hle := fundValue_le hR hD h (fun j => (hP j).le) t
    have hnlt := mt (fundValue_lt_iff_summable hR hD h hP t).1 hns
    have heq : fundValue R D t = P t := le_antisymm hle (not_lt.1 hnlt)
    rw [← heq]
    exact (summable_pvTerm hR hD h (fun j => (hP j).le) t).hasSum

end Tirole
