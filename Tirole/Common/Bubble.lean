module

public import Mathlib

@[expose] public section

/-!
# Fundamental value and bubbles

General facts about an asset with price `P`, dividend `D`, and gross interest rate `R`
that satisfy the no-arbitrage condition `P_t = (P_{t+1} + D_{t+1}) / R_{t+1}`
(Pham and Toda (2026), eq. (2.1c)). We define the fundamental value (eq. (2.2)) and
the notion of a bubbleless price.
-/

open Finset Filter Topology

namespace Tirole

/-- The discount factor `R_{t+1} ⋯ R_{t+n}`. -/
def disc (R : ℕ → ℝ) (t n : ℕ) : ℝ := ∏ j ∈ range n, R (t + j + 1)

/-- The `s`-th term of the fundamental value at time `t`:
`D_{t+s+1} / (R_{t+1} ⋯ R_{t+s+1})`. -/
noncomputable def pvTerm (R D : ℕ → ℝ) (t s : ℕ) : ℝ := D (t + s + 1) / disc R t (s + 1)

/-- The fundamental value `V_t = ∑_{s ≥ 1} D_{t+s} / (R_{t+1} ⋯ R_{t+s})`, eq. (2.2). -/
noncomputable def fundValue (R D : ℕ → ℝ) (t : ℕ) : ℝ := ∑' s, pvTerm R D t s

/-- The no-arbitrage condition (2.1c). -/
def NoArbitrage (R D P : ℕ → ℝ) : Prop := ∀ t, P t = (P (t + 1) + D (t + 1)) / R (t + 1)

/-- The price is *bubbleless* if it equals the fundamental value at every date,
i.e. the series defining `V_t` converges to `P_t`. -/
def IsBubbleless (R D P : ℕ → ℝ) : Prop := ∀ t, HasSum (pvTerm R D t) (P t)

variable {R D P : ℕ → ℝ}

@[simp] lemma disc_zero (t : ℕ) : disc R t 0 = 1 := by simp [disc]

lemma disc_succ (t n : ℕ) : disc R t (n + 1) = disc R t n * R (t + n + 1) := by
  simp [disc, prod_range_succ]

lemma disc_pos (hR : ∀ j, 0 < R j) (t n : ℕ) : 0 < disc R t n :=
  prod_pos fun _ _ => hR _

/-- Iterating the no-arbitrage condition:
`P_t = ∑_{s<n} D_{t+s+1}/(R_{t+1}⋯R_{t+s+1}) + P_{t+n}/(R_{t+1}⋯R_{t+n})`. -/
lemma noArbitrage_iterate (hR : ∀ j, 0 < R j) (h : NoArbitrage R D P) (t n : ℕ) :
    P t = ∑ s ∈ range n, pvTerm R D t s + P (t + n) / disc R t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, h (t + n), disc_succ]
    have h1 := hR (t + n + 1)
    have h2 := disc_pos hR t n
    unfold pvTerm
    rw [disc_succ, show t + (n + 1) = t + n + 1 by ring]
    field_simp
    ring

/-- If the discounted price `P_{t+n}/(R_{t+1}⋯R_{t+n})` tends to zero for every `t`,
then the price is bubbleless. -/
lemma isBubbleless_of_tendsto (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j)
    (h : NoArbitrage R D P)
    (hlim : ∀ t, Tendsto (fun n => P (t + n) / disc R t n) atTop (𝓝 0)) :
    IsBubbleless R D P := by
  intro t
  have hnn : ∀ s, 0 ≤ pvTerm R D t s := fun s =>
    div_nonneg (hD _) (disc_pos hR _ _).le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have : (fun n => ∑ s ∈ range n, pvTerm R D t s) =
      fun n => P t - P (t + n) / disc R t n := by
    funext n
    have := noArbitrage_iterate hR h t n
    linarith
  rw [this]
  simpa using (tendsto_const_nhds (x := P t)).sub (hlim t)

/-- If interest rates are eventually above `c > G`, then `G^n / (R_{t+1}⋯R_{t+n}) → 0`. -/
lemma tendsto_pow_div_disc {G c : ℝ} (hG : 0 < G) (hGc : G < c) (hR : ∀ j, 0 < R j)
    {J : ℕ} (hJ : ∀ j ≥ J, c ≤ R j) (t : ℕ) :
    Tendsto (fun n => G ^ n / disc R t n) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun n => G ^ n / disc R t n with ha
  have hc : 0 < c := hG.trans hGc
  set q := G / c with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hc]; exact hGc
  have hapos : ∀ n, 0 ≤ a n := fun n => div_nonneg (by positivity) (disc_pos hR t n).le
  have step : ∀ n, J ≤ t + n + 1 → a (n + 1) ≤ a n * q := by
    intro n hn
    have hRn : c ≤ R (t + n + 1) := hJ _ hn
    have hRpos := hR (t + n + 1)
    have hd := disc_pos hR t n
    simp only [ha, hq, disc_succ, pow_succ]
    rw [div_le_iff₀ (by positivity)]
    have : G ^ n / disc R t n * (G / c) * (disc R t n * R (t + n + 1)) =
        G ^ n * G * (R (t + n + 1) / c) := by field_simp
    rw [this]
    have h1 : 1 ≤ R (t + n + 1) / c := by rw [le_div_iff₀ hc]; linarith
    have h2 : 0 ≤ G ^ n * G := by positivity
    nlinarith
  have bound : ∀ m, a (J + m) ≤ a J * q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (J + (m + 1)) = a ((J + m) + 1) := by rfl
        _ ≤ a (J + m) * q := step _ (by omega)
        _ ≤ a J * q ^ m * q := by gcongr
        _ = a J * q ^ (m + 1) := by ring
  rw [← tendsto_add_atTop_iff_nat J]
  have hlim : Tendsto (fun m => a J * q ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (a J)
  exact squeeze_zero (fun m => hapos _) (fun m => by rw [add_comm]; exact bound m) hlim

/-- If the detrended price `P_j / G^j` is bounded and interest rates are eventually
above some `c > G`, then the price is bubbleless. -/
lemma isBubbleless_of_bounded {G c M : ℝ} (hG : 0 < G) (hGc : G < c)
    (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (h : NoArbitrage R D P)
    (hP0 : ∀ j, 0 ≤ P j) (hPM : ∀ j, P j ≤ M * G ^ j)
    {J : ℕ} (hJ : ∀ j ≥ J, c ≤ R j) : IsBubbleless R D P := by
  apply isBubbleless_of_tendsto hR hD h
  intro t
  have hlim := (tendsto_pow_div_disc hG hGc hR hJ t).const_mul (M * G ^ t)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => div_nonneg (hP0 _) (disc_pos hR t n).le) (fun n => ?_) hlim
  have hd := disc_pos hR t n
  calc P (t + n) / disc R t n ≤ M * G ^ (t + n) / disc R t n := by
        gcongr; exact hPM _
    _ = M * G ^ t * (G ^ n / disc R t n) := by rw [pow_add]; ring

/-! ## Finite-horizon prices -/

lemma disc_succ_left (t n : ℕ) : disc R t (n + 1) = R (t + 1) * disc R (t + 1) n := by
  simp only [disc, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  ring

/-- The present value of the next `n` dividends: `∑_{s<n} D_{t+s+1}/(R_{t+1}⋯R_{t+s+1})`.
With `n = T - t`, this is the asset price at `t` in an economy that ends at `T` with
terminal price zero. -/
noncomputable def pvSum (R D : ℕ → ℝ) (t n : ℕ) : ℝ := ∑ s ∈ range n, pvTerm R D t s

lemma pvSum_zero (t : ℕ) : pvSum R D t 0 = 0 := by simp [pvSum]

/-- The finite-horizon price satisfies the no-arbitrage condition. -/
lemma pvSum_succ (hR : ∀ j, 0 < R j) (t n : ℕ) :
    pvSum R D t (n + 1) = (pvSum R D (t + 1) n + D (t + 1)) / R (t + 1) := by
  have hR1 := hR (t + 1)
  simp only [pvSum, Finset.sum_range_succ']
  rw [eq_div_iff hR1.ne', add_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have h1 := disc_pos hR (t + 1) (j + 1)
    simp only [pvTerm]
    rw [disc_succ_left t (j + 1), show t + (j + 1) + 1 = t + 1 + j + 1 by ring]
    field_simp
  · simp only [pvTerm, disc_succ_left, disc_zero]
    field_simp

lemma pvSum_nonneg (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (t n : ℕ) : 0 ≤ pvSum R D t n :=
  Finset.sum_nonneg fun _ _ => div_nonneg (hD _) (disc_pos hR _ _).le

/-- Higher interest rates give a lower finite-horizon price. -/
lemma pvSum_anti {R' : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hRR' : ∀ j, R j ≤ R' j)
    (hD : ∀ j, 0 ≤ D j) (t n : ℕ) : pvSum R' D t n ≤ pvSum R D t n := by
  apply Finset.sum_le_sum
  intro s _
  have hR' : ∀ j, 0 < R' j := fun j => lt_of_lt_of_le (hR j) (hRR' j)
  apply div_le_div_of_nonneg_left (hD _) (disc_pos hR _ _)
  unfold disc
  apply Finset.prod_le_prod₀ (fun j _ => (hR _).le) fun j _ => hRR' _

/-! ## Fundamental value in equilibrium -/

lemma pvTerm_nonneg (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (t s : ℕ) : 0 ≤ pvTerm R D t s :=
  div_nonneg (hD _) (disc_pos hR _ _).le

/-- With a nonnegative price, the partial sums of the fundamental value are at most `P_t`. -/
lemma sum_pvTerm_le (hR : ∀ j, 0 < R j) (h : NoArbitrage R D P) (hP : ∀ j, 0 ≤ P j)
    (t n : ℕ) : ∑ s ∈ range n, pvTerm R D t s ≤ P t := by
  have := noArbitrage_iterate hR h t n
  have := div_nonneg (hP (t + n)) (disc_pos hR t n).le
  linarith

lemma summable_pvTerm (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (h : NoArbitrage R D P)
    (hP : ∀ j, 0 ≤ P j) (t : ℕ) : Summable (pvTerm R D t) :=
  summable_of_sum_range_le (pvTerm_nonneg hR hD t) (sum_pvTerm_le hR h hP t)

/-- **The price is at least the fundamental value**: `V_t ≤ P_t`. -/
lemma fundValue_le (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (h : NoArbitrage R D P)
    (hP : ∀ j, 0 ≤ P j) (t : ℕ) : fundValue R D t ≤ P t :=
  Summable.tsum_le_of_sum_range_le (summable_pvTerm hR hD h hP t) (sum_pvTerm_le hR h hP t)

lemma fundValue_nonneg (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) (t : ℕ) :
    0 ≤ fundValue R D t :=
  tsum_nonneg (pvTerm_nonneg hR hD t)

/-- In a bubbleless price, `V_t = P_t`. -/
lemma fundValue_eq_of_isBubbleless (h : IsBubbleless R D P) (t : ℕ) : fundValue R D t = P t :=
  (h t).tsum_eq

/-- **Higher future interest rates give a lower fundamental value**, provided the
fundamental value at the lower rates is finite (which holds in equilibrium). -/
lemma fundValue_anti {R' : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) {t : ℕ}
    (hRR' : ∀ j, t < j → R j ≤ R' j) (hsum : Summable (pvTerm R D t)) :
    fundValue R' D t ≤ fundValue R D t := by
  have hR' : ∀ j, t < j → 0 < R' j := fun j hj => (hR j).trans_le (hRR' j hj)
  have hle : ∀ s, pvTerm R' D t s ≤ pvTerm R D t s := by
    intro s
    apply div_le_div_of_nonneg_left (hD _) (disc_pos hR _ _)
    unfold disc
    exact Finset.prod_le_prod₀ (fun j _ => (hR _).le) fun j _ => hRR' _ (by omega)
  have hnn : ∀ s, 0 ≤ pvTerm R' D t s := by
    intro s
    apply div_nonneg (hD _)
    unfold disc
    exact Finset.prod_nonneg fun j _ => (hR' _ (by omega)).le
  exact (hsum.of_nonneg_of_le hnn hle).tsum_le_tsum hle hsum

/-- The fundamental value satisfies the no-arbitrage recursion
`V_t = (V_{t+1} + D_{t+1}) / R_{t+1}`, when both series converge. -/
lemma fundValue_succ (hR : ∀ j, 0 < R j) (t : ℕ) (h0 : Summable (pvTerm R D t))
    (h1 : Summable (pvTerm R D (t + 1))) :
    fundValue R D t = (fundValue R D (t + 1) + D (t + 1)) / R (t + 1) := by
  have a := (tendsto_add_atTop_iff_nat 1).2 h0.hasSum.tendsto_sum_nat
  have b := ((h1.hasSum.tendsto_sum_nat.add_const (D (t + 1))).div_const (R (t + 1)))
  refine tendsto_nhds_unique a (b.congr fun n => ?_)
  have := pvSum_succ (D := D) hR t n
  simp only [pvSum] at this
  exact this.symm

/-- **No bubble at date 0 means no bubble at any date.** The bubble `B_t = P_t - V_t`
satisfies `R_{t+1} B_t = B_{t+1}`, so `B_0 = 0` gives `B_t = 0` for all `t`. -/
lemma isBubbleless_of_fundValue_zero (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j)
    (h : NoArbitrage R D P) (hP : ∀ j, 0 ≤ P j) (h0 : fundValue R D 0 = P 0) :
    IsBubbleless R D P := by
  have hs := summable_pvTerm hR hD h hP
  have hV : ∀ t, fundValue R D t = P t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have e1 := fundValue_succ hR t (hs t) (hs (t + 1))
      have e2 := h t
      have hRt := hR (t + 1)
      rw [ih] at e1
      rw [e1] at e2
      field_simp at e2
      linarith
  intro t
  rw [← hV t]
  exact (hs t).hasSum

end Tirole
