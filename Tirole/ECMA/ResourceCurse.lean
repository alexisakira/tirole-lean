import Tirole.ECMA.Phi

/-!
# Lemma 3.1 (Resource curse)

Pham and Toda (2026), Lemma 3.1. We state it for the detrended system (3.4), which any
equilibrium satisfies for any utility function (because saving is at most the wage):

* (3.4a) `G k_{t+1} + p_t ≤ A k_t / (1 + k_t)`,
* (3.4b) `p_{t+1} + d_{t+1} = (f'(k_{t+1}) / G) p_t` with `f' = A φ'`.

The hypothesis `D_t ≥ D G_d^t` becomes `d_t ≥ D r^t` with `r = G_d / G`.

Our proof differs from the paper's (which bounds an explicit sequence `E_m`), but the
statement is the same.
-/

open Real Filter Topology

namespace Tirole

/-- The sequence `x_t = C r^t / t` of Lemma 3.1. -/
noncomputable def curseSeq (C r : ℝ) (t : ℕ) : ℝ := C * r ^ t / t

/-- Arithmetic step of Lemma 3.1: `2(m+1)/(C r^{m+1}) ≤ exp(L m)`. -/
lemma curse_aux_exp {C r : ℝ} (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 1 ≤ m) :
    2 * ((m : ℝ) + 1) / (C * r ^ (m + 1)) ≤
      exp ((|log (2 / C)| + 1 + 2 * log (1 / r)) * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlr : 0 < log (1 / r) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hr0, hr1⟩)
  have hpos : 0 < 2 * ((m : ℝ) + 1) / (C * r ^ (m + 1)) := by positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.2
  have e : 2 * ((m : ℝ) + 1) / (C * r ^ (m + 1)) =
      (2 / C) * ((m + 1) * (1 / r) ^ (m + 1)) := by
    field_simp
    rw [← mul_pow, mul_one_div_cancel hr0.ne', one_pow]
  rw [e, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have l1 : log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have l2 : log (2 / C) ≤ |log (2 / C)| * m := by
    have h1 := le_abs_self (log (2 / C))
    have h2 := abs_nonneg (log (2 / C))
    have : |log (2 / C)| * 1 ≤ |log (2 / C)| * m := mul_le_mul_of_nonneg_left hm1 h2
    linarith
  have l3 : ((m + 1 : ℕ) : ℝ) * log (1 / r) ≤ 2 * log (1 / r) * m := by
    push_cast
    have := mul_nonneg (sub_nonneg.2 hm1) hlr.le
    linarith
  have eL : (|log (2 / C)| + 1 + 2 * log (1 / r)) * m =
      |log (2 / C)| * m + m + 2 * log (1 / r) * m := by ring
  rw [eL]; linarith

/-- Arithmetic step of Lemma 3.1: from `E < 1 + 1/y` and `E ≥ 2`, get `y < 2/E`. -/
lemma curse_aux_y {y E : ℝ} (hy : 0 < y) (hE : 2 ≤ E) (h : E < 1 + 1 / y) : y < 2 / E := by
  have hE0 : 0 < E := by linarith
  rw [lt_div_iff₀ hE0]
  have h1 : (E - 1) * y < 1 := by
    have : E - 1 < 1 / y := by linarith
    rwa [lt_div_iff₀ hy] at this
  nlinarith

/-- **Lemma 3.1 (Resource curse)**, with an explicit `n`: the conclusion holds for every
`n ≥ 1` with `L ≤ a / r^n`, where `L = |log(2/C)| + 1 + 2 log(1/r)` and
`a = G D r/(A² C)`. -/
theorem resource_curse_of {A G Gd D C : ℝ} (hA : 0 < A) (hG : 0 < G) (hGd : 0 < Gd)
    (hGdG : Gd < G) (hD : 0 < D) (hC : 0 < C) {n : ℕ} (hn1 : 1 ≤ n)
    (haL : |log (2 / C)| + 1 + 2 * log (1 / (Gd / G)) ≤
      G * D * (Gd / G) / (A ^ 2 * C) / (Gd / G) ^ n) :
    ∀ k p d : ℕ → ℝ,
      (∀ t, D * (Gd / G) ^ t ≤ d t) → (∀ t, 0 < k t) → (∀ t, 0 ≤ p t) →
      (∀ t, G * k (t + 1) + p t ≤ A * (k t / (1 + k t))) →
      (∀ t, p (t + 1) + d (t + 1) = A * phiDeriv (k (t + 1)) / G * p t) →
      k 0 ≤ curseSeq C (Gd / G) n →
      (∀ t, k t ≤ curseSeq C (Gd / G) (t + n)) ∧
        Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  set r := Gd / G with hr
  have hr0 : 0 < r := div_pos hGd hG
  have hr1 : r < 1 := (div_lt_one hG).2 hGdG
  have hlr : 0 < log (1 / r) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hr0, hr1⟩)
  set a := G * D * r / (A ^ 2 * C) with ha
  have ha0 : 0 < a := by positivity
  set L := |log (2 / C)| + 1 + 2 * log (1 / r) with hL
  have hL1 : 1 ≤ L := by have := abs_nonneg (log (2 / C)); linarith
  have hL0 : 0 < L := by linarith
  have hrn0 : 0 < r ^ n := pow_pos hr0 n
  intro k p d hd hk hp hka hkb hk0
  -- one step of the induction
  have step : ∀ t, k t ≤ curseSeq C r (t + n) → k (t + 1) ≤ curseSeq C r (t + 1 + n) := by
    intro t ht
    set m : ℕ := t + n with hm
    clear_value m
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := by linarith
    have hy : 0 < k (t + 1) := hk (t + 1)
    have hkb' := hkb t
    set y := k (t + 1) with hydef
    clear_value y
    have hkt := hk t
    -- d_{t+1} ≤ A φ'(y)/G * p_t ≤ A φ'(y)/G * A k_t
    have hφ := phiDeriv_pos hy
    have hpt : p t ≤ A * k t := by
      have h1 := hka t
      have h2 : k t / (1 + k t) ≤ k t := div_le_self hkt.le (by linarith)
      have h3 : 0 ≤ G * k (t + 1) := mul_nonneg hG.le (hk (t + 1)).le
      have h4 := mul_le_mul_of_nonneg_left h2 hA.le
      linarith
    have hd1 : d (t + 1) ≤ A * phiDeriv y / G * (A * k t) := by
      have := hp (t + 1)
      have hc : 0 ≤ A * phiDeriv y / G := div_nonneg (mul_nonneg hA.le hφ.le) hG.le
      have := mul_le_mul_of_nonneg_left hpt hc
      linarith
    have hlog := phiDeriv_lt_log hy
    have hd2 : d (t + 1) < A * log (1 + 1 / y) / G * (A * k t) := by
      calc d (t + 1) ≤ A * phiDeriv y / G * (A * k t) := hd1
        _ < A * log (1 + 1 / y) / G * (A * k t) := by gcongr
    -- X := G d_{t+1} / (A² k_t) < log(1 + 1/y)
    have hX : G * d (t + 1) / (A ^ 2 * k t) < log (1 + 1 / y) := by
      rw [div_lt_iff₀ (by positivity)]
      have : A * log (1 + 1 / y) / G * (A * k t) * G = log (1 + 1 / y) * (A ^ 2 * k t) := by
        field_simp
      nlinarith
    -- X ≥ L m
    have hXL : L * m ≤ G * d (t + 1) / (A ^ 2 * k t) := by
      have hxm : k t ≤ C * r ^ m / m := ht
      have hdt := hd (t + 1)
      have hpos : 0 < C * r ^ m / m := by positivity
      calc L * m ≤ a / r ^ n * m := by gcongr
        _ = G * (D * r ^ (t + 1)) / (A ^ 2 * (C * r ^ m / m)) := by
          rw [ha, hm, pow_add r t n, pow_succ r t]
          field_simp
        _ ≤ G * d (t + 1) / (A ^ 2 * (C * r ^ m / m)) := by gcongr
        _ ≤ G * d (t + 1) / (A ^ 2 * k t) := by
          have : 0 ≤ G * d (t + 1) := by
            have : 0 ≤ D * r ^ (t + 1) := by positivity
            nlinarith
          gcongr
    set Ex := exp (L * m) with hEx
    clear_value Ex
    have hEx2 : 2 ≤ Ex := by
      have h1 : 1 ≤ L * m := by nlinarith
      have h2 := Real.add_one_le_exp (L * m)
      linarith
    have hEy : Ex < 1 + 1 / y := by
      rw [hEx]
      have := lt_of_le_of_lt hXL hX
      have h := Real.exp_lt_exp.2 this
      rwa [Real.exp_log (by have := one_div_pos.2 hy; linarith)] at h
    have hy2 : y < 2 / Ex := curse_aux_y hy hEx2 hEy
    have hbig : 2 * ((m : ℝ) + 1) / (C * r ^ (m + 1)) ≤ Ex := by
      rw [hEx, hL]; exact curse_aux_exp hC hr0 hr1 m (by omega)
    have hEx0 : 0 < Ex := by linarith
    show y ≤ C * r ^ (t + 1 + n) / ((t + 1 + n : ℕ) : ℝ)
    have e1 : t + 1 + n = m + 1 := by omega
    rw [e1]
    push_cast
    have : 2 / Ex ≤ C * r ^ (m + 1) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ hEx0 (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hbig
      linarith
    linarith
  have hall : ∀ t, k t ≤ curseSeq C r (t + n) := by
    intro t
    induction t with
    | zero => simpa using hk0
    | succ t ih => exact step t ih
  refine ⟨hall, ?_, ?_⟩
  · -- k_t → 0
    have hub : ∀ t, k t ≤ C * r ^ n * r ^ t := by
      intro t
      have h := hall t
      unfold curseSeq at h
      have h1 : (1 : ℝ) ≤ ((t + n : ℕ) : ℝ) := by
        have : 1 ≤ t + n := by omega
        exact_mod_cast this
      have : C * r ^ (t + n) / ((t + n : ℕ) : ℝ) ≤ C * r ^ (t + n) :=
        div_le_self (by positivity) h1
      calc k t ≤ C * r ^ (t + n) := h.trans this
        _ = C * r ^ n * r ^ t := by rw [pow_add]; ring
    have hlim : Tendsto (fun t => C * r ^ n * r ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (C * r ^ n)
    exact squeeze_zero (fun t => (hk t).le) hub hlim
      |> fun h => h
  · -- p_t → 0 because p_t ≤ A k_t
    have hkl : Tendsto k atTop (𝓝 0) := by
      have hub : ∀ t, k t ≤ C * r ^ n * r ^ t := by
        intro t
        have h := hall t
        unfold curseSeq at h
        have h1 : (1 : ℝ) ≤ ((t + n : ℕ) : ℝ) := by
          have : 1 ≤ t + n := by omega
          exact_mod_cast this
        have : C * r ^ (t + n) / ((t + n : ℕ) : ℝ) ≤ C * r ^ (t + n) :=
          div_le_self (by positivity) h1
        calc k t ≤ C * r ^ (t + n) := h.trans this
          _ = C * r ^ n * r ^ t := by rw [pow_add]; ring
      have hlim : Tendsto (fun t => C * r ^ n * r ^ t) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (C * r ^ n)
      exact squeeze_zero (fun t => (hk t).le) hub hlim
    have hpk : ∀ t, p t ≤ A * k t := by
      intro t
      have h1 := hka t
      have h2 : k t / (1 + k t) ≤ k t := div_le_self (hk t).le (by linarith [hk t])
      have h3 : 0 ≤ G * k (t + 1) := by have := hk (t + 1); positivity
      nlinarith
    have := hkl.const_mul A
    rw [mul_zero] at this
    exact squeeze_zero hp hpk this

/-- **Lemma 3.1 (Resource curse).** -/
theorem resource_curse {A G Gd D C : ℝ} (hA : 0 < A) (hG : 0 < G) (hGd : 0 < Gd)
    (hGdG : Gd < G) (hD : 0 < D) (hC : 0 < C) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k p d : ℕ → ℝ,
      (∀ t, D * (Gd / G) ^ t ≤ d t) → (∀ t, 0 < k t) → (∀ t, 0 ≤ p t) →
      (∀ t, G * k (t + 1) + p t ≤ A * (k t / (1 + k t))) →
      (∀ t, p (t + 1) + d (t + 1) = A * phiDeriv (k (t + 1)) / G * p t) →
      k 0 ≤ curseSeq C (Gd / G) n →
      (∀ t, k t ≤ curseSeq C (Gd / G) (t + n)) ∧
        Tendsto k atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  set r := Gd / G with hr
  have hr0 : 0 < r := div_pos hGd hG
  have hr1 : r < 1 := (div_lt_one hG).2 hGdG
  set a := G * D * r / (A ^ 2 * C) with ha
  have ha0 : 0 < a := by positivity
  set L := |log (2 / C)| + 1 + 2 * log (1 / r) with hL
  have hL0 : 0 < L := by
    have := abs_nonneg (log (2 / C))
    have : 0 < log (1 / r) :=
      Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hr0, hr1⟩)
    linarith
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (div_pos ha0 hL0) hr1
  have hrn : r ^ (n0 + 1) < a / L := by
    calc r ^ (n0 + 1) = r ^ n0 * r := pow_succ _ _
      _ ≤ r ^ n0 := by have := pow_pos hr0 n0; nlinarith
      _ < a / L := hn0
  have haL : L ≤ a / r ^ (n0 + 1) := by
    have hrn0 := pow_pos hr0 (n0 + 1)
    rw [le_div_iff₀ hrn0]; rw [lt_div_iff₀ hL0] at hrn; linarith
  exact ⟨n0 + 1, by omega, resource_curse_of hA hG hGd hGdG hD hC (by omega) haL⟩

end Tirole
