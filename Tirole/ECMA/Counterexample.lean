import Tirole.ECMA.Model
import Tirole.ECMA.Phi
import Tirole.ECMA.ResourceCurse

/-!
# Proposition 1: Counterexample to Tirole (1985), Proposition 1(c)

Pham and Toda (2026), Proposition 1. Log utility (2.5), production `f(k) = A φ(k)` with
`φ(k) = k log(1 + 1/k)` (3.1), and dividends `D_t ≥ D G_d^t` with `0 < G_d < G`.
-/

open Real Filter Topology

namespace Tirole

/-- The economy of Proposition 1. -/
noncomputable def cexEconomy (G β A : ℝ) (D : ℕ → ℝ) : Economy where
  G := G
  U := logUtility β
  f := fun k => A * phi k
  D := D

/-- `k > 0` is a steady state of the economy *without the asset* (the Diamond model):
saving at the steady-state wage and interest rate equals `G k`. -/
def IsDiamondSteadyState (E : Economy) (k : ℝ) : Prop :=
  0 < k ∧ IsOptimalSaving E.U (E.f k - k * deriv E.f k) (deriv E.f k) (E.G * k)

variable {G β A : ℝ} {D : ℕ → ℝ}

lemma cex_deriv {k : ℝ} (hk : 0 < k) : deriv (fun k => A * phi k) k = A * phiDeriv k :=
  ((hasDerivAt_phi hk).const_mul A).deriv

lemma cex_wage {k : ℝ} (hk : 0 < k) :
    A * phi k - k * (A * phiDeriv k) = A * (k / (1 + k)) := by
  rw [← phi_sub_mul_phiDeriv hk]; ring

/-- `log(1 - z) > -z - z²` for `0 < z ≤ 1/2` (Lemma A.1 of the comment). -/
lemma log_one_sub_gt {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1 / 2) : -z - z ^ 2 < log (1 - z) := by
  let h : ℝ → ℝ := fun z => log (1 - z) + z + z ^ 2
  have hd : ∀ x, x < 1 → HasDerivAt h (-1 / (1 - x) + 1 + 2 * x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 := h1.log (by linarith)
    have h3 := (h2.add (hasDerivAt_id x)).add ((hasDerivAt_id x).pow 2)
    convert h3 using 1
    · ext y; simp [h]
    · simp
  have hmono : StrictMonoOn h (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    · intro x hx
      exact (hd x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (by linarith [hx.2])).deriv]
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have : -1 / (1 - x) + 1 + 2 * x = x * (1 - 2 * x) / (1 - x) := by
        field_simp; ring
      rw [this]
      have : 0 < 1 - 2 * x := by linarith [hx.2]
      have := hx.1
      positivity
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hz0.le, hz⟩ hz0
  simp [h] at this
  linarith

/-- **Proposition 1 (i).** The economy without the asset has a unique steady state
`k* = βA/G - 1 > 0`, and the steady-state interest rate satisfies `f'(k*) < G_d`. -/
theorem prop1_i (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) {Gd : ℝ} (hGd : 0 < Gd)
    (hA : max (2 * G / β) ((G / β) ^ 2 / Gd) ≤ A) :
    (∀ k, IsDiamondSteadyState (cexEconomy G β A D) k ↔ k = β * A / G - 1) ∧
      0 < β * A / G - 1 ∧ deriv (fun k => A * phi k) (β * A / G - 1) < Gd := by
  have hA1 : 2 * G / β ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : (G / β) ^ 2 / Gd ≤ A := le_trans (le_max_right _ _) hA
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have h2GA : 2 * G ≤ β * A := by rw [div_le_iff₀ hβ0] at hA1; linarith
  have hk0 : 0 < β * A / G - 1 := by
    rw [sub_pos, one_lt_div hG]; linarith
  refine ⟨fun k => ?_, hk0, ?_⟩
  · constructor
    · rintro ⟨hk, hopt⟩
      change IsOptimalSaving (logUtility β) (A * phi k - k * deriv (fun k => A * phi k) k)
        (deriv (fun k => A * phi k) k) (G * k) at hopt
      rw [cex_deriv hk, cex_wage hk] at hopt
      rw [isOptimalSaving_logUtility_iff hβ0 hβ1 (by positivity)
        (mul_pos hA0 (phiDeriv_pos hk))] at hopt
      field_simp at hopt
      have : G * (1 + k) = β * A := by nlinarith
      field_simp
      linarith
    · intro hk
      have hkpos : 0 < k := hk ▸ hk0
      refine ⟨hkpos, ?_⟩
      change IsOptimalSaving (logUtility β) (A * phi k - k * deriv (fun k => A * phi k) k)
        (deriv (fun k => A * phi k) k) (G * k)
      rw [cex_deriv hkpos, cex_wage hkpos,
        isOptimalSaving_logUtility_iff hβ0 hβ1 (by positivity) (mul_pos hA0 (phiDeriv_pos hkpos))]
      rw [hk]; field_simp; ring
  · -- f'(k*) = A(-log(1 - z) - z) < A z² ≤ G_d with z = G/(βA)
    rw [cex_deriv hk0]
    set z := G / (β * A) with hz
    have hz0 : 0 < z := by positivity
    have hz12 : z ≤ 1 / 2 := by
      rw [hz, div_le_iff₀ (by positivity)]
      linarith
    have hlog : log (1 + 1 / (β * A / G - 1)) = -log (1 - z) := by
      rw [← Real.log_inv]; congr 1
      have : β * A - G ≠ 0 := by
        linarith
      rw [hz]; field_simp; ring
    have hfrac : 1 / (1 + (β * A / G - 1)) = z := by rw [hz]; field_simp; ring
    unfold phiDeriv
    rw [hlog, hfrac]
    have := log_one_sub_gt hz0 hz12
    have h1 : A * (-log (1 - z) - z) < A * z ^ 2 := by
      apply mul_lt_mul_of_pos_left _ hA0; linarith
    have h2 : A * z ^ 2 ≤ Gd := by
      rw [hz]
      have : A * (G / (β * A)) ^ 2 = (G / β) ^ 2 / A := by field_simp
      rw [this, div_le_iff₀ hA0]
      rw [div_le_iff₀ hGd] at hA2
      linarith
    linarith

/-! ## Proposition 1 (ii) -/

section Equilibrium

variable {K₀ : ℝ} (e : Equilibrium (cexEconomy G β A D) K₀)

lemma cex_k_pos (hG : 0 < G) (t : ℕ) : 0 < e.k t := div_pos (e.K_pos t) (pow_pos hG t)

lemma cex_p_nonneg (hG : 0 < G) (t : ℕ) : 0 ≤ e.p t := div_nonneg (e.P_nonneg t) (pow_pos hG t).le

lemma cex_R (hG : 0 < G) (t : ℕ) : e.R t = A * phiDeriv (e.k t) := by
  rw [e.rent t]; exact cex_deriv (cex_k_pos e hG t)

lemma cex_R_pos (hG : 0 < G) (hA : 0 < A) (t : ℕ) : 0 < e.R t := by
  rw [cex_R e hG]; exact mul_pos hA (phiDeriv_pos (cex_k_pos e hG t))

lemma cex_w (hG : 0 < G) (t : ℕ) : e.w t = A * (e.k t / (1 + e.k t)) := by
  rw [e.wage t]
  change A * phi (e.k t) - e.k t * deriv (fun k => A * phi k) (e.k t) = _
  rw [cex_deriv (cex_k_pos e hG t), cex_wage (cex_k_pos e hG t)]

lemma cex_s (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (t : ℕ) :
    e.s t = β * (A * (e.k t / (1 + e.k t))) := by
  have hk := cex_k_pos e hG t
  rw [← cex_w e hG]
  refine (isOptimalSaving_logUtility_iff hβ0 hβ1 ?_ (cex_R_pos e hG hA (t + 1))).1 (e.saving t)
  rw [cex_w e hG]; positivity

/-- Asset market clearing, detrended: `G k_{t+1} + p_t = β w_t`. -/
lemma cex_sysA (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (t : ℕ) :
    G * e.k (t + 1) + e.p t = β * (A * (e.k t / (1 + e.k t))) := by
  rw [← cex_s e hG hβ0 hβ1 hA]
  have hc : G ^ t * e.s t = e.K (t + 1) + e.P t := e.clear t
  have hGt : 0 < G ^ t := pow_pos hG t
  change G * (e.K (t + 1) / G ^ (t + 1)) + e.P t / G ^ t = e.s t
  rw [pow_succ]
  field_simp
  linarith

/-- No-arbitrage, detrended: `p_{t+1} + d_{t+1} = (f'(k_{t+1})/G) p_t`, eq. (3.4b). -/
lemma cex_sysB (hG : 0 < G) (hA : 0 < A) (t : ℕ) :
    e.p (t + 1) + (cexEconomy G β A D).d (t + 1) = A * phiDeriv (e.k (t + 1)) / G * e.p t := by
  have hR := cex_R_pos e hG hA (t + 1)
  have hna : e.P t = (e.P (t + 1) + D (t + 1)) / e.R (t + 1) := e.noArb t
  rw [eq_div_iff hR.ne'] at hna
  rw [← cex_R e hG]
  have hGt : 0 < G ^ t := pow_pos hG t
  change e.P (t + 1) / G ^ (t + 1) + D (t + 1) / G ^ (t + 1) = e.R (t + 1) / G * (e.P t / G ^ t)
  rw [pow_succ]
  field_simp
  linarith

lemma cex_p_le (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (t : ℕ) :
    e.p t ≤ A := by
  have h := cex_sysA e hG hβ0 hβ1 hA t
  have hk := cex_k_pos e hG t
  have hk1 := cex_k_pos e hG (t + 1)
  have h1 : e.k t / (1 + e.k t) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 0 ≤ e.k t / (1 + e.k t) := by positivity
  have h3 : A * (e.k t / (1 + e.k t)) ≤ A := by nlinarith
  have h4 : β * (A * (e.k t / (1 + e.k t))) ≤ A * (e.k t / (1 + e.k t)) := by
    have : 0 ≤ A * (e.k t / (1 + e.k t)) := by positivity
    nlinarith
  nlinarith

/-- If detrended capital tends to zero, interest rates are eventually at least `2G`. -/
lemma cex_R_eventually (hG : 0 < G) (hA : 0 < A) (hk : Tendsto e.k atTop (𝓝 0)) :
    ∃ J, ∀ j ≥ J, 2 * G ≤ e.R j := by
  set δ := exp (-(2 * G / A + 1)) with hδ
  have hδ0 : 0 < δ := exp_pos _
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hk).2 δ hδ0)
  refine ⟨J, fun j hj => ?_⟩
  have hkj := cex_k_pos e hG j
  have hlt := hJ j hj
  rw [cex_R e hG]
  have h1 := log_inv_sub_one_le_phiDeriv hkj
  have h2 : log (1 / δ) ≤ log (1 / e.k j) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hkj hlt.le)
  have h3 : log (1 / δ) = 2 * G / A + 1 := by
    rw [hδ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have h4 : 2 * G / A ≤ phiDeriv (e.k j) := by linarith
  rw [div_le_iff₀ hA] at h4
  linarith

end Equilibrium

/-- Two equilibria with the same initial asset price coincide. -/
lemma cex_eq_of_P0_eq (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) {K₀ : ℝ}
    (e e' : Equilibrium (cexEconomy G β A D) K₀) (h0 : e.P 0 = e'.P 0) : e = e' := by
  have H : ∀ t, e.K t = e'.K t ∧ e.P t = e'.P t := by
    intro t
    induction t with
    | zero => exact ⟨e.K_zero.trans e'.K_zero.symm, h0⟩
    | succ t ih =>
      have hk : e.k t = e'.k t := by
        change e.K t / G ^ t = e'.K t / G ^ t; rw [ih.1]
      have hs : e.s t = e'.s t := by
        rw [cex_s e hG hβ0 hβ1 hA, cex_s e' hG hβ0 hβ1 hA, hk]
      have hK : e.K (t + 1) = e'.K (t + 1) := by
        have c1 : G ^ t * e.s t = e.K (t + 1) + e.P t := e.clear t
        have c2 : G ^ t * e'.s t = e'.K (t + 1) + e'.P t := e'.clear t
        rw [hs, ih.2] at c1; linarith
      have hR : e.R (t + 1) = e'.R (t + 1) := by
        rw [e.rent, e'.rent, hK]
      refine ⟨hK, ?_⟩
      have n1 : e.P t = (e.P (t + 1) + D (t + 1)) / e.R (t + 1) := e.noArb t
      have n2 : e'.P t = (e'.P (t + 1) + D (t + 1)) / e'.R (t + 1) := e'.noArb t
      have hR0 := cex_R_pos e hG hA (t + 1)
      rw [eq_div_iff hR0.ne'] at n1
      rw [← hR, eq_div_iff hR0.ne', ← ih.2] at n2
      linarith
  have hR : ∀ t, e.R t = e'.R t := fun t => by rw [e.rent, e'.rent, (H t).1]
  have hw : ∀ t, e.w t = e'.w t := fun t => by rw [e.wage, e'.wage, (H t).1]
  have hs : ∀ t, e.s t = e'.s t := fun t => by
    rw [cex_s e hG hβ0 hβ1 hA, cex_s e' hG hβ0 hβ1 hA]
    change β * (A * (e.K t / G ^ t / (1 + e.K t / G ^ t))) =
      β * (A * (e'.K t / G ^ t / (1 + e'.K t / G ^ t)))
    rw [(H t).1]
  exact Equilibrium.ext (funext fun t => (H t).2) (funext hR) (funext hw) (funext hs)
    (funext fun t => (H t).1)

/-- If one equilibrium starts with a strictly lower asset price than another, the gap in
detrended prices grows at least at the rate `R'_{t+1}/G` of the higher-price equilibrium. -/
lemma cex_gap (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) {K₀ : ℝ}
    (e e' : Equilibrium (cexEconomy G β A D) K₀) (h0 : e.P 0 < e'.P 0) :
    ∀ t, e'.k t ≤ e.k t ∧ e.p t < e'.p t ∧
      e'.R (t + 1) / G * (e'.p t - e.p t) ≤ e'.p (t + 1) - e.p (t + 1) := by
  have step : ∀ t, e'.k t ≤ e.k t → e.p t < e'.p t →
      e'.k (t + 1) ≤ e.k (t + 1) ∧
        e'.R (t + 1) / G * (e'.p t - e.p t) ≤ e'.p (t + 1) - e.p (t + 1) := by
    intro t hk hp
    have a1 := cex_sysA e hG hβ0 hβ1 hA t
    have a2 := cex_sysA e' hG hβ0 hβ1 hA t
    have hk0 := cex_k_pos e' hG t
    have hω : e'.k t / (1 + e'.k t) ≤ e.k t / (1 + e.k t) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [cex_k_pos e hG t])]; nlinarith
    have hω' : β * (A * (e'.k t / (1 + e'.k t))) ≤ β * (A * (e.k t / (1 + e.k t))) := by
      have := mul_le_mul_of_nonneg_left hω hA.le
      exact mul_le_mul_of_nonneg_left this hβ0.le
    have hk1 : e'.k (t + 1) < e.k (t + 1) := by
      have : G * e'.k (t + 1) < G * e.k (t + 1) := by linarith
      exact lt_of_mul_lt_mul_left this hG.le
    refine ⟨hk1.le, ?_⟩
    have hRle : e.R (t + 1) ≤ e'.R (t + 1) := by
      rw [cex_R e hG, cex_R e' hG]
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact (phiDeriv_strictAntiOn (cex_k_pos e' hG (t + 1)) (cex_k_pos e hG (t + 1)) hk1).le
    have b1 := cex_sysB e hG hA t
    have b2 := cex_sysB e' hG hA t
    rw [← cex_R e hG] at b1
    rw [← cex_R e' hG] at b2
    have hpnn := cex_p_nonneg e hG t
    have : e'.R (t + 1) / G * (e'.p t - e.p t) ≤
        e'.R (t + 1) / G * e'.p t - e.R (t + 1) / G * e.p t := by
      have : e.R (t + 1) / G * e.p t ≤ e'.R (t + 1) / G * e.p t := by
        apply mul_le_mul_of_nonneg_right _ hpnn
        exact div_le_div_of_nonneg_right hRle hG.le
      nlinarith
    linarith
  have main : ∀ t, e'.k t ≤ e.k t ∧ e.p t < e'.p t := by
    intro t
    induction t with
    | zero =>
      refine ⟨le_of_eq ?_, ?_⟩
      · change e'.K 0 / G ^ 0 = e.K 0 / G ^ 0; rw [e.K_zero, e'.K_zero]
      · change e.P 0 / G ^ 0 < e'.P 0 / G ^ 0; simpa using h0
    | succ t ih =>
      obtain ⟨hk, hgap⟩ := step t ih.1 ih.2
      refine ⟨hk, ?_⟩
      have hR := cex_R_pos e' hG hA (t + 1)
      have : 0 < e'.R (t + 1) / G * (e'.p t - e.p t) := by
        have := sub_pos.2 ih.2; positivity
      linarith
  exact fun t => ⟨(main t).1, (main t).2, (step t (main t).1 (main t).2).2⟩

/-- **Proposition 1 (ii).** There exists `κ > 0` such that, if `k₀ < κ`, every equilibrium
is bubbleless and converges to `(0, 0)`, and there is at most one equilibrium.

This is the version for the detrended system of the comment. `prop1_ii_jet` in
`Proposition1.lean` states it for JET equilibria and adds existence. -/
theorem prop1_ii (hG : 0 < G) (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) {Gd D₀ : ℝ}
    (hGd : 0 < Gd) (hGdG : Gd < G) (hD₀ : 0 < D₀) (hD : ∀ t, D₀ * Gd ^ t ≤ D t) :
    ∃ κ > 0, ∀ K₀ : ℝ, K₀ < κ →
      (∀ e : Equilibrium (cexEconomy G β A D) K₀,
        e.IsBubbleless ∧ Tendsto e.k atTop (𝓝 0) ∧ Tendsto e.p atTop (𝓝 0)) ∧
      (∀ e e' : Equilibrium (cexEconomy G β A D) K₀, e = e') := by
  obtain ⟨n, hn1, hcurse⟩ := resource_curse hA hG hGd hGdG hD₀ one_pos
  have hr0 : 0 < Gd / G := div_pos hGd hG
  refine ⟨curseSeq 1 (Gd / G) n, ?_, fun K₀ hK₀ => ?_⟩
  · unfold curseSeq
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  -- every equilibrium converges to (0, 0)
  have conv : ∀ e : Equilibrium (cexEconomy G β A D) K₀,
      Tendsto e.k atTop (𝓝 0) ∧ Tendsto e.p atTop (𝓝 0) := by
    intro e
    have r := hcurse e.k e.p (cexEconomy G β A D).d
      (fun t => by
        change D₀ * (Gd / G) ^ t ≤ D t / G ^ t
        rw [div_pow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hD t) (pow_pos hG t).le)
      (cex_k_pos e hG) (cex_p_nonneg e hG)
      (fun t => by
        rw [cex_sysA e hG hβ0 hβ1 hA t]
        have : 0 ≤ A * (e.k t / (1 + e.k t)) := by
          have := cex_k_pos e hG t; positivity
        nlinarith)
      (cex_sysB e hG hA)
      (by
        change e.K 0 / G ^ 0 ≤ _
        rw [e.K_zero, pow_zero, div_one]; exact hK₀.le)
    exact ⟨r.2.1, r.2.2⟩
  have hDnn : ∀ j, 0 ≤ D j := fun j => le_trans (by positivity) (hD j)
  refine ⟨fun e => ⟨?_, conv e⟩, fun e e' => ?_⟩
  · -- bubbleless
    obtain ⟨J, hJ⟩ := cex_R_eventually e hG hA (conv e).1
    refine isBubbleless_of_bounded (c := 2 * G) (M := A) hG (by linarith) (cex_R_pos e hG hA)
      hDnn e.noArb e.P_nonneg (fun j => ?_) hJ
    have h := cex_p_le e hG hβ0 hβ1 hA j
    change e.P j / G ^ j ≤ A at h
    rwa [div_le_iff₀ (pow_pos hG j)] at h
  · -- uniqueness
    have key : ∀ e e' : Equilibrium (cexEconomy G β A D) K₀, e.P 0 < e'.P 0 → False := by
      intro e e' hlt
      have gap := cex_gap hG hβ0 hβ1 hA e e' hlt
      obtain ⟨J, hJ⟩ := cex_R_eventually e' hG hA (conv e').1
      set Δ : ℕ → ℝ := fun t => e'.p t - e.p t with hΔ
      have hΔpos : ∀ t, 0 < Δ t := fun t => sub_pos.2 (gap t).2.1
      have hgrow : ∀ m, 2 ^ m * Δ J ≤ Δ (J + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := (gap (J + m)).2.2
          have h2 : 2 ≤ e'.R (J + m + 1) / G := by
            rw [le_div_iff₀ hG]; have := hJ (J + m + 1) (by omega); linarith
          have h3 : 2 * Δ (J + m) ≤ Δ (J + m + 1) := by
            have := mul_le_mul_of_nonneg_right h2 (hΔpos (J + m)).le
            simp only [hΔ] at this h1 ⊢; linarith
          rw [pow_succ, show J + (m + 1) = J + m + 1 by ring]
          linarith
      have hbound : ∀ t, Δ t ≤ A := fun t => by
        have := cex_p_le e' hG hβ0 hβ1 hA t
        have := cex_p_nonneg e hG t
        simp only [hΔ]; linarith
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A / Δ J) (by norm_num : (1 : ℝ) < 2)
      have := hgrow m
      have := hbound (J + m)
      rw [div_lt_iff₀ (hΔpos J)] at hm
      linarith
    rcases lt_trichotomy (e.P 0) (e'.P 0) with h | h | h
    · exact (key e e' h).elim
    · exact cex_eq_of_P0_eq hG hβ0 hβ1 hA e e' h
    · exact (key e' e h).elim

end Tirole
