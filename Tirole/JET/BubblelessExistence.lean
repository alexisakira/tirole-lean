import Tirole.JET.EquilibriumSet
import Tirole.JET.Diamond

/-!
# Existence of a bubbleless equilibrium

JET paper, the theorem on the existence of a bubbleless equilibrium. Let `k*_t` be capital in
the Diamond model (`diamondPath`) and `R*_t = f'(k*_t)`. If
`V*_0 = ∑_{t ≥ 1} D_t / (R*_1 ⋯ R*_t) < ∞`, there is a unique bubbleless equilibrium. If
`G_d < R* = f'(k*)`, the series converges.

The proof follows the paper.
* For each horizon `T`, the truncated economy (asset price `0` at `T`) has an equilibrium
  (`SystemContext.exists_truncPath`, from the truncated-economy lemma). Its price is the
  finite sum `p^T_0 = ∑_{t ≤ T} D_t / (R^T_1 ⋯ R^T_t)`, and `k^T_t ≤ k*_t`, so `R^T_t ≥ R*_t`.
* The truncated paths lie in a compact set, so a subsequence converges date by date. The limit
  is an equilibrium (`isSystemPath_of_tendsto_of_eventually`).
* Splitting the finite sum at a date `M` and bounding the tail by the tail of `V*_0` gives
  `p_0 ≤ V_0 + ∑_{t > M} D_t / (R*_1 ⋯ R*_t)`. Letting `M → ∞`, `p_0 ≤ V_0`, so `p_0 = V_0`.
  No bubble at date 0 means no bubble at any date (`isBubbleless_of_fundValue_zero`).
* Uniqueness is the corollary on the uniqueness of the bubbleless equilibrium.

The condition `G_d < R*` is stated without `limsup` as: `D_t ≤ c^t` for all large `t`, for some
`0 < c < R*`. (`G_d < R*` gives such a `c`, and conversely.) The case `k* = 0`, where
`R* = ∞`, is included.

Main results:
* `SystemContext.exists_unique_bubbleless`: under `V*_0 < ∞`.
* `SystemContext.exists_unique_bubbleless_of_growth`: under `G_d < R*`.
-/

open Set Filter Topology Finset

namespace Tirole.JET

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ} {D : ℕ → ℝ} {K₀ : ℝ}

/-- An equilibrium path of the economy truncated at `T`: the equilibrium system holds for
`t < T`, the price is the present value of dividends up to `T` (so `p_T = 0`), and the
paths satisfy the bounds `k_t ≤ k̄_t`, `p_t ≤ f(k̄_t)`. -/
structure IsTruncPath (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ) (T : ℕ)
    (k p : ℕ → ℝ) : Prop where
  k_zero : k 0 = K₀
  k_pos : ∀ t, 0 < k t
  p_nonneg : ∀ t, 0 ≤ p t
  k_le : ∀ t, k t ≤ capBound F G K₀ t
  p_le : ∀ t, p t ≤ perWorker F (capBound F G K₀ t)
  mem : ∀ t < T, (k t, p t) ∈ gDom F G s
  k_succ : ∀ t < T, k (t + 1) = gFun F G s (k t) (p t)
  p_succ : ∀ t < T, p (t + 1) = perWorker' F (k (t + 1)) * p t / G - D (t + 1) / G ^ (t + 1)
  p_zero : p 0 = pvSum (pathR F k) D 0 T

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-- In the stationary economy, the bound `K̄_t` in levels is `G^t k̄_t`. -/
lemma Kbar_div (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) (t : ℕ) :
    (Economy.stationary U F G D).Kbar K₀ t / G ^ t = capBound F G K₀ t := by
  have hE := Economy.stationary_standing (D := D) hc.hG hc.utility hc.tech.neo hD
  induction t with
  | zero => simp [Economy.Kbar, capBound]
  | succ t ih =>
    have hpos := Kbar_pos hE hK₀ t
    have hGt := pow_pos hc.hG t
    show (Economy.stationary U F G D).F t ((Economy.stationary U F G D).Kbar K₀ t)
      ((Economy.stationary U F G D).N t) / G ^ (t + 1) = perWorker F (capBound F G K₀ t) / G
    change F ((Economy.stationary U F G D).Kbar K₀ t) (G ^ t) / G ^ (t + 1) = _
    rw [hc.tech.neo.eq_mul_perWorker hpos.le hGt, ih, pow_succ]
    field_simp

/-- **Truncated economy.** For each horizon `T`, there is a truncated equilibrium path. -/
theorem exists_truncPath (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) (T : ℕ) :
    ∃ k p, IsTruncPath F G s D K₀ T k p := by
  have hG := hc.hG
  have hF := hc.tech.neo
  set E := Economy.stationary U F G D with hE_def
  have hE : E.Standing := Economy.stationary_standing hc.hG hc.utility hF hD
  have hsv : ∀ t, IsSavingFunction (E.U t) ((fun _ => s) t) := fun _ => hc.saving
  have hIn : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop := fun t =>
    hc.stationary_inada (t + 1)
  obtain ⟨K, hK0, hKpos, hKle, -, hres⟩ := truncated_exists hE hsv hIn hK₀ boxZeroTheorem T
  have hGt : ∀ t, 0 < G ^ t := fun t => pow_pos hG t
  have hrent : ∀ t, E.rent t (K t) = perWorker' F (K t / G ^ t) := fun t =>
    hF.partialK_eq_perWorker' (hKpos t) (hGt t)
  have hwage : ∀ t, E.wage t (K t) = wageFn F (K t / G ^ t) := fun t =>
    hF.partialL_eq_wageFn (hKpos t) (hGt t)
  have hkpos : ∀ t, 0 < K t / G ^ t := fun t => div_pos (hKpos t) (hGt t)
  have hcb : ∀ t, K t / G ^ t ≤ capBound F G K₀ t := fun t => by
    rw [← hc.Kbar_div hD hK₀ t]
    exact div_le_div_of_nonneg_right (hKle t) (hGt t).le
  have hP0 : ∀ t, T ≤ t → truncPrice E T K t = 0 := fun t ht => by
    simp [truncPrice, show T - t = 0 by omega, pvSum]
  -- saving-market clearing, detrended
  have hclear : ∀ t < T, s (wageFn F (K t / G ^ t)) (perWorker' F (K (t + 1) / G ^ (t + 1))) =
      G * (K (t + 1) / G ^ (t + 1)) + truncPrice E T K t / G ^ t := by
    intro t ht
    have h1 := hres t ht
    have hN : E.N t = G ^ t := rfl
    simp only [resid] at h1
    rw [hwage t, hrent (t + 1), hN] at h1
    have e1 : G * (K (t + 1) / G ^ (t + 1)) = K (t + 1) / G ^ t := by
      rw [pow_succ]; field_simp
    rw [e1, ← add_div,
      show K (t + 1) + truncPrice E T K t =
        G ^ t * s (wageFn F (K t / G ^ t)) (perWorker' F (K (t + 1) / G ^ (t + 1))) by linarith,
      mul_div_cancel_left₀ _ (hGt t).ne']
  have hsys : ∀ t < T, (K t / G ^ t, truncPrice E T K t / G ^ t) ∈ gDom F G s ∧
      K (t + 1) / G ^ (t + 1) = gFun F G s (K t / G ^ t) (truncPrice E T K t / G ^ t) := by
    intro t ht
    refine hc.eq_g (hkpos t) (div_nonneg (truncPrice_nonneg hE hKpos t) (hGt t).le)
      (hkpos (t + 1)) ?_
    simp only [gResid]
    linarith [hclear t ht]
  refine ⟨fun t => K t / G ^ t, fun t => truncPrice E T K t / G ^ t,
    ⟨by simp [hK0], hkpos, fun t => div_nonneg (truncPrice_nonneg hE hKpos t) (hGt t).le,
      hcb, fun t => ?_, fun t ht => (hsys t ht).1, fun t ht => (hsys t ht).2,
      fun t ht => ?_, ?_⟩⟩
  · -- `p_t ≤ f(k̄_t)`
    have hcb0 : 0 ≤ capBound F G K₀ t := (hkpos t).le.trans (hcb t)
    rcases lt_or_ge t T with ht | ht
    · have h1 := hclear t ht
      have h2 := hc.s_lt (hF.wageFn_pos (hkpos t)) (hF.perWorker'_pos (hkpos (t + 1)))
      have h3 := hF.wageFn_le (hkpos t)
      have h4 : perWorker F (K t / G ^ t) ≤ perWorker F (capBound F G K₀ t) :=
        hF.mono_K one_pos (hkpos t).le (hcb t)
      have h5 : 0 ≤ G * (K (t + 1) / G ^ (t + 1)) := (mul_pos hG (hkpos (t + 1))).le
      linarith
    · simp only [hP0 t ht, zero_div]
      exact hF.nonneg _ _ hcb0 zero_le_one
  · -- the price recursion
    have h1 := truncPrice_noArb hE hKpos ht
    rw [hrent] at h1
    have hD' : E.D (t + 1) = D (t + 1) := rfl
    rw [hD'] at h1
    rw [eq_sub_iff_add_eq, ← add_div, ← h1, pow_succ]
    field_simp
  · -- the price at date 0 is the present value up to `T`
    simp only [pow_zero, div_one, truncPrice, Nat.sub_zero]
    congr 1
    funext n
    rw [hrent n]
    rfl

/-- Truncated capital is below Diamond capital: `k^T_t ≤ k*_t` for `t ≤ T`. -/
lemma truncPath_k_le_diamondPath {T : ℕ} {k p : ℕ → ℝ} (h : IsTruncPath F G s D K₀ T k p) :
    ∀ t ≤ T, k t ≤ diamondPath F G s K₀ t := by
  intro t
  induction t with
  | zero => intro _; simp [diamondPath, h.k_zero]
  | succ t ih =>
    intro ht
    rw [h.k_succ t (by omega)]
    exact hc.g_le_of_le (h.mem t (by omega)) (ih (by omega)) le_rfl (h.p_nonneg t)

end SystemContext

/-- Higher interest rates give lower discounted dividends: if `R_i ≤ R'_i` for
`1 ≤ i ≤ j + 1`, then `pvTerm R' D 0 j ≤ pvTerm R D 0 j`. -/
lemma pvTerm_le_of_le {R R' : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j) {j : ℕ}
    (h : ∀ i < j + 1, R (i + 1) ≤ R' (i + 1)) : pvTerm R' D 0 j ≤ pvTerm R D 0 j := by
  apply div_le_div_of_nonneg_left (hD _) (disc_pos hR _ _)
  unfold disc
  exact prod_le_prod₀ (fun i _ => (hR _).le) fun i hi => by
    simpa using h i (mem_range.1 hi)

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-- **Existence of a bubbleless equilibrium.** If `V*_0 < ∞`, there exists an equilibrium that
is bubbleless. -/
theorem exists_bubbleless (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hV : Summable (pvTerm (pathR F (diamondPath F G s K₀)) D 0)) :
    ∃ k p, IsSystemPath F G s D K₀ k p ∧ IsBubbleless (pathR F k) D (pathP G p) := by
  set kst := diamondPath F G s K₀ with hkst
  set Rst := pathR F kst
  have hRst : ∀ j, 0 < Rst j := fun j => hc.tech.neo.perWorker'_pos (hc.diamondPath_pos hK₀ j)
  choose kT pT hT using fun T => hc.exists_truncPath (D := D) hD hK₀ T
  -- compactness: a subsequence converges date by date
  set C : Set (ℕ → ℝ × ℝ) :=
    univ.pi fun t => Icc 0 (capBound F G K₀ t) ×ˢ Icc 0 (perWorker F (capBound F G K₀ t))
  have hC : IsCompact C := isCompact_univ_pi fun t => isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ T, (fun t => (kT T t, pT T t)) ∈ C := fun T t _ =>
    ⟨⟨((hT T).k_pos t).le, (hT T).k_le t⟩, ⟨(hT T).p_nonneg t, (hT T).p_le t⟩⟩
  obtain ⟨z, -, φ, hφ, hlim⟩ := hC.tendsto_subseq hmem
  have hz : ∀ t, Tendsto (fun n => (kT (φ n) t, pT (φ n) t)) atTop (𝓝 (z t)) := fun t =>
    tendsto_pi_nhds.1 hlim t
  have hk : ∀ t, Tendsto (fun n => kT (φ n) t) atTop (𝓝 (z t).1) := fun t =>
    (continuous_fst.tendsto _).comp (hz t)
  have hp : ∀ t, Tendsto (fun n => pT (φ n) t) atTop (𝓝 (z t).2) := fun t =>
    (continuous_snd.tendsto _).comp (hz t)
  have hev : ∀ t, ∀ᶠ n in atTop, t < φ n := fun t =>
    eventually_atTop.2 ⟨t + 1, fun n hn => by have := hφ.id_le n; simp only [id] at this; omega⟩
  have hpath : IsSystemPath F G s D K₀ (fun t => (z t).1) (fun t => (z t).2) :=
    isSystemPath_of_tendsto_of_eventually hc hK₀ (fun n => (hT (φ n)).k_zero)
      (fun n => (hT (φ n)).k_pos) (fun n => (hT (φ n)).p_nonneg) (fun n => (hT (φ n)).k_le)
      (fun n => (hT (φ n)).p_le)
      (fun t => (hev t).mono fun n hn =>
        ⟨(hT (φ n)).mem t hn, (hT (φ n)).k_succ t hn, (hT (φ n)).p_succ t hn⟩) hk hp
  set kl := fun t => (z t).1 with hkl
  set pl := fun t => (z t).2 with hpl
  refine ⟨kl, pl, hpath, ?_⟩
  have hR := IsSystemPath.pathR_pos hc hpath
  have hna := IsSystemPath.noArbitrage hc hpath
  have hPnn := IsSystemPath.pathP_nonneg hc hpath
  refine isBubbleless_of_fundValue_zero hR hD hna hPnn
    (le_antisymm (fundValue_le hR hD hna hPnn 0) ?_)
  -- remains: `p_0 ≤ V_0`
  show pathP G pl 0 ≤ fundValue (pathR F kl) D 0
  simp only [pathP, pow_zero, one_mul]
  have hsumV := summable_pvTerm hR hD hna hPnn 0
  -- discounted dividends converge term by term
  have hterm : ∀ j, Tendsto (fun n => pvTerm (pathR F (kT (φ n))) D 0 j) atTop
      (𝓝 (pvTerm (pathR F kl) D 0 j)) := by
    intro j
    refine tendsto_const_nhds.div (tendsto_finsetProd _ fun i _ => ?_) (disc_pos hR 0 (j + 1)).ne'
    exact (hc.perWorker'_continuousOn.continuousAt
      (Ioi_mem_nhds (hpath.k_pos _))).tendsto.comp (hk _)
  -- the tail of `V*_0`
  set tail : ℕ → ℝ := fun M => ∑' j, pvTerm Rst D 0 (j + M)
  have hbound : ∀ M, pl 0 ≤ fundValue (pathR F kl) D 0 + tail M := by
    intro M
    have key : ∀ T, M ≤ T →
        pT T 0 ≤ ∑ j ∈ range M, pvTerm (pathR F (kT T)) D 0 j + tail M := by
      intro T hMT
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hMT
      rw [(hT _).p_zero, pvSum, sum_range_add]
      refine add_le_add le_rfl ?_
      have hRT : ∀ j, 0 < pathR F (kT (M + m)) j := fun j =>
        hc.tech.neo.perWorker'_pos ((hT _).k_pos j)
      calc ∑ x ∈ range m, pvTerm (pathR F (kT (M + m))) D 0 (M + x)
          ≤ ∑ x ∈ range m, pvTerm Rst D 0 (x + M) := by
            apply sum_le_sum
            intro x hx
            rw [add_comm x M]
            refine pvTerm_le_of_le hRst hD fun i hi => ?_
            have hle := (hc.truncPath_k_le_diamondPath (hT (M + m))) (i + 1)
              (by have := mem_range.1 hx; omega)
            exact hc.tech.strictAnti.antitoneOn ((hT _).k_pos _)
              (hc.diamondPath_pos hK₀ _) hle
        _ ≤ tail M :=
            ((summable_nat_add_iff M).2 hV).sum_le_tsum _
              (fun x _ => pvTerm_nonneg hRst hD _ _)
    have h1 : Tendsto (fun n => ∑ j ∈ range M, pvTerm (pathR F (kT (φ n))) D 0 j + tail M)
        atTop (𝓝 (∑ j ∈ range M, pvTerm (pathR F kl) D 0 j + tail M)) :=
      (tendsto_finsetSum _ fun j _ => hterm j).add_const _
    have h2 := le_of_tendsto_of_tendsto (hp 0) h1
      ((hev M).mono fun n hn => key (φ n) hn.le)
    have h3 : ∑ j ∈ range M, pvTerm (pathR F kl) D 0 j ≤ fundValue (pathR F kl) D 0 :=
      hsumV.sum_le_tsum _ (fun j _ => pvTerm_nonneg hR hD _ _)
    show pl 0 ≤ _
    linarith
  have htail : Tendsto (fun M => fundValue (pathR F kl) D 0 + tail M) atTop
      (𝓝 (fundValue (pathR F kl) D 0 + 0)) :=
    tendsto_const_nhds.add (tendsto_sum_nat_add (pvTerm Rst D 0))
  rw [add_zero] at htail
  exact ge_of_tendsto' htail hbound

/-- **Existence and uniqueness of the bubbleless equilibrium.** If
`V*_0 = ∑_{t ≥ 1} D_t / (R*_1 ⋯ R*_t) < ∞`, there exists a unique bubbleless equilibrium,
and its price is `min 𝒫₀`. -/
theorem exists_unique_bubbleless (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀)
    (hV : Summable (pvTerm (pathR F (diamondPath F G s K₀)) D 0)) :
    ∃ k p, IsSystemPath F G s D K₀ k p ∧ IsBubbleless (pathR F k) D (pathP G p) ∧
      IsLeast (equilibriumSet F G s D K₀) (p 0) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → IsBubbleless (pathR F k') D (pathP G p') →
        k' = k ∧ p' = p := by
  obtain ⟨k, p, h, hb⟩ := hc.exists_bubbleless hD hK₀ hV
  exact ⟨k, p, h, hb, IsSystemPath.bubbleless_unique hc hD h hb⟩

end SystemContext

/-- Geometric bound: if `D_j ≤ c^j` and `R_j ≥ c₁ > c > 0` for `j ≥ J`, then
`∑_j D_{j+1} / (R_1 ⋯ R_{j+1}) < ∞`. -/
lemma summable_pvTerm_of_growth {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hD : ∀ j, 0 ≤ D j)
    {c c₁ : ℝ} (hc0 : 0 < c) (hcc : c < c₁) {J : ℕ} (hJ : ∀ j ≥ J, D j ≤ c ^ j ∧ c₁ ≤ R j) :
    Summable (pvTerm R D 0) := by
  have hc1 : 0 < c₁ := hc0.trans hcc
  have hdJ := disc_pos hR 0 J
  have hdisc : ∀ n, disc R 0 J * c₁ ^ n ≤ disc R 0 (J + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, disc_succ, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (by simpa using (hJ (J + n + 1) (by omega)).2) hc1.le
        (disc_pos hR 0 _).le
  set r := c / c₁
  have hr0 : 0 ≤ r := div_nonneg hc0.le hc1.le
  have hr1 : r < 1 := (div_lt_one hc1).2 hcc
  set A := c ^ J / disc R 0 J
  have hbound : ∀ m, pvTerm R D 0 (m + J) ≤ A * r * r ^ m := by
    intro m
    simp only [pvTerm]
    rw [show 0 + (m + J) + 1 = J + (m + 1) by ring, show m + J + 1 = J + (m + 1) by ring]
    have hpos : 0 < disc R 0 J * c₁ ^ (m + 1) := mul_pos hdJ (pow_pos hc1 _)
    calc D (J + (m + 1)) / disc R 0 (J + (m + 1))
        ≤ c ^ (J + (m + 1)) / disc R 0 (J + (m + 1)) :=
          div_le_div_of_nonneg_right (hJ _ (by omega)).1 (disc_pos hR _ _).le
      _ ≤ c ^ (J + (m + 1)) / (disc R 0 J * c₁ ^ (m + 1)) :=
          div_le_div_of_nonneg_left (pow_pos hc0 _).le hpos (hdisc (m + 1))
      _ = A * r * r ^ m := by
          simp only [A, r]
          rw [pow_add, div_pow]
          field_simp
          ring
  refine (summable_nat_add_iff J).1 ?_
  exact Summable.of_nonneg_of_le (fun m => pvTerm_nonneg hR hD _ _) hbound
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (A * r))

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-- **The growth condition `G_d < R*` gives `V*_0 < ∞`.** Here `k*_t → k*`, and the condition
is: `D_t ≤ c^t` for all large `t`, with `0 < c` and either `k* = 0` (so `R* = ∞`) or
`c < f'(k*)`. -/
theorem summable_diamond_of_growth (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) {kst c : ℝ}
    (hlim : Tendsto (diamondPath F G s K₀) atTop (𝓝 kst)) (hc0 : 0 < c)
    (hDc : ∀ᶠ t in atTop, D t ≤ c ^ t)
    (hRst : kst = 0 ∨ (0 < kst ∧ c < perWorker' F kst)) :
    Summable (pvTerm (pathR F (diamondPath F G s K₀)) D 0) := by
  have hRpos : ∀ j, 0 < pathR F (diamondPath F G s K₀) j := fun j =>
    hc.tech.neo.perWorker'_pos (hc.diamondPath_pos hK₀ j)
  obtain ⟨c₁, hcc, hev⟩ : ∃ c₁, c < c₁ ∧
      ∀ᶠ t in atTop, c₁ ≤ pathR F (diamondPath F G s K₀) t := by
    rcases hRst with h0 | ⟨hpos, hlt⟩
    · have h1 : Tendsto (diamondPath F G s K₀) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hlim,
          Eventually.of_forall fun t => hc.diamondPath_pos hK₀ t⟩
      exact ⟨c + 1, by linarith,
        (hc.tech.inada.comp h1).eventually (eventually_ge_atTop (c + 1))⟩
    · have h1 : Tendsto (fun t => perWorker' F (diamondPath F G s K₀ t)) atTop
          (𝓝 (perWorker' F kst)) :=
        (hc.perWorker'_continuousOn.continuousAt (Ioi_mem_nhds hpos)).tendsto.comp hlim
      refine ⟨(c + perWorker' F kst) / 2, by linarith, ?_⟩
      exact (h1.eventually (lt_mem_nhds (by linarith))).mono fun t ht => ht.le
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hDc.and hev)
  exact summable_pvTerm_of_growth hRpos hD hc0 hcc hJ

/-- **Existence and uniqueness of the bubbleless equilibrium under `G_d < R*`.** -/
theorem exists_unique_bubbleless_of_growth (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) {kst c : ℝ}
    (hlim : Tendsto (diamondPath F G s K₀) atTop (𝓝 kst)) (hc0 : 0 < c)
    (hDc : ∀ᶠ t in atTop, D t ≤ c ^ t)
    (hRst : kst = 0 ∨ (0 < kst ∧ c < perWorker' F kst)) :
    ∃ k p, IsSystemPath F G s D K₀ k p ∧ IsBubbleless (pathR F k) D (pathP G p) ∧
      IsLeast (equilibriumSet F G s D K₀) (p 0) ∧
      ∀ k' p', IsSystemPath F G s D K₀ k' p' → IsBubbleless (pathR F k') D (pathP G p') →
        k' = k ∧ p' = p :=
  hc.exists_unique_bubbleless hD hK₀ (hc.summable_diamond_of_growth hD hK₀ hlim hc0 hDc hRst)

end SystemContext

end Tirole.JET
