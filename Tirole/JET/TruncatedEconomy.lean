import Tirole.JET.Production
import Tirole.JET.Saving
import Tirole.Common.Bubble
import Tirole.Common.FixedPoint

/-!
# Truncated economy and existence of equilibrium

JET paper, appendix: equilibrium of the truncated economy, then existence of equilibrium
by letting the horizon go to infinity.

Hypotheses of the existence result:
* the standing assumptions of the model section (`Economy.Standing`);
* for each `t`, the saving problem has a unique solution `s_t(w, R) ∈ (0, w)` for all
  `w, R > 0`;
* the Inada condition `lim_{K ↓ 0} F_{t,K}(K, N_t) = ∞` for all `t ≥ 1`.

The step of the truncated-economy lemma that uses Brouwer's theorem is taken as the input
`BoxZeroTheorem` (see `Tirole/Common/FixedPoint.lean`).
-/

open Set Filter Topology

namespace Tirole.JET

variable {E : Economy}

/-- Capital rent as a function of capital: `R_t(K) = F_{t,K}(K, N_t)`. -/
noncomputable def Economy.rent (E : Economy) (t : ℕ) (K : ℝ) : ℝ := partialK (E.F t) K (E.N t)

/-- Wage as a function of capital: `w_t(K) = F_{t,L}(K, N_t)`. -/
noncomputable def Economy.wage (E : Economy) (t : ℕ) (K : ℝ) : ℝ := partialL (E.F t) K (E.N t)

/-- Upper bounds on capital: `K̄_0 = K₀` and `K̄_{t+1} = F_t(K̄_t, N_t)`. -/
noncomputable def Economy.Kbar (E : Economy) (K₀ : ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => E.F t (E.Kbar K₀ t) (E.N t)

section Basic

variable (hE : E.Standing)
include hE

lemma rent_pos {t : ℕ} {K : ℝ} (hK : 0 < K) : 0 < E.rent t K :=
  (hE.production t).partialK_pos K _ hK (hE.N_pos t)

lemma wage_pos {t : ℕ} {K : ℝ} (hK : 0 < K) : 0 < E.wage t K :=
  (hE.production t).partialL_pos K _ hK (hE.N_pos t)

lemma euler {t : ℕ} {K : ℝ} (hK : 0 < K) :
    E.F t K (E.N t) = E.rent t K * K + E.wage t K * E.N t :=
  (hE.production t).euler hK (hE.N_pos t)

lemma wage_mul_le {t : ℕ} {K : ℝ} (hK : 0 < K) : E.N t * E.wage t K ≤ E.F t K (E.N t) := by
  rw [euler hE hK]; have := rent_pos hE (t := t) hK; nlinarith

lemma rent_mul_le {t : ℕ} {K : ℝ} (hK : 0 < K) : E.rent t K * K ≤ E.F t K (E.N t) := by
  rw [euler hE hK]; have := wage_pos hE (t := t) hK; have := hE.N_pos t; nlinarith

lemma output_pos {t : ℕ} {K : ℝ} (hK : 0 < K) : 0 < E.F t K (E.N t) := by
  rw [euler hE hK]; have := wage_pos hE (t := t) hK; have := rent_pos hE (t := t) hK
  have := hE.N_pos t; positivity

lemma rent_anti {t : ℕ} {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h₁₂ : K₁ ≤ K₂) :
    E.rent t K₂ ≤ E.rent t K₁ :=
  (hE.production t).partialK_antitone (hE.N_pos t) h₁ h₁₂

lemma output_mono {t : ℕ} {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₁₂ : K₁ ≤ K₂) :
    E.F t K₁ (E.N t) ≤ E.F t K₂ (E.N t) :=
  (hE.production t).mono_K (hE.N_pos t) h₁ h₁₂

lemma continuousOn_rent (t : ℕ) : ContinuousOn (E.rent t) (Ioi 0) :=
  (hE.production t).continuousOn_partialK (hE.N_pos t)

lemma continuousOn_wage (t : ℕ) : ContinuousOn (E.wage t) (Ioi 0) :=
  (hE.production t).continuousOn_partialL (hE.N_pos t)

lemma Kbar_pos {K₀ : ℝ} (hK₀ : 0 < K₀) : ∀ t, 0 < E.Kbar K₀ t
  | 0 => hK₀
  | t + 1 => output_pos hE (Kbar_pos hK₀ t)

/-- The key estimate behind the lower bounds on capital (proofs of the truncated-economy lemma and
the existence result). For any bound `B` and wage interval coming from capital in `[l, u]`,
old-age consumption exceeds `B` once next-period capital is small enough. -/
lemma exists_low {sv : ℕ → ℝ → ℝ → ℝ} (hsv : ∀ t, IsSavingFunction (E.U t) (sv t))
    (hInada : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop)
    (t : ℕ) {l u : ℝ} (hl : 0 < l) (B : ℝ) :
    ∃ l' > 0, ∀ K' ∈ Ioc 0 l', ∀ K ∈ Icc l u,
      B < E.N t * (E.rent (t + 1) K' * sv t (E.wage t K) (E.rent (t + 1) K')) := by
  have hN := hE.N_pos t
  rcases lt_or_ge u l with hul | hlu
  · exact ⟨1, one_pos, fun K' _ K hK => absurd (hK.1.trans hK.2) (not_le.2 hul)⟩
  have hsub : Icc l u ⊆ Ioi 0 := fun K hK => lt_of_lt_of_le hl hK.1
  have hcw := (continuousOn_wage hE t).mono hsub
  obtain ⟨k₁, hk₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlu) hcw
  obtain ⟨k₂, hk₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlu) hcw
  have ha : 0 < E.wage t k₁ := wage_pos hE (hsub hk₁)
  obtain ⟨Rbar, -, hRbar⟩ := (hsv t).uniform_tendsto (hE.utility t) ha (b := E.wage t k₂)
    (B / E.N t + 1)
  have hev : ∀ᶠ K in 𝓝[>] (0 : ℝ), Rbar ≤ E.rent (t + 1) K :=
    (hInada t).eventually (eventually_ge_atTop Rbar)
  obtain ⟨u', hu', hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u' / 2, by linarith [hu'.out], fun K' hK' K hK => ?_⟩
  have hK'mem : K' ∈ Ioo 0 u' := ⟨hK'.1, by linarith [hK'.2, hu'.out]⟩
  have hw : E.wage t K ∈ Icc (E.wage t k₁) (E.wage t k₂) := ⟨hmin hK, hmax hK⟩
  have h := hRbar _ (hsub' hK'mem) _ hw
  have : B / E.N t * E.N t = B := by field_simp
  nlinarith

end Basic

/-! ## Truncated economy -/

/-- The asset price at `t` when the economy ends at `T` with terminal price `P_T = 0`,
along the capital path `K`: `P_t = ∑_{j=t+1}^{T} D_j / (R_{t+1} ⋯ R_j)`. -/
noncomputable def truncPrice (E : Economy) (T : ℕ) (K : ℕ → ℝ) (t : ℕ) : ℝ :=
  pvSum (fun n => E.rent n (K n)) E.D t (T - t)

/-- The saving-market residual `K_{t+1} + P_t - N_t s_t(w_t, R_{t+1})`, which is `-z_t` in the
proof of Lemma A.2 of the JET paper. -/
noncomputable def resid (E : Economy) (sv : ℕ → ℝ → ℝ → ℝ) (T : ℕ) (K : ℕ → ℝ) (t : ℕ) : ℝ :=
  K (t + 1) + truncPrice E T K t - E.N t * sv t (E.wage t (K t)) (E.rent (t + 1) (K (t + 1)))

section Truncated

variable (hE : E.Standing) {sv : ℕ → ℝ → ℝ → ℝ} (hsv : ∀ t, IsSavingFunction (E.U t) (sv t))
  (hInada : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop) {K₀ : ℝ} (hK₀ : 0 < K₀)

include hE in
lemma truncPrice_nonneg {T : ℕ} {K : ℕ → ℝ} (hK : ∀ n, 0 < K n) (t : ℕ) :
    0 ≤ truncPrice E T K t :=
  pvSum_nonneg (fun n => rent_pos hE (hK n)) hE.D_nonneg _ _

include hE in
/-- No-arbitrage in the truncated economy: `R_{t+1} P_t = P_{t+1} + D_{t+1}` for `t < T`. -/
lemma truncPrice_noArb {T : ℕ} {K : ℕ → ℝ} (hK : ∀ n, 0 < K n) {t : ℕ} (ht : t < T) :
    E.rent (t + 1) (K (t + 1)) * truncPrice E T K t = truncPrice E T K (t + 1) + E.D (t + 1) := by
  have hR := rent_pos hE (t := t + 1) (hK (t + 1))
  unfold truncPrice
  rw [show T - t = (T - (t + 1)) + 1 by omega,
    pvSum_succ (fun n => rent_pos hE (hK n))]
  field_simp

include hE in
/-- Higher capital gives a higher truncated price (lower interest rates). -/
lemma truncPrice_le {T : ℕ} {K K' : ℕ → ℝ} (hK : ∀ n, 0 < K n) (hKK' : ∀ n, K n ≤ K' n) (t : ℕ) :
    truncPrice E T K t ≤ truncPrice E T K' t := by
  apply pvSum_anti (fun n => rent_pos hE (lt_of_lt_of_le (hK n) (hKK' n)))
    (fun n => rent_anti hE (hK n) (hKK' n)) hE.D_nonneg

/-- The bound `B_t` used to choose the lower face of the box in the truncated-economy lemma. -/
noncomputable def truncBound (E : Economy) (K₀ : ℝ) (T t : ℕ) : ℝ :=
  E.Kbar K₀ (t + 2) + truncPrice E T (E.Kbar K₀) (t + 1) + E.D (t + 1)

/-- One step of the construction of lower bounds on capital, for a family of bounds `B`. -/
noncomputable def nextLow (B : ℕ → ℝ) (t : ℕ) (l : ℝ) : ℝ :=
  if h : 0 < l then
    min (Classical.choose (exists_low hE hsv hInada t h (u := E.Kbar K₀ t) (B t)))
      (E.Kbar K₀ (t + 1) / 2)
  else 1

/-- Lower bounds on capital: `K̲_0 = K₀`, then `K̲_{t+1}` small enough that old-age
consumption exceeds `B_t` whenever `K_{t+1} ≤ K̲_{t+1}` and `K_t ∈ [K̲_t, K̄_t]`. -/
noncomputable def lowSeq (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => nextLow hE hsv hInada (K₀ := K₀) B t (lowSeq B t)

include hK₀ in
lemma lowSeq_pos (B : ℕ → ℝ) : ∀ t, 0 < lowSeq hE hsv hInada (K₀ := K₀) B t
  | 0 => hK₀
  | t + 1 => by
    have ih := lowSeq_pos B t
    simp only [lowSeq, nextLow, dite_eq_left ih]
    have h1 := (Classical.choose_spec
      (exists_low hE hsv hInada t ih (u := E.Kbar K₀ t) (B t))).1
    have h2 := Kbar_pos hE hK₀ (t + 1)
    exact lt_min h1 (by linarith)

include hK₀ in
lemma lowSeq_lt (B : ℕ → ℝ) (t : ℕ) :
    lowSeq hE hsv hInada (K₀ := K₀) B (t + 1) < E.Kbar K₀ (t + 1) := by
  have ih := lowSeq_pos hE hsv hInada hK₀ B t
  simp only [lowSeq, nextLow, dite_eq_left ih]
  have h2 := Kbar_pos hE hK₀ (t + 1)
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

include hK₀ in
lemma lowSeq_le (B : ℕ → ℝ) : ∀ t, lowSeq hE hsv hInada (K₀ := K₀) B t ≤ E.Kbar K₀ t
  | 0 => le_rfl
  | t + 1 => (lowSeq_lt hE hsv hInada hK₀ B t).le

include hK₀ in
lemma lowSeq_spec (B : ℕ → ℝ) (t : ℕ) :
    ∀ K' ∈ Ioc 0 (lowSeq hE hsv hInada (K₀ := K₀) B (t + 1)),
    ∀ K ∈ Icc (lowSeq hE hsv hInada (K₀ := K₀) B t) (E.Kbar K₀ t),
      B t < E.N t * (E.rent (t + 1) K' * sv t (E.wage t K) (E.rent (t + 1) K')) := by
  intro K' hK' K hK
  have ih := lowSeq_pos hE hsv hInada hK₀ B t
  have hspec := (Classical.choose_spec
      (exists_low hE hsv hInada t ih (u := E.Kbar K₀ t) (B t))).2
  apply hspec _ ⟨hK'.1, ?_⟩ K hK
  have := hK'.2
  simp only [lowSeq, nextLow, dite_eq_left ih] at this
  exact this.trans (min_le_left _ _)

end Truncated

/-- The capital path built from box coordinates `v_j = K_{j+1}` (`j < T`); after `T` we
fill in the upper bounds. -/
noncomputable def pathOf (E : Economy) (K₀ : ℝ) (T : ℕ) (v : Fin T → ℝ) : ℕ → ℝ
  | 0 => K₀
  | m + 1 => if h : m < T then v ⟨m, h⟩ else E.Kbar K₀ (m + 1)

lemma pathOf_succ {K₀ : ℝ} {T : ℕ} (v : Fin T → ℝ) (j : Fin T) :
    pathOf E K₀ T v (j + 1) = v j := by
  simp [pathOf, j.isLt]

lemma continuous_pathOf (K₀ : ℝ) (T n : ℕ) : Continuous fun v : Fin T → ℝ => pathOf E K₀ T v n := by
  cases n with
  | zero => exact continuous_const
  | succ m =>
    by_cases h : m < T
    · simp only [pathOf, dite_eq_left h]; exact continuous_apply _
    · simp only [pathOf, dite_eq_right h]; exact continuous_const

section Truncated2

variable (hE : E.Standing) {sv : ℕ → ℝ → ℝ → ℝ} (hsv : ∀ t, IsSavingFunction (E.U t) (sv t))
  (hInada : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop) {K₀ : ℝ} (hK₀ : 0 < K₀)

include hK₀ in
/-- **Truncated-economy lemma.** For each horizon `T`, the truncated economy has an equilibrium path:
capital `0 < K̲^T_t ≤ K_t ≤ K̄_t`, and saving-market clearing holds for `t < T` with
asset prices from no-arbitrage and terminal price `P_T = 0`. -/
theorem truncated_exists (hBZ : BoxZeroTheorem) (T : ℕ) :
    ∃ K : ℕ → ℝ, K 0 = K₀ ∧ (∀ n, 0 < K n) ∧ (∀ n, K n ≤ E.Kbar K₀ n) ∧
      (∀ t ≤ T, lowSeq hE hsv hInada (K₀ := K₀) (truncBound E K₀ T) t ≤ K t) ∧
      ∀ t < T, resid E sv T K t = 0 := by
  set low := lowSeq hE hsv hInada (K₀ := K₀) (truncBound E K₀ T) with hlow
  set lo : Fin T → ℝ := fun j => low (j + 1) with hlo
  set hi : Fin T → ℝ := fun j => E.Kbar K₀ (j + 1) with hhi
  have hlow0 : low 0 = K₀ := rfl
  have hKbar0 : E.Kbar K₀ 0 = K₀ := rfl
  -- the path stays in the bounds
  have hmem : ∀ v ∈ Icc lo hi, ∀ n ≤ T, pathOf E K₀ T v n ∈ Icc (low n) (E.Kbar K₀ n) := by
    intro v hv n hn
    cases n with
    | zero => exact ⟨le_of_eq hlow0, le_of_eq hKbar0.symm⟩
    | succ m =>
      have hm : m < T := by omega
      have := pathOf_succ (E := E) (K₀ := K₀) v ⟨m, hm⟩
      simp only at this
      rw [this]
      exact ⟨hv.1 ⟨m, hm⟩, hv.2 ⟨m, hm⟩⟩
  have hle : ∀ v ∈ Icc lo hi, ∀ n, pathOf E K₀ T v n ≤ E.Kbar K₀ n := by
    intro v hv n
    by_cases hn : n ≤ T
    · exact (hmem v hv n hn).2
    · cases n with
      | zero => omega
      | succ m => simp [pathOf, show ¬ m < T by omega]
  have hpos : ∀ v ∈ Icc lo hi, ∀ n, 0 < pathOf E K₀ T v n := by
    intro v hv n
    by_cases hn : n ≤ T
    · exact lt_of_lt_of_le (lowSeq_pos hE hsv hInada hK₀ _ n) (hmem v hv n hn).1
    · cases n with
      | zero => omega
      | succ m =>
        simp only [pathOf, dite_eq_right (show ¬ m < T by omega)]
        exact Kbar_pos hE hK₀ _
  set H : (Fin T → ℝ) → (Fin T → ℝ) := fun v j => resid E sv T (pathOf E K₀ T v) j with hH
  -- continuity
  have hrc : ∀ n, ContinuousOn (fun v => E.rent n (pathOf E K₀ T v n)) (Icc lo hi) := fun n =>
    (continuousOn_rent hE n).comp (continuous_pathOf K₀ T n).continuousOn
      (fun v hv => hpos v hv n)
  have hwc : ∀ n, ContinuousOn (fun v => E.wage n (pathOf E K₀ T v n)) (Icc lo hi) := fun n =>
    (continuousOn_wage hE n).comp (continuous_pathOf K₀ T n).continuousOn
      (fun v hv => hpos v hv n)
  have hcont : ContinuousOn H (Icc lo hi) := by
    apply continuousOn_pi.2
    intro j
    simp only [hH, resid, truncPrice, pvSum, pvTerm, disc]
    apply ContinuousOn.sub
    · apply ContinuousOn.add (continuous_pathOf K₀ T _).continuousOn
      apply continuousOn_finsetSum
      intro s' _
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_finsetProd _ fun i _ => hrc _
      · intro v hv
        exact (Finset.prod_pos fun i _ => rent_pos hE (hpos v hv _)).ne'
    · apply ContinuousOn.mul continuousOn_const
      have hq : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
      have hsc := (hsv j).continuousOn (hE.utility j)
      exact hsc.comp (f := fun v => ((E.wage j (pathOf E K₀ T v j),
          E.rent (j + 1) (pathOf E K₀ T v (j + 1))) : ℝ × ℝ))
        ((hwc j).prodMk (hrc (j + 1)))
        (fun v hv => ⟨wage_pos hE (hpos v hv _), rent_pos hE (hpos v hv _)⟩)
  -- sign on the faces
  have hupper : ∀ v ∈ Icc lo hi, ∀ j, v j = hi j → 0 < H v j := by
    intro v hv j hj
    simp only [hH, resid]
    set K := pathOf E K₀ T v
    have hKj := hpos v hv j
    have hKj1 := hpos v hv (j + 1)
    have hsw := ((hsv j).optimal (E.wage j (K j)) (E.rent (j + 1) (K (j + 1)))
      (wage_pos hE hKj) (rent_pos hE hKj1)).1
    have hN := hE.N_pos j
    have h1 : E.N j * sv j (E.wage j (K j)) (E.rent (j + 1) (K (j + 1))) <
        E.N j * E.wage j (K j) := mul_lt_mul_of_pos_left hsw.2 hN
    have h2 := wage_mul_le hE (t := j) hKj
    have h3 : E.F j (K j) (E.N j) ≤ E.F j (E.Kbar K₀ j) (E.N j) :=
      output_mono hE hKj.le (hle v hv j)
    have h4 : K (j + 1) = E.Kbar K₀ (j + 1) := by
      rw [show K (j + 1) = v j from pathOf_succ v j, hj]
    have h5 : E.Kbar K₀ (j + 1) = E.F j (E.Kbar K₀ j) (E.N j) := rfl
    have h6 := truncPrice_nonneg hE (T := T) (hpos v hv) j
    linarith
  have hlower : ∀ v ∈ Icc lo hi, ∀ j, v j = lo j → H v j < 0 := by
    intro v hv j hj
    simp only [hH, resid]
    set K := pathOf E K₀ T v
    have hKj := hpos v hv j
    have hKj1 := hpos v hv (j + 1)
    have hR := rent_pos hE (t := j + 1) hKj1
    have hK1 : K (j + 1) = low (j + 1) := by rw [show K (j + 1) = v j from pathOf_succ v j, hj]
    have hspec := lowSeq_spec hE hsv hInada hK₀ (truncBound E K₀ T) j (K (j + 1))
      ⟨hKj1, le_of_eq hK1⟩ (K j) (hmem v hv j (by omega))
    have hna := truncPrice_noArb hE (T := T) (hpos v hv) j.isLt
    have hRK := rent_mul_le hE (t := j + 1) hKj1
    have hFK : E.F (j + 1) (K (j + 1)) (E.N (j + 1)) ≤ E.Kbar K₀ (j + 2) :=
      output_mono hE hKj1.le (hle v hv (j + 1))
    have hP : truncPrice E T K (j + 1) ≤ truncPrice E T (E.Kbar K₀) (j + 1) :=
      truncPrice_le hE (hpos v hv) (hle v hv) _
    -- R H < 0
    have hRH : E.rent (j + 1) (K (j + 1)) * (K (j + 1) + truncPrice E T K j -
        E.N j * sv j (E.wage j (K j)) (E.rent (j + 1) (K (j + 1)))) < 0 := by
      simp only [truncBound] at hspec
      nlinarith
    exact neg_of_mul_neg_right hRH hR.le
  have hlohi : ∀ j, lo j < hi j := fun j => lowSeq_lt hE hsv hInada hK₀ _ j
  obtain ⟨v, hv, hzero⟩ := hBZ T lo hi H hlohi hcont hupper hlower
  refine ⟨pathOf E K₀ T v, rfl, hpos v hv, hle v hv, fun t ht => (hmem v hv t ht).1,
    fun t ht => ?_⟩
  have := congrFun hzero ⟨t, ht⟩
  simpa [hH] using this

end Truncated2

/-! ## Existence of equilibrium -/

section Existence

variable (hE : E.Standing) {sv : ℕ → ℝ → ℝ → ℝ} (hsv : ∀ t, IsSavingFunction (E.U t) (sv t))
  (hInada : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop) {K₀ : ℝ} (hK₀ : 0 < K₀)
  (hBZ : BoxZeroTheorem)

/-- The bound on old-age consumption used for the uniform lower bounds on capital. -/
noncomputable def oldBound (E : Economy) (K₀ : ℝ) (t : ℕ) : ℝ := E.Kbar K₀ (t + 2) + E.D (t + 1)

include hE hsv in
/-- In the truncated economy, the asset price is at most the wage bill: `P_t ≤ N_t w_t`. -/
lemma truncPrice_le_wage {T : ℕ} {K : ℕ → ℝ} (hK : ∀ n, 0 < K n)
    (hres : ∀ t < T, resid E sv T K t = 0) {t : ℕ} (ht : t ≤ T) :
    truncPrice E T K t ≤ E.N t * E.wage t (K t) := by
  have hw := wage_pos hE (t := t) (hK t)
  have hN := hE.N_pos t
  rcases lt_or_eq_of_le ht with ht | rfl
  · have h0 := hres t ht
    simp only [resid] at h0
    have hsw := ((hsv t).optimal (E.wage t (K t)) (E.rent (t + 1) (K (t + 1)))
      hw (rent_pos hE (hK _))).1
    have := mul_lt_mul_of_pos_left hsw.2 hN
    have := hK (t + 1)
    linarith
  · simp only [truncPrice, Nat.sub_self, pvSum_zero]
    positivity

include hE hK₀ in
/-- Uniform lower bounds: along any truncated equilibrium path, `K_t ≥ K̲_t` for `t ≤ T`,
where `K̲_t` does not depend on `T`. -/
lemma truncPath_ge_low {T : ℕ} {K : ℕ → ℝ} (hK0 : K 0 = K₀) (hK : ∀ n, 0 < K n)
    (hKbar : ∀ n, K n ≤ E.Kbar K₀ n) (hres : ∀ t < T, resid E sv T K t = 0) :
    ∀ t ≤ T, lowSeq hE hsv hInada (K₀ := K₀) (oldBound E K₀) t ≤ K t := by
  intro t
  induction t with
  | zero => intro _; rw [hK0]; rfl
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    by_contra hcon
    push Not at hcon
    have hspec := lowSeq_spec hE hsv hInada hK₀ (oldBound E K₀) t (K (t + 1))
      ⟨hK _, hcon.le⟩ (K t) ⟨ih, hKbar t⟩
    -- old-age consumption is at most `K̄_{t+2} + D_{t+1}`
    have hR := rent_pos hE (t := t + 1) (hK (t + 1))
    have h0 := hres t (by omega)
    simp only [resid] at h0
    have hna := truncPrice_noArb hE (T := T) hK (t := t) (by omega)
    have hPw := truncPrice_le_wage hE hsv hK hres (t := t + 1) ht
    have heul := euler hE (t := t + 1) (hK (t + 1))
    have hF : E.F (t + 1) (K (t + 1)) (E.N (t + 1)) ≤ E.Kbar K₀ (t + 2) :=
      output_mono hE (hK _).le (hKbar _)
    have : E.N t * (E.rent (t + 1) (K (t + 1)) *
        sv t (E.wage t (K t)) (E.rent (t + 1) (K (t + 1)))) =
        E.rent (t + 1) (K (t + 1)) * (K (t + 1) + truncPrice E T K t) := by
      have e : E.N t * sv t (E.wage t (K t)) (E.rent (t + 1) (K (t + 1))) =
          K (t + 1) + truncPrice E T K t := by linarith
      rw [mul_left_comm, e]
    simp only [oldBound] at hspec
    rw [this] at hspec
    nlinarith

/-- The compact set `Ξ = ∏_t [K̲_t, K̄_t] × [0, K̄_{t+1}]` of paths `(K_t, P_t)`. -/
noncomputable def Xi : Set (ℕ → ℝ × ℝ) :=
  Set.pi univ fun t => Icc (lowSeq hE hsv hInada (K₀ := K₀) (oldBound E K₀) t) (E.Kbar K₀ t) ×ˢ
    Icc 0 (E.Kbar K₀ (t + 1))

/-- Saving-market clearing at `t`, as a residual. -/
noncomputable def Φcl (E : Economy) (sv : ℕ → ℝ → ℝ → ℝ) (t : ℕ) (z : ℕ → ℝ × ℝ) : ℝ :=
  E.N t * sv t (E.wage t (z t).1) (E.rent (t + 1) (z (t + 1)).1) - ((z (t + 1)).1 + (z t).2)

/-- No-arbitrage at `t`, as a residual. -/
noncomputable def Φna (E : Economy) (t : ℕ) (z : ℕ → ℝ × ℝ) : ℝ :=
  E.rent (t + 1) (z (t + 1)).1 * (z t).2 - ((z (t + 1)).2 + E.D (t + 1))

/-- Paths in `Ξ` that satisfy the equilibrium conditions up to time `T`. -/
noncomputable def ET (T : ℕ) : Set (ℕ → ℝ × ℝ) :=
  Xi hE hsv hInada (K₀ := K₀) ∩ ⋂ t ∈ Finset.range T,
    ((Xi hE hsv hInada (K₀ := K₀) ∩ Φcl E sv t ⁻¹' {0}) ∩
      (Xi hE hsv hInada (K₀ := K₀) ∩ Φna E t ⁻¹' {0}))

lemma mem_ET {T : ℕ} {z : ℕ → ℝ × ℝ} :
    z ∈ ET hE hsv hInada (K₀ := K₀) T ↔
      z ∈ Xi hE hsv hInada (K₀ := K₀) ∧ ∀ t < T, Φcl E sv t z = 0 ∧ Φna E t z = 0 := by
  simp only [ET, mem_inter_iff, mem_iInter, Finset.mem_range, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨hX, h⟩
    exact ⟨hX, fun t ht => ⟨(h t ht).1.2, (h t ht).2.2⟩⟩
  · rintro ⟨hX, h⟩
    exact ⟨hX, fun t ht => ⟨⟨hX, (h t ht).1⟩, ⟨hX, (h t ht).2⟩⟩⟩

include hK₀ in
lemma Xi_pos {z : ℕ → ℝ × ℝ} (hz : z ∈ Xi hE hsv hInada (K₀ := K₀)) (t : ℕ) : 0 < (z t).1 :=
  lt_of_lt_of_le (lowSeq_pos hE hsv hInada hK₀ _ t) ((hz t (mem_univ _)).1.1)

lemma isCompact_Xi : IsCompact (Xi hE hsv hInada (K₀ := K₀)) :=
  isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc

lemma isClosed_Xi : IsClosed (Xi hE hsv hInada (K₀ := K₀)) :=
  isClosed_set_pi fun _ _ => isClosed_Icc.prod isClosed_Icc

include hK₀ in
lemma isClosed_ET (T : ℕ) : IsClosed (ET hE hsv hInada (K₀ := K₀) T) := by
  have hX := isClosed_Xi hE hsv hInada (K₀ := K₀)
  have hproj : ∀ n, Continuous fun z : ℕ → ℝ × ℝ => (z n).1 := fun n =>
    continuous_fst.comp (continuous_apply n)
  have hproj2 : ∀ n, Continuous fun z : ℕ → ℝ × ℝ => (z n).2 := fun n =>
    continuous_snd.comp (continuous_apply n)
  have hrc : ∀ n, ContinuousOn (fun z : ℕ → ℝ × ℝ => E.rent n (z n).1)
      (Xi hE hsv hInada (K₀ := K₀)) := fun n =>
    (continuousOn_rent hE n).comp (hproj n).continuousOn fun z hz => Xi_pos hE hsv hInada hK₀ hz n
  have hwc : ∀ n, ContinuousOn (fun z : ℕ → ℝ × ℝ => E.wage n (z n).1)
      (Xi hE hsv hInada (K₀ := K₀)) := fun n =>
    (continuousOn_wage hE n).comp (hproj n).continuousOn fun z hz => Xi_pos hE hsv hInada hK₀ hz n
  apply hX.inter
  apply isClosed_biInter
  intro t _
  apply IsClosed.inter
  · apply ContinuousOn.preimage_isClosed_of_isClosed _ hX isClosed_singleton
    unfold Φcl
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_const
      exact ((hsv t).continuousOn (hE.utility t)).comp
        (f := fun z : ℕ → ℝ × ℝ => ((E.wage t (z t).1, E.rent (t + 1) (z (t + 1)).1) : ℝ × ℝ))
        ((hwc t).prodMk (hrc (t + 1)))
        (fun z hz => ⟨wage_pos hE (Xi_pos hE hsv hInada hK₀ hz t),
          rent_pos hE (Xi_pos hE hsv hInada hK₀ hz (t + 1))⟩)
    · exact ((hproj (t + 1)).add (hproj2 t)).continuousOn
  · apply ContinuousOn.preimage_isClosed_of_isClosed _ hX isClosed_singleton
    unfold Φna
    exact ((hrc (t + 1)).mul (hproj2 t).continuousOn).sub
      ((hproj2 (t + 1)).add continuous_const).continuousOn

include hK₀ hBZ in
lemma ET_nonempty (T : ℕ) : (ET hE hsv hInada (K₀ := K₀) T).Nonempty := by
  obtain ⟨K, hK0, hKpos, hKbar, -, hres⟩ := truncated_exists hE hsv hInada hK₀ hBZ T
  have hlow := truncPath_ge_low hE hsv hInada hK₀ hK0 hKpos hKbar hres
  set z : ℕ → ℝ × ℝ := fun n =>
    if n ≤ T then (K n, truncPrice E T K n) else (E.Kbar K₀ n, 0) with hz
  refine ⟨z, (mem_ET hE hsv hInada).2 ⟨fun n _ => ?_, fun t ht => ?_⟩⟩
  · by_cases hn : n ≤ T
    · simp only [hz, ite_eq_left hn]
      refine ⟨⟨hlow n hn, hKbar n⟩, truncPrice_nonneg hE hKpos n, ?_⟩
      have h1 := truncPrice_le_wage hE hsv hKpos hres hn
      have h2 := wage_mul_le hE (t := n) (hKpos n)
      have h3 : E.F n (K n) (E.N n) ≤ E.Kbar K₀ (n + 1) := output_mono hE (hKpos n).le (hKbar n)
      linarith
    · simp only [hz, ite_eq_right hn]
      refine ⟨⟨lowSeq_le hE hsv hInada hK₀ _ n, le_rfl⟩, le_rfl, ?_⟩
      exact (Kbar_pos hE hK₀ _).le
  · have h1 : t ≤ T := ht.le
    have h2 : t + 1 ≤ T := ht
    simp only [Φcl, Φna, hz, ite_eq_left h1, ite_eq_left h2]
    constructor
    · have := hres t ht
      simp only [resid] at this
      linarith
    · have := truncPrice_noArb hE (T := T) hKpos ht
      linarith

include hK₀ hBZ in
/-- The equilibrium conditions hold along some path in `Ξ` at every date. -/
lemma exists_path : ∃ z, z ∈ Xi hE hsv hInada (K₀ := K₀) ∧
    ∀ t, Φcl E sv t z = 0 ∧ Φna E t z = 0 := by
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (ET hE hsv hInada (K₀ := K₀))
    (fun T z hz => by
      rw [mem_ET] at hz ⊢
      exact ⟨hz.1, fun t ht => hz.2 t (by omega)⟩)
    (ET_nonempty hE hsv hInada hK₀ hBZ)
    ((isCompact_Xi hE hsv hInada).of_isClosed_subset (isClosed_ET hE hsv hInada hK₀ 0)
      inter_subset_left)
    (isClosed_ET hE hsv hInada hK₀)
  rw [mem_iInter] at hz
  refine ⟨z, ((mem_ET hE hsv hInada).1 (hz 0)).1, fun t => ?_⟩
  exact ((mem_ET hE hsv hInada).1 (hz (t + 1))).2 t (by omega)

include hE hsv hInada hK₀ hBZ in
/-- Existence of a solution of the reduced system (then use `ReducedEquilibrium.toEquilibrium`). -/
theorem exists_reducedEquilibrium : Nonempty (ReducedEquilibrium E K₀) := by
  obtain ⟨z, hX, hz⟩ := exists_path hE hsv hInada hK₀ hBZ
  have hpos := Xi_pos hE hsv hInada hK₀ hX
  have hz0 : (z 0).1 = K₀ := by
    have := (hX 0 (mem_univ _)).1
    exact le_antisymm this.2 this.1
  refine ⟨{
    P := fun t => (z t).2
    R := fun t => E.rent t (z t).1
    w := fun t => E.wage t (z t).1
    s := fun t => sv t (E.wage t (z t).1) (E.rent (t + 1) (z (t + 1)).1)
    K := fun t => (z t).1
    P_nonneg := fun t => (hX t (mem_univ _)).2.1
    R_pos := fun t => rent_pos hE (hpos t)
    w_pos := fun t => wage_pos hE (hpos t)
    K_nonneg := fun t => (hpos t).le
    K_zero := hz0
    saving := fun t => (hsv t).optimal _ _ (wage_pos hE (hpos t)) (rent_pos hE (hpos (t + 1)))
    profitMax := fun t => (hE.production t).maximizesProfit (hpos t) (hE.N_pos t)
    noArb := fun t => by
      have h := (hz t).2
      simp only [Φna] at h
      rw [eq_div_iff (rent_pos hE (hpos (t + 1))).ne']
      linarith
    clear := fun t => by
      have h := (hz t).1
      simp only [Φcl] at h
      linarith }⟩

end Existence

/-- **Existence of equilibrium, given the box zero theorem.** Suppose the standing assumptions hold,
the saving problem has a unique solution `s_t(w, R) ∈ (0, w)` for all `w, R > 0` and
all `t`, and the Inada condition `lim_{K ↓ 0} F_{t,K}(K, N_t) = ∞` holds for all `t ≥ 1`.
Then for any initial capital `K₀ > 0` (and any dividends `D_t ≥ 0`, which are part of the
standing assumptions), a rational expectations equilibrium exists.

The input `hBZ` is the box zero theorem used in the truncated-economy lemma (a consequence of Brouwer). -/
theorem exists_equilibrium_of_boxZero (hE : E.Standing)
    (huniq : ∀ t w R, 0 < w → 0 < R → ∃! s, IsOptimalSaving (E.U t) w R s)
    (hInada : ∀ t, 1 ≤ t → Tendsto (fun K => partialK (E.F t) K (E.N t)) (𝓝[>] 0) atTop)
    (hBZ : BoxZeroTheorem) {K₀ : ℝ} (hK₀ : 0 < K₀) : Nonempty (Equilibrium E K₀) := by
  classical
  -- the saving function
  let sv : ℕ → ℝ → ℝ → ℝ := fun t w R =>
    if h : 0 < w ∧ 0 < R then (huniq t w R h.1 h.2).exists.choose else 0
  have hsv : ∀ t, IsSavingFunction (E.U t) (sv t) := by
    intro t
    refine ⟨fun w R hw hR => ?_, fun w R s' hw hR hs' => ?_⟩
    · simp only [sv, dite_eq_left (And.intro hw hR)]
      exact (huniq t w R hw hR).exists.choose_spec
    · simp only [sv, dite_eq_left (And.intro hw hR)]
      exact (huniq t w R hw hR).unique hs' (huniq t w R hw hR).exists.choose_spec
  have hInada' : ∀ t, Tendsto (E.rent (t + 1)) (𝓝[>] 0) atTop := fun t =>
    hInada (t + 1) (by omega)
  obtain ⟨r⟩ := exists_reducedEquilibrium hE hsv hInada' hK₀ hBZ
  exact ⟨r.toEquilibrium hE⟩

end Tirole.JET
