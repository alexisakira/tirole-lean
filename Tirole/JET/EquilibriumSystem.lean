import Tirole.JET.Stationary
import Tirole.JET.SavingAssumption

/-!
# The function `g` and the equilibrium system

JET paper, section "Equilibrium system": the lemma that defines `g`, and the proposition
that reduces equilibrium to the system

  `k_{t+1} = g(k_t, p_t)`,  `p_{t+1} = f'(k_{t+1}) p_t / G - d_{t+1}`.

Here `g(k, p)` is the unique `x > 0` solving `G x + p = s(ω(k), f'(x))`, where
`ω(k) = f(k) - k f'(k)` is the wage.

Hypotheses (`SystemContext`): `G > 0`, the technology assumption, `U` is a utility function,
`s` is its saving function, and `s` is strictly increasing in `w` and nondecreasing in
`R` (the monotonicity part of the saving assumption).

Main results:
* `g_pos`, `resid_g`, `eq_g`: `g(k, p)` is the unique positive root.
* `mem_gDom_zero`, `exists_g_lt`: `(k, 0)` is in the domain, and `g(k, 0) < k` for large `k`.
* `gDom_relOpen`, `continuousOn_g`, `g_strictMono_k`, `g_strictAnti_p`: the domain is
  relatively open in `ℝ₊₊ × ℝ₊`; `g` is continuous, strictly increasing in `k`, and strictly
  decreasing in `p`.
* `mem_gDom_of_le`, `g_le_of_le`: the domain and `g` are monotone.
* `ReducedEquilibrium.isSystemPath` and `ReducedEquilibrium.ofSystemPath`: equilibria and
  solutions of the system correspond to each other, with `k_t = K_t/G^t` and
  `p_t = P_t/G^t`.
-/

open Set Filter Topology

namespace Tirole.JET

/-- Hypotheses of the "equilibrium system" section. -/
structure SystemContext (U F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) : Prop where
  hG : 0 < G
  tech : IsStationaryTech F G
  utility : IsUtility U
  saving : IsSavingFunction U s
  monotone : IsMonotoneSaving s

variable {U F : ℝ → ℝ → ℝ} {G : ℝ} {s : ℝ → ℝ → ℝ}

/-- `Φ(x, k, p) = G x + p - s(ω(k), f'(x))`. -/
noncomputable def gResid (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (x k p : ℝ) : ℝ :=
  G * x + p - s (wageFn F k) (perWorker' F x)

/-- The domain of `g`. -/
def gDom (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 ≤ z.2 ∧ ∃ x, 0 < x ∧ gResid F G s x z.1 z.2 = 0}

open Classical in
/-- `g(k, p)`: the positive root of `Φ(·, k, p)` (and `0` outside the domain). -/
noncomputable def gFun (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (k p : ℝ) : ℝ :=
  if h : ∃ x, 0 < x ∧ gResid F G s x k p = 0 then h.choose else 0

namespace SystemContext

variable (hc : SystemContext U F G s)
include hc

/-! ## Basic facts -/

lemma perWorker'_continuousOn : ContinuousOn (perWorker' F) (Ioi 0) :=
  hc.tech.neo.continuousOn_partialK one_pos

lemma wageFn_continuousOn : ContinuousOn (wageFn F) (Ioi 0) := by
  have h1 : ContinuousOn (perWorker F) (Ioi 0) := hc.tech.neo.continuousOn_K one_pos
  exact h1.sub (continuousOn_id.mul hc.perWorker'_continuousOn)

lemma wageFn_strictMono : StrictMonoOn (wageFn F) (Ioi 0) := by
  intro k hk k' hk' hlt
  have hk : 0 < k := hk
  have hk' : 0 < k' := hk'
  have h1 := hc.tech.neo.perWorker_le hk' hk.le
  have h2 := hc.tech.strictAnti hk hk' hlt
  simp only [wageFn]
  nlinarith

lemma s_pos {w R : ℝ} (hw : 0 < w) (hR : 0 < R) : 0 < s w R :=
  (hc.saving.optimal w R hw hR).1.1

lemma s_lt {w R : ℝ} (hw : 0 < w) (hR : 0 < R) : s w R < w :=
  (hc.saving.optimal w R hw hR).1.2

/-- `x ↦ s(w, f'(x))` is nonincreasing. -/
lemma s_perWorker'_anti {w x x' : ℝ} (hw : 0 < w) (hx : 0 < x) (hxx : x ≤ x') :
    s w (perWorker' F x') ≤ s w (perWorker' F x) :=
  hc.monotone.mono_R w hw (hc.tech.neo.perWorker'_pos (hx.trans_le hxx))
    (hc.tech.neo.perWorker'_pos hx) (hc.tech.strictAnti.antitoneOn hx (hx.trans_le hxx) hxx)

lemma resid_strictMono {k p : ℝ} (hk : 0 < k) : StrictMonoOn (fun x => gResid F G s x k p) (Ioi 0) := by
  intro x hx x' hx' hlt
  have hx : 0 < x := hx
  have := hc.s_perWorker'_anti (hc.tech.neo.wageFn_pos hk) hx hlt.le
  have := hc.hG
  simp only [gResid]
  nlinarith

lemma resid_continuousOn {k p : ℝ} (hk : 0 < k) :
    ContinuousOn (fun x => gResid F G s x k p) (Ioi 0) := by
  have hs := hc.saving.continuousOn hc.utility
  have hcomp : ContinuousOn (fun x => s (wageFn F k) (perWorker' F x)) (Ioi 0) := by
    refine hs.comp (f := fun x => (wageFn F k, perWorker' F x))
      (continuousOn_const.prodMk hc.perWorker'_continuousOn) ?_
    intro x hx
    exact ⟨hc.tech.neo.wageFn_pos hk, hc.tech.neo.perWorker'_pos hx⟩
  exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub hcomp

/-- `Φ(x, k, p)` is continuous in `(k, p)` at points with `k > 0`. -/
lemma resid_continuousAt {x k p : ℝ} (hx : 0 < x) (hk : 0 < k) :
    ContinuousAt (fun z : ℝ × ℝ => gResid F G s x z.1 z.2) (k, p) := by
  have hs := hc.saving.continuousOn hc.utility
  have hsat : ContinuousAt (fun q : ℝ × ℝ => s q.1 q.2) (wageFn F k, perWorker' F x) :=
    hs.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      ⟨hc.tech.neo.wageFn_pos hk, hc.tech.neo.perWorker'_pos hx⟩)
  have hω : ContinuousAt (fun z : ℝ × ℝ => wageFn F z.1) (k, p) := by
    have h0 : ContinuousAt (wageFn F) k := hc.wageFn_continuousOn.continuousAt (Ioi_mem_nhds hk)
    exact ContinuousAt.comp (f := Prod.fst) (x := (k, p)) h0 continuousAt_fst
  have hcomp : ContinuousAt (fun z : ℝ × ℝ => s (wageFn F z.1) (perWorker' F x)) (k, p) :=
    ContinuousAt.comp (x := (k, p)) (f := fun z : ℝ × ℝ => (wageFn F z.1, perWorker' F x)) hsat
      (hω.prodMk continuousAt_const)
  exact (continuousAt_const.add continuousAt_snd).sub hcomp

/-- `Φ(x, k, p) > 0` once `G x ≥ ω(k)`. -/
lemma resid_pos_of_ge {x k p : ℝ} (hx : 0 < x) (hk : 0 < k) (hp : 0 ≤ p)
    (hge : wageFn F k ≤ G * x) : 0 < gResid F G s x k p := by
  have := hc.s_lt (hc.tech.neo.wageFn_pos hk) (hc.tech.neo.perWorker'_pos hx)
  simp only [gResid]
  linarith

/-! ## Roots -/

lemma root_unique {k p x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hrx : gResid F G s x k p = 0) (hry : gResid F G s y k p = 0) : x = y :=
  (hc.resid_strictMono hk).injOn hx hy (show gResid F G s x k p = gResid F G s y k p by rw [hrx, hry])

omit hc in
lemma g_spec {k p : ℝ} (h : (k, p) ∈ gDom F G s) :
    0 < gFun F G s k p ∧ gResid F G s (gFun F G s k p) k p = 0 := by
  obtain ⟨_, _, hex⟩ := h
  simp only [gFun, hex, ↓reduceDIte]
  exact hex.choose_spec

set_option linter.unusedSectionVars false in
lemma g_pos {k p : ℝ} (h : (k, p) ∈ gDom F G s) : 0 < gFun F G s k p := (g_spec h).1

set_option linter.unusedSectionVars false in
lemma resid_g {k p : ℝ} (h : (k, p) ∈ gDom F G s) : gResid F G s (gFun F G s k p) k p = 0 :=
  (g_spec h).2

/-- **At most one solution**: any positive root equals `g(k, p)`. -/
lemma eq_g {k p x : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hx : 0 < x) (hr : gResid F G s x k p = 0) :
    (k, p) ∈ gDom F G s ∧ x = gFun F G s k p := by
  have hmem : (k, p) ∈ gDom F G s := ⟨hk, hp, x, hx, hr⟩
  exact ⟨hmem, hc.root_unique hk hx (hc.g_pos hmem) hr (hc.resid_g hmem)⟩

/-- If `Φ(x₀, k, p) ≤ 0`, there is a root `x ≥ x₀`. -/
lemma exists_root_ge {k p x₀ : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hx₀ : 0 < x₀)
    (h : gResid F G s x₀ k p ≤ 0) : ∃ x, x₀ ≤ x ∧ gResid F G s x k p = 0 := by
  set b := max x₀ (wageFn F k / G) with hb
  have hG := hc.hG
  have hb0 : 0 < b := lt_max_of_lt_left hx₀
  have hbpos : 0 < gResid F G s b k p := by
    refine hc.resid_pos_of_ge hb0 hk hp ?_
    have := le_max_right x₀ (wageFn F k / G)
    rw [div_le_iff₀ hG] at this; linarith
  have hsub : Icc x₀ b ⊆ Ioi 0 := fun x hx => hx₀.trans_le hx.1
  obtain ⟨x, hx, hrx⟩ := intermediate_value_Icc (le_max_left _ _)
    ((hc.resid_continuousOn hk).mono hsub) ⟨h, hbpos.le⟩
  exact ⟨x, hx.1, hrx⟩

/-! ## Properties of `g` -/

/-- `(k, 0)` is in the domain of `g` for every `k > 0`. -/
theorem mem_gDom_zero {k : ℝ} (hk : 0 < k) : (k, 0) ∈ gDom F G s := by
  have hω := hc.tech.neo.wageFn_pos hk
  set c := s (wageFn F k) (perWorker' F 1) with hcdef
  have hc0 : 0 < c := hc.s_pos hω (hc.tech.neo.perWorker'_pos one_pos)
  have hG := hc.hG
  set x₀ := min 1 (c / G) with hx₀
  have hx₀0 : 0 < x₀ := lt_min one_pos (div_pos hc0 hG)
  have h1 : s (wageFn F k) (perWorker' F 1) ≤ s (wageFn F k) (perWorker' F x₀) :=
    hc.s_perWorker'_anti hω hx₀0 (min_le_left _ _)
  have h2 : G * x₀ ≤ c := by
    have := min_le_right 1 (c / G); rw [le_div_iff₀ hG] at this; linarith
  have hr : gResid F G s x₀ k 0 ≤ 0 := by simp only [gResid]; linarith
  obtain ⟨x, hx, hrx⟩ := hc.exists_root_ge hk le_rfl hx₀0 hr
  exact ⟨hk, le_rfl, x, hx₀0.trans_le hx, hrx⟩

/-- `g(k, 0) < k` for all large enough `k`. -/
theorem exists_g_lt : ∃ Kbar, ∀ k, Kbar ≤ k → gFun F G s k 0 < k := by
  obtain ⟨k₁, hk₁, hlt⟩ := hc.tech.lt_G
  set a := perWorker' F k₁
  have hG := hc.hG
  set Kbar := max k₁ ((|perWorker F k₁ - a * k₁| + 1) / (G - a)) with hKbar
  refine ⟨Kbar, fun k hk => ?_⟩
  have hk0 : 0 < k := hk₁.trans_le ((le_max_left _ _).trans hk)
  have hmem := hc.mem_gDom_zero hk0
  -- `f(k) < G k`
  have hf : perWorker F k < G * k := by
    have h1 := hc.tech.neo.perWorker_le hk₁ hk0.le
    have h2 : (|perWorker F k₁ - a * k₁| + 1) / (G - a) ≤ k := (le_max_right _ _).trans hk
    rw [div_le_iff₀ (by linarith)] at h2
    have := le_abs_self (perWorker F k₁ - a * k₁)
    nlinarith
  have hpos : 0 < gResid F G s k k 0 :=
    hc.resid_pos_of_ge hk0 hk0 le_rfl ((hc.tech.neo.wageFn_le hk0).trans hf.le)
  by_contra hge
  push Not at hge
  have := (hc.resid_strictMono hk0 (p := 0)).monotoneOn hk0 (hc.g_pos hmem) hge
  rw [hc.resid_g hmem] at this
  linarith

/-- **Monotone domain**: if `(k, p)` is in the domain, `k' ≥ k`, and `0 ≤ p' ≤ p`, then
`(k', p')` is in the domain and `g(k, p) ≤ g(k', p')`. -/
theorem mem_gDom_of_le {k p k' p' : ℝ} (h : (k, p) ∈ gDom F G s) (hkk : k ≤ k') (hp' : 0 ≤ p')
    (hpp : p' ≤ p) : (k', p') ∈ gDom F G s ∧ gFun F G s k p ≤ gFun F G s k' p' := by
  have hk : 0 < k := h.1
  have hk' : 0 < k' := hk.trans_le hkk
  have hx := hc.g_pos h
  have hr := hc.resid_g h
  have hle : gResid F G s (gFun F G s k p) k' p' ≤ 0 := by
    have hω := (hc.wageFn_strictMono.monotoneOn hk hk' hkk)
    have := hc.monotone.strictMono_w _ (hc.tech.neo.perWorker'_pos hx) |>.monotoneOn
      (hc.tech.neo.wageFn_pos hk) (hc.tech.neo.wageFn_pos hk') hω
    simp only [gResid] at hr ⊢
    linarith
  obtain ⟨x, hxge, hrx⟩ := hc.exists_root_ge hk' hp' hx hle
  obtain ⟨hmem, heq⟩ := hc.eq_g hk' hp' (hx.trans_le hxge) hrx
  exact ⟨hmem, heq ▸ hxge⟩

theorem g_le_of_le {k p k' p' : ℝ} (h : (k, p) ∈ gDom F G s) (hkk : k ≤ k') (hp' : 0 ≤ p')
    (hpp : p' ≤ p) : gFun F G s k p ≤ gFun F G s k' p' :=
  (hc.mem_gDom_of_le h hkk hp' hpp).2

/-- `g` is strictly increasing in `k`. -/
theorem g_strictMono_k {k k' p : ℝ} (h : (k, p) ∈ gDom F G s) (h' : (k', p) ∈ gDom F G s)
    (hlt : k < k') : gFun F G s k p < gFun F G s k' p := by
  have hk : 0 < k := h.1
  have hk' : 0 < k' := h'.1
  have hx := hc.g_pos h
  have hr := hc.resid_g h
  have hr' := hc.resid_g h'
  have hneg : gResid F G s (gFun F G s k p) k' p < 0 := by
    have hω := hc.wageFn_strictMono hk hk' hlt
    have := hc.monotone.strictMono_w _ (hc.tech.neo.perWorker'_pos hx)
      (hc.tech.neo.wageFn_pos hk) (hc.tech.neo.wageFn_pos hk') hω
    simp only [gResid] at hr ⊢
    linarith
  by_contra hge
  push Not at hge
  have := (hc.resid_strictMono hk' (p := p)).monotoneOn (hc.g_pos h') hx hge
  linarith

/-- `g` is strictly decreasing in `p`. -/
theorem g_strictAnti_p {k p p' : ℝ} (h : (k, p) ∈ gDom F G s) (h' : (k, p') ∈ gDom F G s)
    (hlt : p < p') : gFun F G s k p' < gFun F G s k p := by
  have hk : 0 < k := h.1
  have hx := hc.g_pos h
  have hr := hc.resid_g h
  have hr' := hc.resid_g h'
  have hpos : 0 < gResid F G s (gFun F G s k p) k p' := by
    simp only [gResid] at hr ⊢; linarith
  by_contra hge
  push Not at hge
  have := (hc.resid_strictMono hk (p := p')).monotoneOn hx (hc.g_pos h') hge
  linarith

/-- Near a point of the domain, the root moves little. -/
lemma eventually_root_near {k p δ : ℝ} (h : (k, p) ∈ gDom F G s) (hδ : 0 < δ)
    (hδx : δ < gFun F G s k p) :
    ∀ᶠ z in 𝓝 (k, p), 0 < z.1 → 0 ≤ z.2 →
      ∃ x ∈ Ioo (gFun F G s k p - δ) (gFun F G s k p + δ), gResid F G s x z.1 z.2 = 0 := by
  have hk : 0 < k := h.1
  set x₀ := gFun F G s k p
  have hx₀ := hc.g_pos h
  have hr := hc.resid_g h
  have hlo : gResid F G s (x₀ - δ) k p < 0 := by
    rw [← hr]; exact hc.resid_strictMono hk (show 0 < x₀ - δ by linarith) hx₀ (by linarith)
  have hhi : 0 < gResid F G s (x₀ + δ) k p := by
    rw [← hr]; exact hc.resid_strictMono hk hx₀ (show 0 < x₀ + δ by linarith) (by linarith)
  have e1 := (hc.resid_continuousAt (show 0 < x₀ - δ by linarith) hk (p := p)).eventually
    (gt_mem_nhds hlo)
  have e2 := (hc.resid_continuousAt (show 0 < x₀ + δ by linarith) hk (p := p)).eventually
    (lt_mem_nhds hhi)
  filter_upwards [e1, e2] with z h1 h2 hz1 hz2
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioi 0 := fun x hx => by
    show 0 < x; linarith [hx.1]
  obtain ⟨x, hx, hrx⟩ := intermediate_value_Icc (by linarith)
    ((hc.resid_continuousOn hz1 (p := z.2)).mono hsub) ⟨h1.le, h2.le⟩
  refine ⟨x, ⟨?_, ?_⟩, hrx⟩
  · rcases hx.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hrx; linarith
  · rcases hx.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at hrx; linarith

/-- **The domain is relatively open** in `ℝ₊₊ × ℝ₊`. -/
theorem gDom_relOpen {z : ℝ × ℝ} (hz : z ∈ gDom F G s) :
    ∃ V ∈ 𝓝 z, V ∩ (Ioi 0 ×ˢ Ici 0) ⊆ gDom F G s := by
  obtain ⟨k, p⟩ := z
  have hx := hc.g_pos hz
  refine ⟨_, hc.eventually_root_near hz (half_pos hx) (half_lt_self hx), ?_⟩
  rintro ⟨k', p'⟩ ⟨hV, hk', hp'⟩
  obtain ⟨x, hxI, hrx⟩ := hV hk' hp'
  exact ⟨hk', hp', x, by linarith [hxI.1], hrx⟩

/-- **`g` is continuous** on its domain. -/
theorem continuousOn_g : ContinuousOn (fun z : ℝ × ℝ => gFun F G s z.1 z.2) (gDom F G s) := by
  rintro ⟨k, p⟩ hz
  have hx := hc.g_pos hz
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  set δ := min (ε / 2) (gFun F G s k p / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos hx)
  have hδx : δ < gFun F G s k p := (min_le_right _ _).trans_lt (half_lt_self hx)
  have hev := hc.eventually_root_near hz hδ0 hδx
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hzV hzD
  obtain ⟨x, hxI, hrx⟩ := hzV hzD.1 hzD.2.1
  have heq := (hc.eq_g hzD.1 hzD.2.1 (by linarith [hxI.1]) hrx).2
  rw [Real.dist_eq, ← heq, abs_lt]
  have : δ ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith [hxI.1, hxI.2]

end SystemContext

/-! ## The equilibrium system -/

/-- A solution of the equilibrium system with initial capital `K₀` and detrended
dividends `d_t = D_t / G^t`. -/
structure IsSystemPath (F : ℝ → ℝ → ℝ) (G : ℝ) (s : ℝ → ℝ → ℝ) (D : ℕ → ℝ) (K₀ : ℝ)
    (k p : ℕ → ℝ) : Prop where
  k_zero : k 0 = K₀
  k_pos : ∀ t, 0 < k t
  p_nonneg : ∀ t, 0 ≤ p t
  mem : ∀ t, (k t, p t) ∈ gDom F G s
  k_succ : ∀ t, k (t + 1) = gFun F G s (k t) (p t)
  p_succ : ∀ t, p (t + 1) = perWorker' F (k (t + 1)) * p t / G - D (t + 1) / G ^ (t + 1)

namespace ReducedEquilibrium

variable {D : ℕ → ℝ} {K₀ : ℝ}

/-- **Equilibrium gives a solution of the system.** -/
theorem isSystemPath (hc : SystemContext U F G s) (hK₀ : 0 < K₀)
    (r : ReducedEquilibrium (Economy.stationary U F G D) K₀) :
    IsSystemPath F G s D K₀ r.k r.p := by
  have hG := hc.hG
  have hF := hc.tech
  -- saving is given by the saving function
  have hsav : ∀ t, r.s t = s (wageFn F (r.k t)) (perWorker' F (r.k (t + 1))) := by
    intro t
    have h := r.saving t
    rw [r.w_eq hG hF hK₀ t, r.R_eq hG hF hK₀ (t + 1)] at h
    exact hc.saving.unique _ _ _ (hF.neo.wageFn_pos (r.k_pos hG hF hK₀ t))
      (hF.neo.perWorker'_pos (r.k_pos hG hF hK₀ (t + 1))) h
  have hroot : ∀ t, gResid F G s (r.k (t + 1)) (r.k t) (r.p t) = 0 := by
    intro t
    have := r.s_eq hG t
    rw [hsav t] at this
    simp only [gResid]; linarith
  have hg : ∀ t, (r.k t, r.p t) ∈ gDom F G s ∧ r.k (t + 1) = gFun F G s (r.k t) (r.p t) :=
    fun t => hc.eq_g (r.k_pos hG hF hK₀ t) (r.p_nonneg hG t) (r.k_pos hG hF hK₀ (t + 1))
      (hroot t)
  refine ⟨by simp [k, r.K_zero], r.k_pos hG hF hK₀, r.p_nonneg hG, fun t => (hg t).1,
    fun t => (hg t).2, fun t => ?_⟩
  have hna := r.noArb t
  have hR := r.R_eq hG hF hK₀ (t + 1)
  have hRpos := r.R_pos (t + 1)
  simp only [Economy.stationary] at hna
  rw [eq_div_iff hRpos.ne'] at hna
  rw [← hR]
  have hGt := pow_pos hG t
  simp only [p]
  rw [pow_succ]
  field_simp
  linarith

/-- **A solution of the system gives an equilibrium**, with `K_t = G^t k_t`,
`P_t = G^t p_t`, `R_t = f'(k_t)`, `w_t = ω(k_t)`, and `s_t = s(w_t, R_{t+1})`. -/
noncomputable def ofSystemPath (hc : SystemContext U F G s) {k p : ℕ → ℝ}
    (h : IsSystemPath F G s D K₀ k p) : ReducedEquilibrium (Economy.stationary U F G D) K₀ where
  P := fun t => G ^ t * p t
  R := fun t => perWorker' F (k t)
  w := fun t => wageFn F (k t)
  s := fun t => s (wageFn F (k t)) (perWorker' F (k (t + 1)))
  K := fun t => G ^ t * k t
  P_nonneg := fun t => mul_nonneg (pow_pos hc.hG t).le (h.p_nonneg t)
  R_pos := fun t => hc.tech.neo.perWorker'_pos (h.k_pos t)
  w_pos := fun t => hc.tech.neo.wageFn_pos (h.k_pos t)
  K_nonneg := fun t => mul_nonneg (pow_pos hc.hG t).le (h.k_pos t).le
  K_zero := by simp [h.k_zero]
  saving := fun t => hc.saving.optimal _ _ (hc.tech.neo.wageFn_pos (h.k_pos t))
    (hc.tech.neo.perWorker'_pos (h.k_pos (t + 1)))
  profitMax := fun t => by
    have hGt := pow_pos hc.hG t
    have hK : 0 < G ^ t * k t := mul_pos hGt (h.k_pos t)
    have hm := hc.tech.neo.maximizesProfit hK hGt
    rw [hc.tech.neo.partialK_eq_perWorker' hK hGt, hc.tech.neo.partialL_eq_wageFn hK hGt,
      mul_div_cancel_left₀ _ hGt.ne'] at hm
    exact hm
  noArb := fun t => by
    have hGt := pow_pos hc.hG t
    have hG := hc.hG
    have hR := hc.tech.neo.perWorker'_pos (h.k_pos (t + 1))
    have hps := h.p_succ t
    simp only [Economy.stationary]
    rw [eq_div_iff hR.ne', hps, pow_succ]
    field_simp
    ring
  clear := fun t => by
    have hG := hc.hG
    have hr := (hc.resid_g (h.mem t))
    rw [← h.k_succ t] at hr
    simp only [gResid] at hr
    simp only [Economy.stationary, pow_succ]
    linear_combination (-G ^ t) * hr

theorem ofSystemPath_k (hc : SystemContext U F G s) {k p : ℕ → ℝ}
    (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : (ofSystemPath hc h).k t = k t := by
  simp only [ReducedEquilibrium.k, ofSystemPath]
  field_simp [(pow_pos hc.hG t).ne']

theorem ofSystemPath_p (hc : SystemContext U F G s) {k p : ℕ → ℝ}
    (h : IsSystemPath F G s D K₀ k p) (t : ℕ) : (ofSystemPath hc h).p t = p t := by
  simp only [ReducedEquilibrium.p, ofSystemPath]
  field_simp [(pow_pos hc.hG t).ne']

end ReducedEquilibrium

/-- **Equilibrium ⇔ system.** In the stationary economy, an equilibrium exists if and only
if the system has a solution. -/
theorem nonempty_equilibrium_iff_systemPath {D : ℕ → ℝ} {K₀ : ℝ} (hc : SystemContext U F G s)
    (hD : ∀ t, 0 ≤ D t) (hK₀ : 0 < K₀) :
    Nonempty (Equilibrium (Economy.stationary U F G D) K₀) ↔
      ∃ k p, IsSystemPath F G s D K₀ k p := by
  have hE := Economy.stationary_standing hc.hG hc.utility hc.tech.neo hD
  rw [nonempty_equilibrium_iff hE]
  constructor
  · rintro ⟨r⟩; exact ⟨_, _, r.isSystemPath hc hK₀⟩
  · rintro ⟨k, p, h⟩; exact ⟨ReducedEquilibrium.ofSystemPath hc h⟩

end Tirole.JET
