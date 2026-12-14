import Gametheory.Brouwer_product
import Tirole.Common.FixedPoint

/-!
# The box zero theorem from Brouwer's fixed point theorem

We prove `BoxZeroTheorem` (Poincaré–Miranda for boxes), following the proof of the truncated-economy lemma in
the JET paper: the map sending `x` to the projection of `x - H(x)` onto the box has a fixed
point by Brouwer, and the sign conditions on the faces force `H(x) = 0`.

Brouwer's theorem for products of simplices (`Brouwer_Product`) is from
https://github.com/math-xmum/Brouwer (MIT license), the Lean development accompanying
"Formalizing Scarf, Brouwer, and Nash in Lean" (ICML 2026). A box is a product of
intervals, and each interval is a 1-simplex.
-/

open Set Gametheory

namespace Tirole

namespace BrouwerBox

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp01 (a : ℝ) : ℝ := max 0 (min 1 a)

lemma clamp01_mem (a : ℝ) : clamp01 a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_of_mem {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) : clamp01 a = a := by
  simp [clamp01, min_eq_right h.2, max_eq_right h.1]

lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

/-- The point `(a, 1 - a)` of the 1-simplex, with `a` clamped to `[0, 1]`. -/
noncomputable def pt (a : ℝ) : finiteSimplex ℝ (Fin 2) :=
  ⟨![clamp01 a, 1 - clamp01 a], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact (clamp01_mem a).1
      · simp; exact (clamp01_mem a).2
    · simp [Fin.sum_univ_two]⟩

lemma continuous_pt : Continuous pt := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_clamp01.congr fun a => rfl
  · exact (continuous_const.sub continuous_clamp01).congr fun a => rfl

lemma pt_apply_zero (a : ℝ) : (pt a).1 0 = clamp01 a := rfl

lemma coord_mem (σ : finiteSimplex ℝ (Fin 2)) : σ.1 0 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := σ.2
  rw [Fin.sum_univ_two] at h1
  have := h0 1
  exact ⟨h0 0, by linarith⟩

end BrouwerBox

open BrouwerBox

/-- **Box zero theorem** (Poincaré–Miranda), proved from Brouwer's theorem. -/
theorem boxZeroTheorem : BoxZeroTheorem := by
  intro n
  -- the case `n = 0` is trivial
  cases n with
  | zero =>
    intro lo hi H hlohi _ _ _
    exact ⟨lo, ⟨le_rfl, fun i => (hlohi i).le⟩, funext fun i => i.elim0⟩
  | succ m =>
    intro lo hi H hlohi hH hup hdown
    let card : Fin (m + 1) → ℕ+ := fun _ => 2
    -- coordinates of the box as points of the simplices
    let fromS : ProductSimplices card → (Fin (m + 1) → ℝ) := fun σ i =>
      lo i + (σ i).1 0 * (hi i - lo i)
    let toS : (Fin (m + 1) → ℝ) → ProductSimplices card := fun x i =>
      pt ((x i - lo i) / (hi i - lo i))
    let G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x i => max (lo i) (min (hi i) (x i - H x i))
    have hfrom_mem : ∀ σ, fromS σ ∈ Icc lo hi := by
      intro σ
      refine ⟨fun i => ?_, fun i => ?_⟩
      · show lo i ≤ lo i + (σ i).1 0 * (hi i - lo i)
        have h0 : 0 ≤ (σ i).1 0 := (coord_mem (σ i)).1
        have := mul_nonneg h0 (sub_nonneg.2 (hlohi i).le)
        linarith
      · show lo i + (σ i).1 0 * (hi i - lo i) ≤ hi i
        have h1 : (σ i).1 0 ≤ 1 := (coord_mem (σ i)).2
        have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (hlohi i).le)
        linarith
    have hfrom_cont : Continuous fromS := by
      apply continuous_pi; intro i
      have : Continuous fun σ : ProductSimplices card => (σ i).1 0 :=
        (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_apply i))
      exact continuous_const.add (this.mul continuous_const)
    have hto_cont : Continuous toS := by
      apply continuous_pi; intro i
      exact continuous_pt.comp (((continuous_apply i).sub continuous_const).div_const _)
    have hfrom_to : ∀ x ∈ Icc lo hi, fromS (toS x) = x := by
      intro x hx
      funext i
      have hd : 0 < hi i - lo i := sub_pos.2 (hlohi i)
      have hmem : (x i - lo i) / (hi i - lo i) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hx.1 i]) hd.le
        · rw [div_le_one hd]; linarith [hx.2 i]
      show lo i + (pt ((x i - lo i) / (hi i - lo i))).1 0 * (hi i - lo i) = x i
      rw [pt_apply_zero, clamp01_of_mem hmem]
      field_simp
      ring
    have hG_mem : ∀ x, G x ∈ Icc lo hi := fun x =>
      ⟨fun i => le_max_left _ _,
        fun i => max_le (hlohi i).le (min_le_left _ _)⟩
    have hHfrom : Continuous fun σ => H (fromS σ) :=
      hH.comp_continuous hfrom_cont hfrom_mem
    have hGfrom : Continuous fun σ => G (fromS σ) := by
      apply continuous_pi; intro i
      exact continuous_const.max (continuous_const.min
        (((continuous_apply i).comp hfrom_cont).sub ((continuous_apply i).comp hHfrom)))
    obtain ⟨σ, hσ⟩ := Brouwer_Product card (fun σ => toS (G (fromS σ)))
      (hto_cont.comp hGfrom)
    set x := fromS σ with hx
    have hxmem : x ∈ Icc lo hi := hfrom_mem σ
    have hGx : G x = x := by
      have := congrArg fromS hσ
      rwa [hfrom_to _ (hG_mem _)] at this
    refine ⟨x, hxmem, funext fun i => ?_⟩
    have hi' := congrFun hGx i
    simp only [G] at hi'
    by_contra hne
    simp only [Pi.zero_apply] at hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- `H x i < 0`: the clamp moves `x i` up, so `x i = hi i`, contradicting `H x i > 0`
      have hx_hi : x i = hi i := by
        by_contra h
        have hlt : x i < hi i := lt_of_le_of_ne (hxmem.2 i) h
        have : min (hi i) (x i - H x i) > x i := lt_min hlt (by linarith)
        have : max (lo i) (min (hi i) (x i - H x i)) > x i :=
          lt_of_lt_of_le this (le_max_right _ _)
        linarith
      have := hup x hxmem i hx_hi
      linarith
    · -- `H x i > 0`: the clamp moves `x i` down, so `x i = lo i`, contradicting `H x i < 0`
      have hx_lo : x i = lo i := by
        by_contra h
        have hgt : lo i < x i := lt_of_le_of_ne (hxmem.1 i) (Ne.symm h)
        have h1 : min (hi i) (x i - H x i) < x i := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have : max (lo i) (min (hi i) (x i - H x i)) < x i := max_lt hgt h1
        linarith
      have := hdown x hxmem i hx_lo
      linarith

end Tirole
