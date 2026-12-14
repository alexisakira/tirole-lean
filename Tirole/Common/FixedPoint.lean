module

public import Mathlib

@[expose] public section

/-!
# A zero theorem on boxes (Poincaré–Miranda)

Let `H` be continuous on a box `∏ [lo_i, hi_i] ⊂ ℝⁿ`. If `H_i > 0` on the face `x_i = hi_i`
and `H_i < 0` on the face `x_i = lo_i`, then `H` has a zero in the box.

The JET paper proves this step with Brouwer's theorem (proof of the truncated-economy lemma: the map sending
`x` to the projection of `x - H(x)` onto the box has a fixed point). Mathlib has no Brouwer
theorem yet, so here we only state the property. The existence proof takes it as an
explicit input, and the input will be discharged once Brouwer is available.
-/

namespace Tirole

/-- The Poincaré–Miranda property for boxes in `ℝⁿ`. -/
def BoxZeroTheorem : Prop :=
  ∀ (n : ℕ) (lo hi : Fin n → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
    (∀ i, lo i < hi i) →
    ContinuousOn H (Set.Icc lo hi) →
    (∀ x ∈ Set.Icc lo hi, ∀ i, x i = hi i → 0 < H x i) →
    (∀ x ∈ Set.Icc lo hi, ∀ i, x i = lo i → H x i < 0) →
    ∃ x ∈ Set.Icc lo hi, H x = 0

end Tirole
