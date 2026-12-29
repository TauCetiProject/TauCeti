/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Density of the positive real numbers in `[0, ∞]`

The positive real numbers are dense in `[0, ∞]`. So an equality or an inequality between continuous
functions on `[0, ∞]` need only be checked on `(0, ∞)`.
-/

public section

open Set
open scoped ENNReal

namespace ENNReal

/-- The positive real numbers in `[0, ∞]` are the points of the interval `(0, ∞)`. -/
theorem image_ofReal_Ioi_zero : ENNReal.ofReal '' Ioi 0 = Ioo 0 ∞ := by
  rw [← NNReal.coe_zero, ← NNReal.image_coe_Ioi, image_image]
  simp only [ofReal_coe_nnreal, image_coe_Ioi, coe_zero]

/-- The set `(0, ∞)` of the positive real numbers is dense in `[0, ∞]`. By
`ENNReal.image_ofReal_Ioi_zero`, this is also the density of the interval `Ioo 0 ∞`. -/
theorem dense_image_ofReal_Ioi : Dense (ENNReal.ofReal '' Ioi 0) := by
  rw [image_ofReal_Ioi_zero, dense_iff_closure_eq, closure_Ioo zero_ne_top]
  exact eq_univ_of_forall fun x ↦ ⟨zero_le, le_top⟩

end ENNReal
