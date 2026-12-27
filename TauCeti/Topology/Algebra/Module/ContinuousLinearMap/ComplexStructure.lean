/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Continuous linear endomorphisms squaring to `-1`

A continuous linear endomorphism `T` with `T ∘ T = -id`, such as a linear complex structure, sends
`T (T w)` to `-w`. This complements
`ContinuousLinearMap.mul_self_eq_neg_one_iff_comp_eq_neg_id`, which translates `T * T = -1` in the
ring of endomorphisms into the composite form used here.

## Main results

* `ContinuousLinearMap.apply_apply_eq_neg_of_comp_eq_neg_id`: `T ∘ T = -id` gives
  `T (T w) = -w`.
-/

public section

namespace ContinuousLinearMap

/-- A continuous linear endomorphism `T` with `T ∘ T = -id` sends `T (T w)` to `-w`. -/
theorem apply_apply_eq_neg_of_comp_eq_neg_id {R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M] {T : M →L[R] M}
    (h : T.comp T = -ContinuousLinearMap.id R M) (w : M) : T (T w) = -w := by
  simpa using DFunLike.congr_fun h w

end ContinuousLinearMap
