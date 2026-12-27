/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
# Continuous affine equivalences: translations

Evaluation and inversion lemmas for Mathlib's `ContinuousAffineEquiv.constVAdd`, the translation
`p ↦ v +ᵥ p` of a topological affine space as a continuous affine equivalence.

## Main results

* `ContinuousAffineEquiv.coe_constVAdd`: the underlying map is `p ↦ v +ᵥ p`.
* `ContinuousAffineEquiv.constVAdd_symm`: the inverse is the translation by `-v`.
-/

public section

namespace ContinuousAffineEquiv

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [TopologicalSpace P] [ContinuousConstVAdd V P]

/-- The continuous affine equivalence `constVAdd k P v` is translation by `v`. -/
@[simp]
theorem coe_constVAdd (v : V) : ⇑(constVAdd k P v) = (v +ᵥ ·) := by
  rw [← coe_coe, constVAdd_coe]
  exact funext (AffineEquiv.constVAdd_apply k P v)

/-- The inverse of translation by `v` is translation by `-v`. -/
@[simp]
theorem constVAdd_symm (v : V) : (constVAdd k P v).symm = constVAdd k P (-v) := by
  ext p
  rw [symm_apply_eq]
  simp

end ContinuousAffineEquiv
