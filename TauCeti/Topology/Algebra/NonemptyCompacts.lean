/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Mathlib.Topology.Sets.Compacts

/-!
# Translates of nonempty compact sets

This file defines the shift map `(x, K) ↦ K + x` on pairs of a point and a nonempty compact
subset of a topological space with continuous addition, and records how it composes and that it
is the image map of a continuous affine translation.

## Main definitions

* `TopologicalSpace.NonemptyCompacts.shift`: the shift map `(x, K) ↦ K + x`.

## Main results

* `TopologicalSpace.NonemptyCompacts.coe_shift`: the carrier of `K + x` is the image of `K` under
  `y ↦ y + x`.
* `TopologicalSpace.NonemptyCompacts.shift_shift` and
  `TopologicalSpace.NonemptyCompacts.shift_zero`: shifting by `y` and then by `x` is shifting by
  `y + x`, and shifting by `0` does nothing.
* `TopologicalSpace.NonemptyCompacts.mem_shift` and
  `TopologicalSpace.NonemptyCompacts.mem_interior_shift`: `z` lies in `K + x`, respectively in its
  interior, exactly when `z - x` lies in `K`, respectively in its interior.
* `TopologicalSpace.NonemptyCompacts.shift_eq_map_constVAdd`: translating a nonempty compact set
  is taking its image under a continuous affine translation.
-/

public section

open Set

namespace TopologicalSpace.NonemptyCompacts

variable {E : Type*} [Add E] [TopologicalSpace E] [ContinuousAdd E]

/-- The shift map `(x, K) ↦ K + x` on pairs of a point and a nonempty compact set. -/
def shift (p : E × NonemptyCompacts E) : NonemptyCompacts E :=
  p.2.map (· + p.1) (continuous_add_const p.1)

/-- The defining formula of `NonemptyCompacts.shift`. -/
theorem shift_def (p : E × NonemptyCompacts E) :
    shift p = p.2.map (· + p.1) (continuous_add_const p.1) :=
  (rfl)

/-- The carrier of `shift (x, K)` is the image of `K` under `y ↦ y + x`. -/
@[simp]
theorem coe_shift (p : E × NonemptyCompacts E) :
    (shift p : Set E) = (· + p.1) '' (p.2 : Set E) := by
  rw [shift_def, coe_map]

/-- Shifting by `y` and then by `x` is shifting by `y + x`. -/
@[simp]
theorem shift_shift {E : Type*} [AddSemigroup E] [TopologicalSpace E] [ContinuousAdd E] (x y : E)
    (K : NonemptyCompacts E) : shift (x, shift (y, K)) = shift (y + x, K) := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, image_image, add_assoc]

/-- Shifting by `0` does nothing. -/
@[simp]
theorem shift_zero {E : Type*} [AddZeroClass E] [TopologicalSpace E] [ContinuousAdd E]
    (K : NonemptyCompacts E) : shift ((0 : E), K) = K := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, add_zero, image_id']

/-- The translate `K + x` of a nonempty compact set is its image under the continuous affine
equivalence `y ↦ x + y`, for any ring of scalars `k`. -/
theorem shift_eq_map_constVAdd (k : Type*) {E : Type*} [Ring k] [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [ContinuousAdd E] (x : E) (K : NonemptyCompacts E) :
    shift (x, K) = K.map (ContinuousAffineEquiv.constVAdd k E x)
      (ContinuousAffineEquiv.constVAdd k E x).continuous := by
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, coe_map]
  refine image_congr fun y _ ↦ ?_
  simp [← ContinuousAffineEquiv.coe_coe, ContinuousAffineEquiv.constVAdd_coe, add_comm]

/-- A point `z` lies in the translate `K + x` exactly when `z - x` lies in `K`. -/
@[simp]
theorem mem_shift {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    {x z : E} {K : NonemptyCompacts E} : z ∈ shift (x, K) ↔ z - x ∈ K := by
  rw [← SetLike.mem_coe, coe_shift, image_add_right, mem_preimage, SetLike.mem_coe, sub_eq_add_neg]

/-- A point `z` is interior to the translate `K + x` exactly when `z - x` is interior to `K`. -/
@[simp↓]
theorem mem_interior_shift {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    {x z : E} {K : NonemptyCompacts E} :
    z ∈ interior (shift (x, K) : Set E) ↔ z - x ∈ interior (K : Set E) := by
  rw [coe_shift, ← Homeomorph.coe_addRight, ← (Homeomorph.addRight x).image_interior,
    Homeomorph.image_eq_preimage_symm, Homeomorph.addRight_symm, mem_preimage,
    Homeomorph.coe_addRight, sub_eq_add_neg]

end TopologicalSpace.NonemptyCompacts
