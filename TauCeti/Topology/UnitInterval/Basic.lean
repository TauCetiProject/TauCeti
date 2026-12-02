/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# Basic constructions on the unit interval

Elementary maps and lemmas for the unit interval `I = Set.Icc (0 : ℝ) 1` and, more generally, for
the unit intervals `Set.Icc (0 : R) 1`, `Set.Ioc (0 : R) 1` and `Set.Ioo (0 : R) 1` of an ordered
ring `R`, whose algebraic structure Mathlib provides in
`Mathlib.Algebra.Order.Interval.Set.Instances`:

* The tent map `TauCeti.tent : Icc 0 1 → Icc 0 1`, `t ↦ min (2 t) (2 - 2 t)`, which rises linearly
  from `0` to `1` on `[0, 1 / 2]` and falls back to `0` on `[1 / 2, 1]`, together with its value
  formula, continuity, and endpoint values.
* The endpoint `1` of `(0, 1]` maps to the endpoint `1` of `[0, 1]`.
* The orientation-reversing involution `t ↦ 1 - t` on `(0, 1)`, counterpart to
  `unitInterval.symmHomeomorph`, and its compatibility with `unitInterval.symm` for `R = ℝ`.

## Main declarations

* `TauCeti.tent`: the tent map `t ↦ min (2 t) (2 - 2 t)` on `Set.Icc (0 : R) 1`.
* `TauCeti.coe_tent`, `TauCeti.continuous_tent`, `TauCeti.tent_zero`, `TauCeti.tent_one`: the
  coercion formula, continuity, and vanishing at `0` and `1` of `TauCeti.tent`.
* `TauCeti.inclusion_Ioc_Icc_one`: the endpoint `1` of `(0, 1]` maps to `1 : Set.Icc (0 : R) 1`.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_iooSymmHomeomorph`, `TauCeti.iooSymmHomeomorph_symm`: the
  orientation-reversing involutive homeomorphism `t ↦ 1 - t` on `Set.Ioo (0 : R) 1`, for an
  ordered additive group with one `R` in which subtraction is continuous.
* `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`: for `R = ℝ`, `TauCeti.iooSymmHomeomorph` agrees
  with `unitInterval.symm` under the inclusion `(0, 1) ↪ [0, 1]`.
-/

public section

open Set
open scoped unitInterval

namespace TauCeti

section Tent

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- The tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval, which rises from `0` to `1` on
`[0, 1/2]` and falls back to `0` on `[1/2, 1]`. -/
def tent (t : Icc (0 : R) 1) : Icc (0 : R) 1 :=
  ⟨min (2 * t) (2 - 2 * t),
    le_min (mul_nonneg zero_le_two t.property.1)
      (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two t.property.2)),
    min_le_iff.2 <| (le_total (2 * t : R) 1).imp id fun h ↦
      sub_le_iff_le_add'.2 <| one_add_one_eq_two.symm.trans_le <| add_le_add_left h 1⟩

/-- The value of `TauCeti.tent t` is `min (2 t) (2 - 2 t)`. -/
@[simp]
theorem coe_tent (t : Icc (0 : R) 1) : (tent t : R) = min (2 * (t : R)) (2 - 2 * t) := (rfl)

/-- The tent map on the unit interval is continuous. -/
@[fun_prop]
theorem continuous_tent [TopologicalSpace R] [ContinuousMul R] [ContinuousSub R]
    [OrderClosedTopology R] :
    Continuous (tent (R := R)) := by
  unfold tent
  fun_prop

/-- The tent map vanishes at `0`. -/
@[simp]
theorem tent_zero : tent (0 : Icc (0 : R) 1) = 0 := by
  ext
  simp

/-- The tent map vanishes at `1`. -/
@[simp]
theorem tent_one : tent (1 : Icc (0 : R) 1) = 0 := by
  ext
  norm_num

end Tent

/-- The endpoint `1` of `(0, 1]` maps to `1` under the canonical inclusion `(0, 1] ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioc_Icc_one {R : Type*} [Zero R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] :
    Set.inclusion Ioc_subset_Icc_self (1 : Ioc (0 : R) 1) = (1 : Icc (0 : R) 1) :=
  Subtype.ext Set.Ioc.coe_one

section IooSymm

variable {R : Type*} [AddCommGroupWithOne R] [PartialOrder R] [IsOrderedAddMonoid R]
  [TopologicalSpace R] [ContinuousSub R]

/-- Orientation-reversing homeomorphism `t ↦ 1 - t` on `(0, 1)`. -/
def iooSymmHomeomorph : Ioo (0 : R) 1 ≃ₜ Ioo (0 : R) 1 where
  toFun x := ⟨1 - x, Ioo.one_sub_mem x.property⟩
  invFun x := ⟨1 - x, Ioo.one_sub_mem x.property⟩
  left_inv x := Subtype.ext (sub_sub_cancel 1 (x : R))
  right_inv x := Subtype.ext (sub_sub_cancel 1 (x : R))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of `TauCeti.iooSymmHomeomorph x` is `1 - x`. -/
@[simp]
theorem coe_iooSymmHomeomorph (x : Ioo (0 : R) 1) :
    (iooSymmHomeomorph x : R) = 1 - (x : R) :=
  (rfl)

/-- `iooSymmHomeomorph` is an involution. -/
@[simp]
theorem iooSymmHomeomorph_iooSymmHomeomorph (x : Ioo (0 : R) 1) :
    iooSymmHomeomorph (iooSymmHomeomorph x) = x :=
  Subtype.ext <| by simp

/-- `iooSymmHomeomorph` is its own inverse. -/
@[simp]
theorem iooSymmHomeomorph_symm : (iooSymmHomeomorph (R := R)).symm = iooSymmHomeomorph :=
  Homeomorph.ext fun x ↦
    iooSymmHomeomorph.symm_apply_eq.2 (iooSymmHomeomorph_iooSymmHomeomorph x).symm

end IooSymm

/-- `iooSymmHomeomorph` agrees with `unitInterval.symm` (`σ`) under the canonical inclusion
`(0, 1) ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioo_Icc_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    Set.inclusion Ioo_subset_Icc_self (iooSymmHomeomorph x) =
      σ (Set.inclusion Ioo_subset_Icc_self x) := by
  ext
  simp [unitInterval.coe_symm_eq]

end TauCeti
