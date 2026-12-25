/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.ProjIcc

/-!
# Rotations of the unit interval

For `u, t` in the unit interval `I = [0, 1]`, `unitInterval.rotate u t` is the fractional part
`{u + t}`. For fixed `u` this is the rotation by `u` of the circle `ℝ / ℤ`, read in the
representatives `[0, 1)`. It is not continuous on `I`, but a loop, that is a function `f` on `I`
with `f 0 = f 1`, does not see the jump: `t ↦ f (rotate u t)` is the loop `f` started at the time
`u`. It equals `f (u + t)` as long as `u + t ≤ 1`, and `f (u + t - 1)` from then on, and it is
continuous when `f` is.

## Main declarations

* `unitInterval.rotate u t`: the fractional part `{u + t}`, as a point of `I`.
* `unitInterval.rotate_assoc`: `{{u + v} + t} = {u + {v + t}}`.
* `unitInterval.apply_rotate_of_add_le_one`, `unitInterval.apply_rotate_of_one_le_add`: the values
  of a rotated loop before and after it passes the time `1`.
* `unitInterval.range_comp_rotate`: a rotated loop has the same range as the loop.
* `Continuous.comp_rotate`: a rotated continuous loop is continuous, jointly in the loop, the
  rotation and the time.
-/

public section

open Set

namespace unitInterval

/-- The rotation of `[0, 1]` by `u`: `rotate u t` is the fractional part `{u + t}`. -/
noncomputable def rotate (u t : I) : I :=
  ⟨Int.fract ((u : ℝ) + t), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The value of `rotate u t` is the fractional part of `u + t`. -/
@[simp]
theorem coe_rotate (u t : I) : (rotate u t : ℝ) = Int.fract ((u : ℝ) + t) :=
  (rfl)

/-- `rotate u t` is symmetric in `u` and `t`. -/
theorem rotate_comm (u t : I) : rotate u t = rotate t u :=
  Subtype.ext <| by rw [coe_rotate, coe_rotate, add_comm]

/-- `rotate` is associative: rotating by `v` and then by `u` is rotating by `rotate u v`. -/
theorem rotate_assoc (u v t : I) : rotate (rotate u v) t = rotate u (rotate v t) :=
  Subtype.ext <| by
    simp only [coe_rotate, Int.fract_fract_add, Int.fract_add_fract, add_assoc]

variable {X : Type*} {f : I → X}

/-- Until it passes the time `1`, a loop `f` rotated by `u` takes the value `f (u + t)` at `t`. -/
theorem apply_rotate_of_add_le_one (hf : f 0 = f 1) {u t : I} (h : (u : ℝ) + t ≤ 1) :
    f (rotate u t) = f ⟨u + t, add_nonneg (nonneg u) (nonneg t), h⟩ := by
  rcases h.lt_or_eq with h1 | h1
  · congr 1
    refine Subtype.ext ?_
    rw [coe_rotate]
    exact Int.fract_eq_self.2 ⟨add_nonneg (nonneg u) (nonneg t), h1⟩
  · have h0 : rotate u t = 0 := Subtype.ext (by simp [h1])
    have h1' : (⟨u + t, add_nonneg (nonneg u) (nonneg t), h⟩ : I) = 1 := Subtype.ext h1
    rw [h0, h1', hf]

/-- Once it has passed the time `1`, a loop `f` rotated by `u` takes the value `f (u + t - 1)` at
`t`. -/
theorem apply_rotate_of_one_le_add (hf : f 0 = f 1) {u t : I} (h : 1 ≤ (u : ℝ) + t) :
    f (rotate u t) = f ⟨u + t - 1, sub_nonneg.2 h,
      sub_le_iff_le_add.2 (add_le_add (le_one u) (le_one t))⟩ := by
  rcases (add_le_add (le_one u) (le_one t)).lt_or_eq with h2 | h2
  · congr 1
    refine Subtype.ext ?_
    rw [coe_rotate, ← Int.fract_sub_one]
    exact Int.fract_eq_self.2 ⟨sub_nonneg.2 h, by linarith⟩
  · have h0 : rotate u t = 0 := Subtype.ext (by simp [h2, one_add_one_eq_two])
    have h1 : (⟨u + t - 1, sub_nonneg.2 h,
        sub_le_iff_le_add.2 (add_le_add (le_one u) (le_one t))⟩ : I) = 1 :=
      Subtype.ext (by simp [h2])
    rw [h0, h1, hf]

/-- A loop rotated by `u` starts at the time `u`. -/
theorem apply_rotate_zero_right (hf : f 0 = f 1) (u : I) : f (rotate u 0) = f u := by
  rw [apply_rotate_of_add_le_one hf (by simp [le_one u])]
  simp

/-- A loop rotated by `0` is the loop itself. -/
theorem apply_rotate_zero_left (hf : f 0 = f 1) (t : I) : f (rotate 0 t) = f t := by
  rw [rotate_comm, apply_rotate_zero_right hf]

/-- A loop rotated by `u` ends at the time `u`. -/
theorem apply_rotate_one_right (hf : f 0 = f 1) (u : I) : f (rotate u 1) = f u := by
  rw [apply_rotate_of_one_le_add hf (by simp [nonneg u])]
  simp

/-- A loop rotated by `u` has the same range as the loop. -/
theorem range_comp_rotate (hf : f 0 = f 1) (u : I) : range (fun t ↦ f (rotate u t)) = range f := by
  refine Subset.antisymm (range_subset_iff.2 fun t ↦ mem_range_self _)
    (range_subset_iff.2 fun s ↦ ?_)
  rcases le_total u s with hus | hsu
  · refine ⟨⟨s - u, sub_nonneg.2 hus, by linarith [le_one s, nonneg u]⟩, ?_⟩
    simp only
    rw [apply_rotate_of_add_le_one hf (by simp [le_one s])]
    simp
  · refine ⟨⟨s - u + 1, by linarith [nonneg s, le_one u],
      by linarith [Subtype.coe_le_coe.2 hsu]⟩, ?_⟩
    simp only
    rw [apply_rotate_of_one_le_add hf (by simp only; linarith [nonneg s])]
    congr 1
    exact Subtype.ext (by simp only; ring)

end unitInterval

open unitInterval

/-- The rotations of a continuous family of loops are continuous, jointly in the parameter of the
family, the rotation and the time. -/
theorem Continuous.comp_rotate {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → I → X} (h : Continuous (Function.uncurry f)) (hf : ∀ y, f y 0 = f y 1) :
    Continuous fun p : Y × I × I ↦ f p.1 (rotate p.2.1 p.2.2) := by
  have hc : Continuous
      (Function.uncurry fun (p : Y × I × I) x ↦ f p.1 (projIcc 0 1 zero_le_one x)) :=
    h.comp (continuous_fst.fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  have := hc.continuousOn.comp_fract (s := fun p : Y × I × I ↦ (p.2.1 : ℝ) + p.2.2)
    (by fun_prop) (by simp [hf])
  simpa only [← coe_rotate, projIcc_val] using this
