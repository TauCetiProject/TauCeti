/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Idempotent
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Degeneration of an algebra along an idempotent

Let `P` be an idempotent of an algebra `R` over a commutative ring `k`. The elements `a` with
`P * a * P = a * P` form a subalgebra: they are the elements that preserve the range of `P`. On
this subalgebra the maps `a ↦ a + s • (P * a - a * P)` are algebra homomorphisms into `R`, and for
`s = t - 1` with `t` a unit of `k` they are conjugation by `1 + (t - 1) • P`. At `s = -1` the
map is the projection `a ↦ a - (P * a - a * P)` onto the block-diagonal part.

## Main definitions

* `IsIdempotentElem.invariantSubalgebra`: the subalgebra of `a` with `P * a * P = a * P`.
* `IsIdempotentElem.degenerationHom`: the algebra homomorphism `a ↦ a + s • (P * a - a * P)` on
  this subalgebra.
* `IsIdempotentElem.scaleRange`: the unit `1 + (t - 1) • P` for a unit `t` of `k`.

## Main results

* `IsIdempotentElem.scaleRange_mul_mul_inv`: conjugation of `a` by `scaleRange t` is
  `a + (t - 1) • (P * a - a * P)` when `P * a * P = a * P`.
* `IsIdempotentElem.scaleRange_mul_mul_inv_eq_degenerationHom`: this conjugation is
  `degenerationHom (t - 1)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Chapter VIII.
-/

public section

namespace IsIdempotentElem

section Semiring

variable {R : Type*} [Semiring R] {P : R}

/-- The elements `a` with `P * a * P = a * P`, that is, the elements that preserve the range
of the idempotent `P`, form a subalgebra. -/
def invariantSubalgebra (k : Type*) [CommSemiring k] [Algebra k R] (hP : IsIdempotentElem P) :
    Subalgebra k R where
  carrier := {a | P * a * P = a * P}
  mul_mem' {a b} ha hb := by
    have ha : P * a * P = a * P := ha
    have hb : P * b * P = b * P := hb
    change P * (a * b) * P = a * b * P
    calc P * (a * b) * P = P * a * (b * P) := by simp only [mul_assoc]
      _ = P * a * (P * b * P) := by rw [hb]
      _ = (P * a * P) * b * P := by simp only [mul_assoc]
      _ = a * P * b * P := by rw [ha]
      _ = a * (P * b * P) := by simp only [mul_assoc]
      _ = a * (b * P) := by rw [hb]
      _ = a * b * P := by rw [mul_assoc]
  one_mem' := by
    change P * 1 * P = 1 * P
    simp [hP.eq]
  add_mem' {a b} ha hb := by
    have ha : P * a * P = a * P := ha
    have hb : P * b * P = b * P := hb
    change P * (a + b) * P = (a + b) * P
    rw [mul_add, add_mul, ha, hb, add_mul]
  zero_mem' := by
    change P * 0 * P = 0 * P
    simp
  algebraMap_mem' r := by
    change P * algebraMap _ R r * P = algebraMap _ R r * P
    rw [← Algebra.commutes r P, mul_assoc, hP.eq]

variable {k : Type*} [CommSemiring k] [Algebra k R]

/-- Membership in `invariantSubalgebra` is the equation `P * a * P = a * P`. -/
@[simp]
theorem mem_invariantSubalgebra_iff (hP : IsIdempotentElem P) {a : R} :
    a ∈ hP.invariantSubalgebra k ↔ P * a * P = a * P :=
  Iff.rfl

end Semiring

section Ring

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {P : R}

/-- For `a` and `b` with `P * a * P = a * P` and `P * b * P = b * P`, the elements
`a + s • (P * a - a * P)` multiply like `a` and `b`. -/
private theorem deform_mul (hP : IsIdempotentElem P) {a b : R} (ha : P * a * P = a * P)
    (hb : P * b * P = b * P) (s : k) :
    a * b + s • (P * (a * b) - a * b * P) =
      (a + s • (P * a - a * P)) * (b + s • (P * b - b * P)) := by
  have hz : (P * a - a * P) * P = 0 := by
    rw [sub_mul, ha, mul_assoc, hP.eq, sub_self]
  have hi : P * (P * b - b * P) = P * b - b * P := by
    rw [mul_sub, ← mul_assoc, hP.eq, ← mul_assoc, hb]
  have h0 : (P * a - a * P) * (P * b - b * P) = 0 :=
    calc (P * a - a * P) * (P * b - b * P)
        = (P * a - a * P) * (P * (P * b - b * P)) := by rw [hi]
      _ = ((P * a - a * P) * P) * (P * b - b * P) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hz, zero_mul]
  have hd : P * (a * b) - a * b * P = a * (P * b - b * P) + (P * a - a * P) * b := by
    noncomm_ring
  rw [hd]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h0, smul_zero, add_zero,
    smul_add]
  abel

/-- The algebra homomorphism `a ↦ a + s • (P * a - a * P)` on the elements of `R` that preserve
the range of the idempotent `P`. -/
def degenerationHom (hP : IsIdempotentElem P) (s : k) :
    hP.invariantSubalgebra k →ₐ[k] R where
  toFun a := a.val + s • (P * a.val - a.val * P)
  map_one' := by simp
  map_mul' x y := by
    simp only [Subalgebra.coe_mul]
    exact deform_mul hP ((mem_invariantSubalgebra_iff hP).1 x.property)
      ((mem_invariantSubalgebra_iff hP).1 y.property) s
  map_zero' := by simp
  map_add' x y := by
    simp only [Subalgebra.coe_add, mul_add, add_mul, smul_sub, smul_add]
    abel
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The value of `degenerationHom` at an element `a`. -/
@[simp]
theorem degenerationHom_apply (hP : IsIdempotentElem P) (s : k) (a : hP.invariantSubalgebra k) :
    hP.degenerationHom s a = a.val + s • (P * a.val - a.val * P) :=
  (rfl)

/-- At `s = 0` the homomorphism is the inclusion of the subalgebra. -/
@[simp]
theorem degenerationHom_zero (hP : IsIdempotentElem P) :
    hP.degenerationHom (0 : k) = (hP.invariantSubalgebra k).val :=
  AlgHom.ext fun a => by simp

/-- The homomorphism is affine in the parameter: increasing it by `t` adds
`t • (P * a - a * P)`. -/
theorem degenerationHom_add_apply (hP : IsIdempotentElem P) (s t : k)
    (a : hP.invariantSubalgebra k) :
    hP.degenerationHom (s + t) a =
      hP.degenerationHom s a + t • (P * a.val - a.val * P) := by
  simp only [degenerationHom_apply, add_smul]
  abel

/-- The product of two elements `1 + (x - 1) • P` and `1 + (y - 1) • P` is `1 + (x * y - 1) • P`
when `P` is idempotent. -/
private theorem one_add_smul_mul_one_add_smul (hP : IsIdempotentElem P) (x y : k) :
    (1 + (x - 1) • P) * (1 + (y - 1) • P) = 1 + (x * y - 1) • P := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP.eq]
  module

/-- The unit `1 + (t - 1) • P` of `R`, for a unit `t` of `k`. Its inverse is
`1 + (t⁻¹ - 1) • P`. -/
def scaleRange (hP : IsIdempotentElem P) (t : kˣ) : Rˣ where
  val := 1 + ((t : k) - 1) • P
  inv := 1 + (((t⁻¹ : kˣ) : k) - 1) • P
  val_inv := by
    rw [one_add_smul_mul_one_add_smul hP]
    simp
  inv_val := by
    rw [one_add_smul_mul_one_add_smul hP]
    simp

/-- The value of `scaleRange`. -/
@[simp]
theorem coe_scaleRange (hP : IsIdempotentElem P) (t : kˣ) :
    (hP.scaleRange t : R) = 1 + ((t : k) - 1) • P :=
  (rfl)

/-- Conjugation by `1 + (t - 1) • P` of an element `a` with `P * a * P = a * P` is
`a + (t - 1) • (P * a - a * P)`. -/
theorem scaleRange_mul_mul_inv (hP : IsIdempotentElem P) (t : kˣ) {a : R}
    (ha : a ∈ hP.invariantSubalgebra k) :
    (hP.scaleRange t : R) * a * ↑(hP.scaleRange t)⁻¹ =
      a + ((t : k) - 1) • (P * a - a * P) := by
  have ha : P * a * P = a * P := ha
  have h : (hP.scaleRange t : R) * a =
      (a + ((t : k) - 1) • (P * a - a * P)) * (hP.scaleRange t : R) := by
    rw [coe_scaleRange, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm,
      add_mul, smul_mul_assoc, sub_mul, ha, mul_assoc, hP.eq, sub_self, smul_zero, add_zero,
      smul_sub]
    abel
  rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- Conjugation by `1 + (t - 1) • P` on the subalgebra of `invariantSubalgebra` is
`degenerationHom (t - 1)`. -/
theorem scaleRange_mul_mul_inv_eq_degenerationHom (hP : IsIdempotentElem P) (t : kˣ)
    (a : hP.invariantSubalgebra k) :
    (hP.scaleRange t : R) * a.val * ↑(hP.scaleRange t)⁻¹ =
      hP.degenerationHom ((t : k) - 1) a :=
  scaleRange_mul_mul_inv hP t a.property

end Ring

end IsIdempotentElem
