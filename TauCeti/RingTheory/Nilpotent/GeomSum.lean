/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Geometric sums of unipotent elements

Let `x` be a unipotent element of a ring, that is, `x - 1` is nilpotent. Every power `x ^ n` is
again unipotent, because `x ^ n - 1 = (∑ i < n, x ^ i) * (x - 1)` and the two factors commute.
If moreover `n` is a unit, the geometric sum `∑ i < n, x ^ i` is a unit: it is `n` plus the
nilpotent element `∑ i < n, (x ^ i - 1)`. Consequently `x ^ n - 1` is a unit multiple of `x - 1`,
and a vector of a module is fixed by `x ^ n` exactly when it is fixed by `x`.

This is how a unipotent operator is detected from a power of it lying in a subgroup of index
prime to the characteristic, for instance the square of an inertia element of a Galois group in
odd characteristic.

The unit hypothesis cannot be dropped: in characteristic two the unipotent transvection
`!![1, 1; 0, 1]` has square `1`, which fixes every vector, while the transvection fixes only a
line.

## Main results

* `Units.isNilpotent_conj_sub_one_iff`: a conjugate of a unit is unipotent if and only if
  the unit is unipotent.
* `IsNilpotent.isNilpotent_pow_sub_one`: a power of a unipotent element is unipotent.
* `IsNilpotent.isUnit_geom_sum`: the geometric sum `∑ i < n, x ^ i` of a unipotent `x` is a unit
  when `n` is a unit.
* `IsNilpotent.pow_smul_eq_self_iff`: if `x` is unipotent and `n` is a unit, then `x ^ n` and `x`
  have the same fixed vectors.
-/

public section

open Finset

namespace IsNilpotent

variable {A : Type*} [Ring A] {x : A}

/-- Every power of a unipotent element is unipotent. -/
theorem isNilpotent_pow_sub_one (hx : IsNilpotent (x - 1)) (n : ℕ) :
    IsNilpotent (x ^ n - 1) := by
  rw [← geom_sum_mul]
  exact (Commute.sum_left _ _ _ fun i _ ↦
    (Commute.pow_self x i).sub_right (Commute.one_right _)).isNilpotent_mul_left hx

/-- If `x` is unipotent and `n` is a unit, the geometric sum `∑ i < n, x ^ i` is a unit. -/
theorem isUnit_geom_sum (hx : IsNilpotent (x - 1)) {n : ℕ} (hn : IsUnit (n : A)) :
    IsUnit (∑ i ∈ range n, x ^ i) := by
  have hnil : IsNilpotent (∑ i ∈ range n, (x ^ i - 1)) :=
    Commute.isNilpotent_sum (fun i _ ↦ hx.isNilpotent_pow_sub_one i) fun i j _ _ ↦
      ((Commute.pow_pow_self x i j).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have heq : ∑ i ∈ range n, x ^ i = n + ∑ i ∈ range n, (x ^ i - 1) := by
    simp [sum_sub_distrib]
  rw [heq]
  exact hnil.isUnit_add_left_of_commute hn (Nat.cast_commute n _).symm

/-- If `x` is unipotent and `n` is a unit, a vector is fixed by `x ^ n` exactly when it is fixed
by `x`. -/
theorem pow_smul_eq_self_iff {M : Type*} [AddCommGroup M] [Module A M]
    (hx : IsNilpotent (x - 1)) {n : ℕ} (hn : IsUnit (n : A)) (m : M) :
    x ^ n • m = m ↔ x • m = m := by
  have h (y : A) : y • m = m ↔ (y - 1) • m = 0 := by rw [sub_smul, one_smul, sub_eq_zero]
  rw [h, h, ← geom_sum_mul, mul_smul]
  exact (hx.isUnit_geom_sum hn).smul_eq_zero

end IsNilpotent

/-- A conjugate of a unit is unipotent if and only if the unit is unipotent. -/
@[simp]
theorem Units.isNilpotent_conj_sub_one_iff {A : Type*} [Ring A] (v w : Aˣ) :
    IsNilpotent ((v : A) * w * (v⁻¹ : Aˣ) - 1) ↔ IsNilpotent ((w : A) - 1) := by
  have conj (v w : Aˣ) (h : IsNilpotent ((w : A) - 1)) :
      IsNilpotent ((v : A) * w * (v⁻¹ : Aˣ) - 1) := by
    simpa [ConjAct.units_smul_def, smul_sub] using
      h.map (MulSemiringAction.toRingHom (ConjAct Aˣ) A (ConjAct.toConjAct v))
  exact ⟨fun h ↦ by simpa [mul_assoc] using conj v⁻¹ (v * w * v⁻¹) (by simpa using h), conj v w⟩
