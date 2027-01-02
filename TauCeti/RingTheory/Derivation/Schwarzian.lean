/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.LogDeriv
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.Derivation.Basic

/-!
# The Schwarzian along a derivation

The Schwarzian derivative of a function `f` with invertible derivative depends on `f` only through
`u = f'`:

`{f, t} = f'''/f' - (3/2) (f''/f')² = (u'/u)' - (1/2) (u'/u)²`.

This file defines the right-hand side, `Derivation.schwarzian D u`, for a unit `u` of any
commutative ring `B` in which `2` is invertible, and any derivation `D` of `B`. No
function `f` with `D f = u` is needed. Applied to the derivative of a formal coordinate it is the
inhomogeneous term in the transformation law of projective connections, such as the opers of `PGL₂`.

The composition law `{f ∘ g, t} = {f, g} (g')² + {g, t}` becomes a statement about a ring
homomorphism `σ` that satisfies the chain rule `D' (σ b) = v σ(D b)`, as substitution of `g` does
with `v = g'` (`Derivation.schwarzian_map_mul`).

For analytic functions of a complex variable the Schwarzian is `TauCeti.schwarzian`.

## Main definitions

* `Derivation.schwarzian D u`: the element `D (D u / u) - (1/2) (D u / u)²`.

## Main results

* `Derivation.schwarzian_eq`: the formula `u⁻¹ D² u - (3/2) (u⁻¹ D u)²`.
* `Derivation.schwarzian_map_mul`: the composition law.
* `Derivation.map_schwarzian`: naturality along homomorphisms of differential rings.
* `Derivation.sq_mul_map_iterate_three`: the third derivative of the coefficient of a vector field
  under a change of variable.
* `Derivation.schwarzian_of_val_eq_one_add`: the Schwarzian of `1 + e w`, for a constant `e` with
  `e² = 0`, is `e D² w`.
-/

public section

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] [Invertible (2 : B)]
  (D : Derivation R B B)

/-- The **Schwarzian** `(u'/u)' - (1/2) (u'/u)²` of a unit `u` along a derivation `D`, `u' = D u`.
If `u = D f` it is the Schwarzian derivative `f'''/f' - (3/2) (f''/f')²` of `f`. -/
noncomputable def schwarzian (u : Bˣ) : B :=
  D (D.logDeriv (.ofMul u)) - ⅟(2 : B) * D.logDeriv (.ofMul u) ^ 2

theorem schwarzian_def (u : Bˣ) :
    D.schwarzian u = D (D.logDeriv (.ofMul u)) - ⅟(2 : B) * D.logDeriv (.ofMul u) ^ 2 :=
  (rfl)

/-- The Schwarzian in terms of the first two derivatives: `u⁻¹ D² u - (3/2) (u⁻¹ D u)²`. For
`u = D f` this is `f'''/f' - (3/2) (f''/f')²`. -/
theorem schwarzian_eq (u : Bˣ) :
    D.schwarzian u = ↑u⁻¹ * D (D u) - 3 * ⅟(2 : B) * (↑u⁻¹ * D u) ^ 2 := by
  -- differentiate `D u = u * (u⁻¹ * D u)`
  have h : D (D u) = u * D (↑u⁻¹ * D u) + ↑u⁻¹ * D u * D u := by
    simpa only [leibniz, logDeriv_apply, smul_eq_mul] using congrArg D (D.val_smul_logDeriv u).symm
  rw [schwarzian_def, logDeriv_apply, smul_eq_mul, h]
  linear_combination ((↑u⁻¹ * D u) ^ 2) * invOf_mul_self (2 : B) - D (↑u⁻¹ * D u) * u.inv_mul

/-- The Schwarzian of a constant unit vanishes. -/
theorem schwarzian_eq_zero_of_apply_eq_zero {u : Bˣ} (h : D u = 0) : D.schwarzian u = 0 := by
  simp [schwarzian_def, h]

@[simp]
theorem schwarzian_one : D.schwarzian 1 = 0 :=
  D.schwarzian_eq_zero_of_apply_eq_zero (by simp)

section Map

variable {R' C : Type*} [CommSemiring R'] [CommRing C] [Algebra R' C] [Invertible (2 : C)]
  (D' : Derivation R' C C)

/-- **The composition law of the Schwarzian.** Let `σ : B →+* C` satisfy the chain rule
`D' (σ b) = v * σ (D b)` for a unit `v`. Then the Schwarzian of `σ(u) v` is `v² σ({u}) + {v}`. When
`σ` is the substitution of `g`, `u = f'` and `v = g'`, this is
`{f ∘ g, t} = {f, g} (g')² + {g, t}`. -/
theorem schwarzian_map_mul {σ : B →+* C} {v : Cˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b)) (u : Bˣ) :
    D'.schwarzian (Units.map (σ : B →* C) u * v) =
      (v : C) ^ 2 * σ (D.schwarzian u) + D'.schwarzian v := by
  have hu : D'.logDeriv (.ofMul (Units.map (σ : B →* C) u)) = v * σ (D.logDeriv (.ofMul u)) := by
    simpa using D.logDeriv_map D' (T := (v : C) • σ.toSemilinearMap) (u := u) (by simpa using hσ u)
  have hv : D' v = v * D'.logDeriv (.ofMul v) := by
    simp
  simp only [schwarzian_def, ofMul_mul, map_add, hu, leibniz, hσ, smul_eq_mul, map_sub, map_pow,
    map_mul, TauCeti.map_invOf_ofNat, hv]
  linear_combination (-(v : C) * σ (D.logDeriv (.ofMul u)) * D'.logDeriv (.ofMul v)) *
    invOf_mul_self (2 : C)

/-- The Schwarzian is natural along homomorphisms of differential rings. -/
theorem map_schwarzian {σ : B →+* C} (hσ : ∀ b, σ (D b) = D' (σ b)) (u : Bˣ) :
    σ (D.schwarzian u) = D'.schwarzian (Units.map (σ : B →* C) u) := by
  simpa using (D.schwarzian_map_mul D' (v := 1) (fun b ↦ by simp [hσ]) u).symm

omit [Invertible (2 : B)] in
/-- **The third derivative of a vector field under a change of variable.** Let `σ` satisfy the chain
rule `D' (σ b) = v * σ (D b)` for a unit `v`, as the substitution of `g` does with `v = g'`. The
vector field `a D` pulls back to `c D'` with `c = v⁻¹ σ(a)`, and
`v² σ(D³ a) = D'³ c + 2 (D' c) {v} + c (D' {v})`: the third derivative of `c`, plus the Lie
derivative along `c D'` of the quadratic differential given by the Schwarzian `{v}`. -/
theorem sq_mul_map_iterate_three {σ : B → C} {v : Cˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b)) (a : B) :
    (v : C) ^ 2 * σ (D (D (D a))) = D' (D' (D' (↑v⁻¹ * σ a))) +
      2 * D' (↑v⁻¹ * σ a) * D'.schwarzian v + ↑v⁻¹ * σ a * D' (D'.schwarzian v) := by
  set c := D'.logDeriv (.ofMul v)
  have hv : D' v = v * c := by simp [c]
  have hi : D' (↑v⁻¹ : C) = -(↑v⁻¹ * c) := by
    rw [← D'.val_smul_logDeriv v⁻¹, ofMul_inv, map_neg, smul_neg, smul_eq_mul]
  set a' := ↑v⁻¹ * σ a with ha'
  have h1 : D' a' = σ (D a) - c * a' := by
    simp only [ha', leibniz, hσ, hi, smul_eq_mul]
    linear_combination σ (D a) * v.inv_mul
  simp only [schwarzian_def, h1, map_sub, map_add, leibniz, hσ, hv, smul_eq_mul, pow_two,
    map_invOf_ofNat, mul_zero, add_zero]
  linear_combination (c * D' c * a' + c * c * (σ (D a) - c * a')) * invOf_mul_self (2 : C)

end Map

/-- The Schwarzian of an infinitesimal deformation of the identity: if `e` is a constant with
`e² = 0` and `u = 1 + e w`, then the Schwarzian of `u` is `e D² w`. -/
theorem schwarzian_of_val_eq_one_add {e w : B} (he : e ^ 2 = 0) (hD : D e = 0) {u : Bˣ}
    (hu : (u : B) = 1 + e * w) : D.schwarzian u = e * D (D w) := by
  have hinv : (↑u⁻¹ : B) = 1 - e * w :=
    Units.val_inv_eq_one_sub u (e * w) hu (by rw [← sq, mul_pow, he, zero_mul])
  have hlog : D.logDeriv (.ofMul u) = e * D w := by
    simp only [logDeriv_apply, hinv, hu, map_add, map_one_eq_zero, leibniz, hD, smul_eq_mul]
    linear_combination (-w * D w) * he
  have hsq : (e * D w) ^ 2 = 0 := by rw [mul_pow, he, zero_mul]
  rw [schwarzian_def, hlog, hsq, mul_zero, sub_zero, leibniz, hD, smul_eq_mul, smul_zero,
    add_zero]

end Derivation
