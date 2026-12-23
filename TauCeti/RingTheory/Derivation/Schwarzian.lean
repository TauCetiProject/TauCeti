/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.LogDeriv
import Mathlib.Tactic.LinearCombination

/-!
# The Schwarzian along a derivation

The Schwarzian derivative of a function `f` with invertible derivative depends on `f` only through
`u = f'`:

`{f, t} = f'''/f' - (3/2) (f''/f')² = (u'/u)' - (1/2) (u'/u)²`.

This file defines the right-hand side, `Derivation.schwarzian D u`, for a unit `u` of any
commutative algebra `B` over a ring in which `2` is invertible, and any derivation `D` of `B`. No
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
* `Derivation.schwarzian_of_val_eq_one_add`: the Schwarzian of `1 + e w`, for a constant `e` with
  `e² = 0`, is `e D² w`.
-/

public section

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] [Invertible (2 : R)]
  (D : Derivation R B B)

/-- The **Schwarzian** `(u'/u)' - (1/2) (u'/u)²` of a unit `u` along a derivation `D`, `u' = D u`.
If `u = D f` it is the Schwarzian derivative `f'''/f' - (3/2) (f''/f')²` of `f`. -/
noncomputable def schwarzian (u : Bˣ) : B :=
  D (D.logDeriv (.ofMul u)) - ⅟(2 : R) • D.logDeriv (.ofMul u) ^ 2

theorem schwarzian_def (u : Bˣ) :
    D.schwarzian u = D (D.logDeriv (.ofMul u)) - ⅟(2 : R) • D.logDeriv (.ofMul u) ^ 2 :=
  (rfl)

/-- The Schwarzian in terms of the first two derivatives: `u⁻¹ D² u - (3/2) (u⁻¹ D u)²`. For
`u = D f` this is `f'''/f' - (3/2) (f''/f')²`. -/
theorem schwarzian_eq (u : Bˣ) :
    D.schwarzian u = ↑u⁻¹ * D (D u) - (3 * ⅟(2 : R)) • (↑u⁻¹ * D u) ^ 2 := by
  have h : D (↑u⁻¹ : B) = -(↑u⁻¹ : B) ^ 2 * D u := by
    have h1 := D.leibniz (↑u⁻¹ : B) u
    rw [u.inv_mul, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
    linear_combination (-(↑u⁻¹ : B)) * h1 - D (↑u⁻¹ : B) * u.inv_mul
  have h2 : algebraMap R B ⅟2 * 2 = 1 := by
    rw [← map_ofNat (algebraMap R B) 2, ← map_mul, invOf_mul_self, map_one]
  simp only [schwarzian_def, logDeriv_apply, smul_eq_mul, leibniz, h, Algebra.smul_def, map_mul,
    map_ofNat]
  linear_combination ((↑u⁻¹ * D u) ^ 2) * h2

/-- The Schwarzian of a constant unit vanishes. -/
theorem schwarzian_of_apply_eq_zero {u : Bˣ} (h : D u = 0) : D.schwarzian u = 0 := by
  simp [schwarzian_def, h]

@[simp]
theorem schwarzian_one : D.schwarzian 1 = 0 :=
  D.schwarzian_of_apply_eq_zero (by simp)

section Map

variable {R' C : Type*} [CommSemiring R'] [CommRing C] [Algebra R' C] [Invertible (2 : R')]
  (D' : Derivation R' C C)

/-- **The composition law of the Schwarzian.** Let `σ : B →+* C` satisfy the chain rule
`D' (σ b) = v * σ (D b)` for a unit `v`. Then the Schwarzian of `σ(u) v` is `v² σ({u}) + {v}`. When
`σ` is the substitution of `g`, `u = f'` and `v = g'`, this is
`{f ∘ g, t} = {f, g} (g')² + {g, t}`. -/
theorem schwarzian_map_mul {σ : B →+* C} {v : Cˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b)) (u : Bˣ) :
    D'.schwarzian (Units.map (σ : B →* C) u * v) =
      (v : C) ^ 2 * σ (D.schwarzian u) + D'.schwarzian v := by
  have h2 : (algebraMap R' C ⅟2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap R' C) 2, ← map_mul, invOf_mul_self, map_one]
  have h2' : σ (algebraMap R B ⅟2) = algebraMap R' C ⅟2 := by
    have h : σ (algebraMap R B ⅟2) * 2 = 1 := by
      rw [← map_ofNat (σ.comp (algebraMap R B)) 2, ← RingHom.comp_apply, ← map_mul,
        invOf_mul_self, map_one]
    linear_combination (algebraMap R' C ⅟2) * h - σ (algebraMap R B ⅟2) * h2
  have hu : D'.logDeriv (.ofMul (Units.map (σ : B →* C) u)) = v * σ (D.logDeriv (.ofMul u)) := by
    simp only [logDeriv_apply, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass, hσ, smul_eq_mul,
      map_mul]
    ring
  have hv : D' v = v * D'.logDeriv (.ofMul v) := by
    simp
  simp only [schwarzian_def, ofMul_mul, map_add, hu, leibniz, hσ, smul_eq_mul, map_sub, map_pow,
    Algebra.smul_def, map_mul, h2', hv]
  linear_combination (-(v : C) * σ (D.logDeriv (.ofMul u)) * D'.logDeriv (.ofMul v)) * h2

/-- The Schwarzian is natural along homomorphisms of differential rings. -/
theorem map_schwarzian {σ : B →+* C} (hσ : ∀ b, σ (D b) = D' (σ b)) (u : Bˣ) :
    σ (D.schwarzian u) = D'.schwarzian (Units.map (σ : B →* C) u) := by
  simpa using (D.schwarzian_map_mul D' (v := 1) (fun b ↦ by simp [hσ]) u).symm

end Map

/-- The Schwarzian of an infinitesimal deformation of the identity: if `e` is a constant with
`e² = 0` and `u = 1 + e w`, then the Schwarzian of `u` is `e D² w`. -/
theorem schwarzian_of_val_eq_one_add {e w : B} (he : e ^ 2 = 0) (hD : D e = 0) {u : Bˣ}
    (hu : (u : B) = 1 + e * w) : D.schwarzian u = e * D (D w) := by
  have hinv : (↑u⁻¹ : B) = 1 - e * w := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu]
    linear_combination (-w ^ 2) * he
  have hlog : D.logDeriv (.ofMul u) = e * D w := by
    simp only [logDeriv_apply, hinv, hu, map_add, map_one_eq_zero, leibniz, hD, smul_eq_mul]
    linear_combination (-w * D w) * he
  have hsq : (e * D w) ^ 2 = 0 := by rw [mul_pow, he, zero_mul]
  rw [schwarzian_def, hlog, hsq, smul_zero, sub_zero, leibniz, hD, smul_eq_mul, smul_zero,
    add_zero]

end Derivation
