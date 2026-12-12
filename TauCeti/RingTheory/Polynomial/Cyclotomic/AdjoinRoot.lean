/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The quotient of a polynomial ring by a cyclotomic polynomial

For a commutative ring `R`, the root of the cyclotomic polynomial `Φ_n` in `R[X]/(Φ_n)` is an
`n`-th root of unity, and `R[X]/(Φ_0)` is the zero ring, since `Φ_0 = 1`. Over `ℤ`, `Φ_n` is
irreducible, so it is the minimal polynomial of each of its roots in a domain of characteristic
zero, and realizing `ℤ[X]/(Φ_n)` at such a root is injective.

## Main results

* `Polynomial.root_adjoinRoot_cyclotomic_pow_eq_one`: the root of `Φ_n` in `R[X]/(Φ_n)` is an
  `n`-th root of unity.
* `Polynomial.subsingleton_adjoinRoot_cyclotomic_zero`: `R[X]/(Φ_0)` is the zero ring.
* `Polynomial.root_adjoinRoot_cyclotomic_one`: the root of `Φ_1 = X - 1` in `R[X]/(Φ_1)` is `1`.
* `Polynomial.lift_adjoinRoot_cyclotomic_injective`: realizing `ℤ[X]/(Φ_n)` at a root of `Φ_n` in
  a domain of characteristic zero is injective.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R n) in
/-- The root of `Φ_n` in `R[X]/(Φ_n)` is an `n`-th root of unity. -/
theorem root_adjoinRoot_cyclotomic_pow_eq_one : AdjoinRoot.root (cyclotomic n R) ^ n = 1 := by
  have h := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one n R)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h

variable (R) in
/-- `R[X]/(Φ_0)` is the zero ring, since `Φ_0 = 1`. -/
theorem subsingleton_adjoinRoot_cyclotomic_zero : Subsingleton (AdjoinRoot (cyclotomic 0 R)) :=
  subsingleton_of_zero_eq_one (by simpa using (AdjoinRoot.mk_self (f := cyclotomic 0 R)).symm)

variable (R) in
/-- The root of `Φ_1 = X - 1` in `R[X]/(Φ_1)` is `1`. -/
@[simp]
theorem root_adjoinRoot_cyclotomic_one : AdjoinRoot.root (cyclotomic 1 R) = 1 := by
  rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_sub,
    AdjoinRoot.mk_eq_zero, cyclotomic_one]

/-- Realizing `ℤ[X]/(Φ_n)` at a root `μ` of `Φ_n` in a domain of characteristic zero is
injective. -/
theorem lift_adjoinRoot_cyclotomic_injective {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {μ : K} (h : (cyclotomic n ℤ).eval₂ (Int.castRingHom K) μ = 0) :
    Function.Injective (AdjoinRoot.lift (Int.castRingHom K) μ h) := by
  -- At `n = 0` the hypothesis `h` says `1 = 0`.
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  have hroot : aeval μ (cyclotomic n ℤ) = 0 := by rwa [aeval_def, algebraMap_int_eq]
  have hint : IsIntegral ℤ μ := ⟨_, cyclotomic.monic n ℤ, hroot⟩
  -- `Φ_n` is irreducible over `ℤ`, so it is the minimal polynomial of `μ`.
  have hmin : minpoly ℤ μ = cyclotomic n ℤ :=
    eq_of_monic_of_associated (minpoly.monic hint) (cyclotomic.monic n ℤ)
      ((minpoly.irreducible hint).associated_of_dvd (cyclotomic.irreducible (Nat.pos_of_ne_zero hn))
        (minpoly.isIntegrallyClosed_dvd hint hroot))
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with | ih g => ?_
  rw [AdjoinRoot.lift_mk] at hx
  rw [AdjoinRoot.mk_eq_zero, ← hmin]
  exact minpoly.isIntegrallyClosed_dvd hint (by rwa [aeval_def, algebraMap_int_eq])

end Polynomial
