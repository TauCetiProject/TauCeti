/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Rescale

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The exponential specialization of a monoid algebra

The functional equation `e^{aX} e^{bX} = e^{(a+b)X}` of the exponential power series
(`PowerSeries.exp_mul_exp_eq_exp_add`) says that `a ↦ e^{aX}` is a homomorphism from the additive
group of a `ℚ`-algebra `R` to the multiplicative monoid of `R⟦X⟧`. Composed with an additive map
`φ : M →+ R` and extended linearly, it turns the monoid algebra `k[M]` into power series:

`∑ c_m e^m ↦ ∑ c_m e^{φ(m) X}`.

This is the **exponential specialization** of `k[M]` along `φ`. It is the device by which a
formal identity in a group algebra, such as the Weyl character formula, is turned into a
numerical identity between its coefficients: the constant coefficient of the image is the sum of
the coefficients (the augmentation), and the higher coefficients are the moments
`∑ c_m φ(m)^n / n!`.

## Main definitions

* `PowerSeries.expMonoidHom`: `a ↦ e^{aX}` as a monoid homomorphism `Multiplicative R →* R⟦X⟧`.
* `AddMonoidAlgebra.expAlgHom φ`: the exponential specialization `k[M] →ₐ[k] R⟦X⟧` along an
  additive map `φ : M →+ R`.
* `PowerSeries.expSubOneDivX`: the series `(e^X - 1) / X = ∑ Xⁿ / (n + 1)!`.

## Main results

* `PowerSeries.rescale_exp_mul_rescale_neg_exp`, `PowerSeries.rescale_exp_mul_self`:
  `e^{aX} e^{-aX} = 1` and `e^{aX} e^{aX} = e^{2aX}`.
* `PowerSeries.coeff_rescale_exp`: the coefficients `aⁿ / n!` of `e^{aX}`.
* `PowerSeries.coeff_exp_eq_inv_factorial`: over a division ring, the coefficients `(n!)⁻¹` of
  `exp`.
* `Polynomial.coeff_coe_mul_exp`: the coefficients of `q · exp` for a polynomial `q`.
* `PowerSeries.isUnit_rescale_exp_add_rescale_neg_exp`: `e^{aX} + e^{-aX}` is a unit.
* `PowerSeries.exp_sub_one_eq_X_mul_expSubOneDivX`, `PowerSeries.isUnit_expSubOneDivX`:
  `e^X - 1 = X · ((e^X - 1) / X)`, and the second factor is a unit.
* `PowerSeries.exists_isUnit_exp_sub_one_eq_X_mul`: `exp X - 1` is `X` times a unit.
* `AddMonoidAlgebra.expAlgHom_single`: `e^m ↦ e^{φ(m) X}`.
* `AddMonoidAlgebra.constantCoeff_expAlgHom`: the constant coefficient of the exponential
  specialization is the sum of the coefficients.
-/

public section

namespace PowerSeries

/-! ### The series `(e^X - 1) / X` -/

section ExpSubOneDivX

variable {R : Type*} [Ring R] [Algebra ℚ R]

variable (R) in
/-- The power series `(e^X - 1) / X = ∑ₙ Xⁿ / (n + 1)!`. -/
noncomputable def expSubOneDivX : R⟦X⟧ :=
  mk fun n ↦ coeff (n + 1) (exp R)

/-- The coefficient of `(e^X - 1) / X` in degree `n` is `1 / (n + 1)!`. -/
@[simp]
theorem coeff_expSubOneDivX (n : ℕ) :
    coeff n (expSubOneDivX R) = algebraMap ℚ R (1 / (n + 1).factorial) := by
  rw [expSubOneDivX, coeff_mk, coeff_exp]

/-- The constant coefficient of `(e^X - 1) / X` is `1`. -/
@[simp]
theorem constantCoeff_expSubOneDivX : constantCoeff (expSubOneDivX R) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The series `(e^X - 1) / X` is natural in the coefficient ring. -/
@[simp]
theorem map_expSubOneDivX {S : Type*} [Ring S] [Algebra ℚ S] (f : R →+* S) :
    map f (expSubOneDivX R) = expSubOneDivX S := by
  ext n
  rw [expSubOneDivX, expSubOneDivX, coeff_map, coeff_mk, coeff_mk, ← coeff_map, map_exp]

/-- The defining property of the series `(e^X - 1) / X`. -/
theorem exp_sub_one_eq_X_mul_expSubOneDivX : exp R - 1 = X * expSubOneDivX R := by
  simpa [expSubOneDivX] using sub_const_eq_X_mul_shift (exp R)

/-- The series `(e^X - 1) / X` is a unit, since its constant coefficient is `1`. -/
theorem isUnit_expSubOneDivX : IsUnit (expSubOneDivX R) := by
  simp [isUnit_iff_constantCoeff]

/-- `exp X - 1` is `X` times a unit, namely `PowerSeries.expSubOneDivX`. -/
theorem exists_isUnit_exp_sub_one_eq_X_mul : ∃ U : R⟦X⟧, IsUnit U ∧ exp R - 1 = X * U :=
  ⟨expSubOneDivX R, isUnit_expSubOneDivX, exp_sub_one_eq_X_mul_expSubOneDivX⟩

end ExpSubOneDivX

/-! ### The homomorphism `a ↦ e^{aX}` -/

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **The exponential `a ↦ e^{aX}` as a monoid homomorphism** `Multiplicative R →* R⟦X⟧`. That
this is a homomorphism is the functional equation `PowerSeries.exp_mul_exp_eq_exp_add`. -/
noncomputable def expMonoidHom : Multiplicative R →* R⟦X⟧ where
  toFun a := rescale a.toAdd (exp R)
  map_one' := by simp
  map_mul' a b := by simp [exp_mul_exp_eq_exp_add]

variable {R}

/-- `e^{aX} e^{-aX} = 1`. -/
theorem rescale_exp_mul_rescale_neg_exp (a : R) :
    rescale a (exp R) * rescale (-a) (exp R) = 1 := by
  simp [exp_mul_exp_eq_exp_add]

/-- `e^{aX} e^{aX} = e^{2aX}`. -/
theorem rescale_exp_mul_self (a : R) :
    rescale a (exp R) * rescale a (exp R) = rescale (2 * a) (exp R) := by
  rw [exp_mul_exp_eq_exp_add, two_mul]

/-- `e^{aX} + e^{-aX}` is a unit, since its constant coefficient is `2`. -/
theorem isUnit_rescale_exp_add_rescale_neg_exp (a : R) :
    IsUnit (rescale a (exp R) + rescale (-a) (exp R)) := by
  rw [isUnit_iff_constantCoeff]
  simpa [constantCoeff_rescale, one_add_one_eq_two, map_ofNat] using
    (isUnit_iff_ne_zero.mpr (two_ne_zero' ℚ)).map (algebraMap ℚ R)

/-- The exponential monoid homomorphism sends `a` to the exponential series rescaled by `a`. -/
@[simp]
theorem expMonoidHom_apply (a : Multiplicative R) :
    expMonoidHom R a = rescale a.toAdd (exp R) :=
  (rfl)

/-- `e^{aX}` is the exponential series rescaled by `a`. -/
theorem expMonoidHom_ofAdd (a : R) :
    expMonoidHom R (Multiplicative.ofAdd a) = rescale a (exp R) :=
  (rfl)

/-- The coefficient of `e^{aX}` in degree `n` is `aⁿ / n!`, written as a rational multiple of
`aⁿ`. -/
theorem coeff_rescale_exp (a : R) (n : ℕ) :
    coeff n (rescale a (exp R)) = (1 / n.factorial : ℚ) • a ^ n := by
  rw [coeff_rescale, coeff_exp, Algebra.smul_def, mul_comm]

/-- Over a division ring, the coefficient of `exp` in degree `n` is `(n!)⁻¹`. -/
theorem coeff_exp_eq_inv_factorial {k : Type*} [DivisionRing k] [Algebra ℚ k] (n : ℕ) :
    coeff n (exp k) = (n.factorial : k)⁻¹ := by
  simp [coeff_exp]

end PowerSeries

namespace Polynomial

open PowerSeries

/-- Over a division ring, the coefficient of `q · exp` in degree `n`, for a polynomial `q`, is
`∑_{j ≤ n} q_j / (n - j)!`. -/
theorem coeff_coe_mul_exp {k : Type*} [DivisionRing k] [Algebra ℚ k] (q : k[X]) (n : ℕ) :
    PowerSeries.coeff n ((q : k⟦X⟧) * exp k) =
      ∑ j ∈ Finset.range (n + 1), q.coeff j / (n - j).factorial := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (q : k⟦X⟧) * PowerSeries.coeff b (exp k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_coe, coeff_exp_eq_inv_factorial, div_eq_mul_inv]

end Polynomial

namespace AddMonoidAlgebra

open PowerSeries

variable {k : Type*} [CommSemiring k] {M : Type*} [AddMonoid M] {R : Type*} [CommRing R]
  [Algebra ℚ R] [Algebra k R]

/-- **The exponential specialization** of the monoid algebra `k[M]` along an additive map
`φ : M →+ R`: the `k`-algebra homomorphism `k[M] →ₐ[k] R⟦X⟧` sending `e^m` to `e^{φ(m) X}`. Its
constant coefficient is the augmentation `∑ c_m e^m ↦ ∑ c_m`
(`AddMonoidAlgebra.constantCoeff_expAlgHom`), and its higher coefficients are the moments of the
coefficients against `φ`. -/
noncomputable def expAlgHom (φ : M →+ R) : k[M] →ₐ[k] R⟦X⟧ :=
  lift k R⟦X⟧ M ((expMonoidHom R).comp (AddMonoidHom.toMultiplicative φ))

/-- The exponential specialization sends `c e^m` to `c e^{φ(m) X}`, the scalar `c` acting through
`algebraMap k R⟦X⟧`.

The scalar is written as a ring element rather than as `c • _`: for `k = ℤ` the scalar action of
`ℤ` on `R⟦X⟧` through the algebra structure is not syntactically the action `n • p` elaborates
to, whereas `algebraMap ℤ R⟦X⟧ n` simplifies to the cast `(n : R⟦X⟧)`. -/
@[simp]
theorem expAlgHom_single (φ : M →+ R) (m : M) (c : k) :
    expAlgHom φ (single m c) = algebraMap k R⟦X⟧ c * rescale (φ m) (exp R) := by
  simp [expAlgHom, Algebra.smul_def]

/-- **The constant coefficient of the exponential specialization is the sum of the
coefficients**: the specialization at `X = 0` is the augmentation of the monoid algebra. -/
@[simp]
theorem constantCoeff_expAlgHom (φ : M →+ R) (f : k[M]) :
    constantCoeff (expAlgHom φ f) = algebraMap k R (f.coeff.sum fun _ c ↦ c) := by
  simp [expAlgHom, lift_apply, Finsupp.sum, Algebra.smul_def, PowerSeries.algebraMap_apply]

end AddMonoidAlgebra
