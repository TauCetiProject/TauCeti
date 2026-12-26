/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The series of homogeneous components of a multivariate power series

A power series `f` in the variables `xᵢ` is the sum of its homogeneous components `fₙ`. Recording
the degree by a new variable `t` turns `f` into the power series `Σₙ fₙ tⁿ` in `t` over
`R⟦xᵢ⟧`, which is `f` with every `xᵢ` replaced by `xᵢ t`. This is an injective homomorphism of
`R`-algebras `MvPowerSeries.homogeneousComponentSeries`, so an identity between power series in the
`xᵢ` may be checked on the series of homogeneous components, where the degrees are separated.

This is the analogue for multivariate power series of `TauCeti.gradedComponentSeries`, which does
the same for the elements of a graded algebra; the power series themselves are not graded by their
degree, having infinitely many nonzero components in general.

## Main definitions

* `MvPowerSeries.homogeneousComponentSeries`: the algebra homomorphism `f ↦ Σₙ fₙ tⁿ`.

## Main results

* `MvPowerSeries.homogeneousComponentSeries_of_isHomogeneous`: it sends a homogeneous power series
  `f` of degree `n` to `f tⁿ`.
* `MvPowerSeries.homogeneousComponentSeries_X`, `MvPowerSeries.homogeneousComponentSeries_X_mul_X`:
  it sends `xᵢ` to `xᵢ t` and `xᵢ xⱼ` to `xᵢ xⱼ t²`.
* `MvPowerSeries.homogeneousComponentSeries_injective`: it is injective.
* `MvPowerSeries.homogeneousComponentSeries_subst`: it commutes with the substitution of `f` into a
  power series in one variable.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommSemiring R]

variable (σ R) in
/-- **The series of homogeneous components**: the `R`-algebra homomorphism sending a power series
`f` in the variables `xᵢ` to `Σₙ fₙ tⁿ`, with `fₙ` the homogeneous component of `f` of degree `n`.
It replaces every variable `xᵢ` by `xᵢ t` (`MvPowerSeries.homogeneousComponentSeries_X`). -/
noncomputable def homogeneousComponentSeries :
    MvPowerSeries σ R →ₐ[R] PowerSeries (MvPowerSeries σ R) :=
  AlgHom.ofLinearMap
    { toFun f := PowerSeries.mk fun n => homogeneousComponent n f
      map_add' f g := by ext1 n; simp
      map_smul' r f := by ext1 n; simp }
    (by
      ext1 n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simpa [PowerSeries.coeff_one, hn] using homogeneousComponent_C_of_ne_zero hn (1 : R))
    fun f g => by
      ext1 n
      simp [PowerSeries.coeff_mul, homogeneousComponent_mul]

/-- The coefficients of the series of homogeneous components are the homogeneous components. -/
@[simp]
theorem coeff_homogeneousComponentSeries (n : ℕ) (f : MvPowerSeries σ R) :
    PowerSeries.coeff n (homogeneousComponentSeries σ R f) = homogeneousComponent n f := by
  simp [homogeneousComponentSeries]

/-- The series of homogeneous components of a homogeneous power series has one term. -/
theorem homogeneousComponentSeries_of_isHomogeneous {f : MvPowerSeries σ R} {n : ℕ}
    (hf : f.IsHomogeneous n) :
    homogeneousComponentSeries σ R f = PowerSeries.monomial n f := by
  classical
  ext1 m
  rw [coeff_homogeneousComponentSeries, PowerSeries.coeff_monomial]
  split_ifs with h
  · rw [h, ← isHomogeneous_iff_eq_homogeneousComponent.mp hf]
  · ext d
    rw [coeff_homogeneousComponent, map_zero]
    split_ifs with hd
    · exact hf.coeff_eq_zero (by omega)
    · rfl

/-- The series of homogeneous components of a constant is that constant. -/
@[simp]
theorem homogeneousComponentSeries_C (r : R) :
    homogeneousComponentSeries σ R (C r) = PowerSeries.C (C r) := by
  rw [← Algebra.algebraMap_self_apply (R := R) r, ← algebraMap_apply, AlgHom.commutes,
    PowerSeries.algebraMap_apply]

/-- The series of homogeneous components of the variable `xᵢ` is `xᵢ t`. -/
@[simp]
theorem homogeneousComponentSeries_X (i : σ) :
    homogeneousComponentSeries σ R (X i) = PowerSeries.C (X i) * PowerSeries.X := by
  have hX : (X i : MvPowerSeries σ R).IsHomogeneous 1 :=
    isHomogeneous_iff_eq_homogeneousComponent.mpr (homogeneousComponent_one_X i).symm
  rw [homogeneousComponentSeries_of_isHomogeneous hX, PowerSeries.monomial_eq_C_mul_X_pow, pow_one]

/-- The series of homogeneous components of the product `xᵢ xⱼ` is `xᵢ xⱼ t²`. -/
theorem homogeneousComponentSeries_X_mul_X (i j : σ) :
    homogeneousComponentSeries σ R (X i * X j) =
      PowerSeries.C (X i * X j) * PowerSeries.X ^ 2 := by
  simp only [map_mul, homogeneousComponentSeries_X]
  ring

/-- **A power series is determined by its series of homogeneous components.** -/
theorem homogeneousComponentSeries_injective :
    Function.Injective (homogeneousComponentSeries σ R) := fun f g h => by
  ext d
  have := congrArg (fun F => coeff d (PowerSeries.coeff d.degree F)) h
  simpa [coeff_homogeneousComponent] using this

section Subst

variable {σ R : Type*} [CommRing R] {a : MvPowerSeries σ R}

/-- If `a` can be substituted into power series in one variable, then so can its series of
homogeneous components, whose constant coefficient is that of `a`. -/
theorem _root_.PowerSeries.HasSubst.homogeneousComponentSeries (ha : PowerSeries.HasSubst a) :
    PowerSeries.HasSubst (MvPowerSeries.homogeneousComponentSeries σ R a) := by
  rw [PowerSeries.HasSubst, ← PowerSeries.constantCoeff_eq,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_homogeneousComponentSeries,
    homogeneousComponent_zero]
  exact ha.map C

/-- **The series of homogeneous components commutes with substitution**: replacing each variable
`xᵢ` by `xᵢ t` in `g(a)` gives `g(Σₙ aₙ tⁿ)`, for `g` a power series in one variable with
coefficients in a ring over which `R` is an algebra. -/
theorem homogeneousComponentSeries_subst {A : Type*} [CommRing A] [Algebra A R]
    (ha : PowerSeries.HasSubst a) (g : PowerSeries A) :
    homogeneousComponentSeries σ R (g.subst a) = g.subst (homogeneousComponentSeries σ R a) :=
  PowerSeries.algHom_subst ((homogeneousComponentSeries σ R).restrictScalars A) ha
    ha.homogeneousComponentSeries g

end Subst

end MvPowerSeries
