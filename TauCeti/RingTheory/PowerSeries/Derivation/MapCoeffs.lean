/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Operator
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.RingTheory.PowerSeries.Exp.Basic

/-!
# Coefficientwise derivations of formal power series

This is the formal power series analogue of `Derivation.mapCoeffs` in
`Mathlib.RingTheory.Derivation.MapCoeffs`.

A derivation of the coefficient algebra extends coefficientwise to the entire formal power
series algebra. The extension satisfies the Leibniz rule and commutes with formal differentiation.
It is linear in the derivation and preserves brackets (`Derivation.mapCoeffsPowerSeries_lie`). If
`ι` and `ι + ε D` are homomorphisms of algebras, then they also differ by the extension of `D` on
power series (`Derivation.mapAlgHom_eq_add_C_mul`). A homomorphism on the coefficients commutes with
the evaluation at `X = 0` (`PowerSeries.constantCoeffAlgHom_comp_mapAlgHom`).
It is the action of a constant power series of operators (`Derivation.endEquiv_C_apply`).
The extension requires no convergence, rank, or characteristic assumption.

Over a `ℚ`-algebra the extension satisfies the chain rule `D (exp (a X)) = D a X exp (a X)`
(`Derivation.mapCoeffsPowerSeries_rescale_exp`).
-/

public section

/-- Evaluation at `X = 0` commutes with the change of coefficients along a homomorphism. -/
theorem PowerSeries.constantCoeffAlgHom_comp_mapAlgHom {R A B : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B) :
    (constantCoeffAlgHom R).comp (mapAlgHom φ) = φ.comp (constantCoeffAlgHom R) := by
  ext F
  simp [mapAlgHom_apply]

namespace Derivation

open PowerSeries

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A derivation of the coefficient algebra, applied to every coefficient of a formal series. -/
noncomputable def mapCoeffsPowerSeries (D : Derivation R A A) :
    Derivation R (PowerSeries A) (PowerSeries A) :=
  let F : PowerSeries A →ₗ[R] PowerSeries A :=
    LinearMap.compLeft D.toLinearMap (Unit →₀ ℕ)
  { toLinearMap := F
    map_one_eq_zero' := by
      ext n
      -- PowerSeries is represented by its coefficient function; compLeft evaluates that function.
      change D (coeff n (1 : PowerSeries A)) = coeff n (0 : PowerSeries A)
      rw [map_zero]
      simp only [coeff_one]
      split_ifs <;> simp
    leibniz' f g := by
      simp only [smul_eq_mul]
      rw [mul_comm g (F f)]
      ext n
      have hlift (q : PowerSeries A) (k : ℕ) :
          coeff k (F q) = D (coeff k q) := rfl
      simp only [hlift, map_add, coeff_mul, map_sum, Derivation.leibniz,
        smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro ij _
      exact mul_comm _ _ }

/-- Each coefficient of the extended derivation is the derivative of that coefficient. -/
@[simp]
theorem coeff_mapCoeffsPowerSeries (D : Derivation R A A) (f : PowerSeries A) (n : ℕ) :
    coeff n (D.mapCoeffsPowerSeries f) = D (coeff n f) := by
  rfl

/-- The coefficientwise derivation acts on a constant series by its coefficient derivation. -/
@[simp]
theorem mapCoeffsPowerSeries_C (D : Derivation R A A) (a : A) :
    D.mapCoeffsPowerSeries (C a) = C (D a) := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_C]
  split_ifs <;> simp

/-- The formal variable has constant coefficients, so its coefficientwise derivation is zero. -/
@[simp]
theorem mapCoeffsPowerSeries_X (D : Derivation R A A) :
    D.mapCoeffsPowerSeries X = 0 := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_X, map_zero]
  split_ifs <;> simp

/-- The coefficientwise derivation preserves a monomial's degree and differentiates its scalar. -/
@[simp]
theorem mapCoeffsPowerSeries_monomial (D : Derivation R A A) (n : ℕ) (a : A) :
    D.mapCoeffsPowerSeries (monomial n a) = monomial n (D a) := by
  ext k
  simp only [coeff_mapCoeffsPowerSeries, coeff_monomial]
  split_ifs <;> simp

/-- The constant coefficient of the extension is the derivative of the constant coefficient. -/
@[simp]
theorem constantCoeff_mapCoeffsPowerSeries (D : Derivation R A A) (f : PowerSeries A) :
    constantCoeff (D.mapCoeffsPowerSeries f) = D (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapCoeffsPowerSeries,
    coeff_zero_eq_constantCoeff_apply]

/-- The coefficientwise extension of the zero derivation is zero. -/
@[simp]
theorem mapCoeffsPowerSeries_zero : (0 : Derivation R A A).mapCoeffsPowerSeries = 0 := by
  ext f n
  simp

/-- The coefficientwise extension is additive in the derivation. -/
@[simp]
theorem mapCoeffsPowerSeries_add (D E : Derivation R A A) :
    (D + E).mapCoeffsPowerSeries = D.mapCoeffsPowerSeries + E.mapCoeffsPowerSeries := by
  ext f n
  simp

/-- The coefficientwise extension is linear in the derivation. -/
@[simp]
theorem mapCoeffsPowerSeries_smul (r : R) (D : Derivation R A A) :
    (r • D).mapCoeffsPowerSeries = r • D.mapCoeffsPowerSeries := by
  ext f n
  simp

/-- The coefficientwise extension preserves the bracket of derivations. -/
@[simp]
theorem mapCoeffsPowerSeries_lie {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D E : Derivation R A A) :
    ⁅D, E⁆.mapCoeffsPowerSeries = ⁅D.mapCoeffsPowerSeries, E.mapCoeffsPowerSeries⁆ := by
  ext f n
  simp [commutator_apply]

/-- Coefficientwise derivation commutes with differentiation in the formal variable. -/
theorem mapCoeffsPowerSeries_derivative (D : Derivation R A A) (f : PowerSeries A) :
    D.mapCoeffsPowerSeries (derivative f) = derivative (D.mapCoeffsPowerSeries f) := by
  ext n
  simp only [coeff_mapCoeffsPowerSeries, coeff_derivative]
  simp only [← Nat.cast_add_one]
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]

/-- Coefficientwise derivation and differentiation in the formal variable are commuting
derivations. -/
@[simp]
theorem lie_derivative_mapCoeffsPowerSeries {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) :
    ⁅(derivative.restrictScalars R : Derivation R A⟦X⟧ A⟦X⟧), D.mapCoeffsPowerSeries⁆ = 0 := by
  ext1 F
  simp [commutator_apply, D.mapCoeffsPowerSeries_derivative]

/-- If the homomorphisms `ι` and `φ` of algebras satisfy `φ = ι + ε D`, then the same relation holds
for their coefficientwise extensions to power series. -/
theorem mapAlgHom_eq_add_C_mul {B : Type*} [CommSemiring B] [Algebra R B] {D : Derivation R A A}
    {ι φ : A →ₐ[R] B} {ε : B} (hφ : ∀ a, φ a = ι a + ε * ι (D a)) (F : A⟦X⟧) :
    mapAlgHom φ F = mapAlgHom ι F + C ε * mapAlgHom ι (D.mapCoeffsPowerSeries F) := by
  ext n
  simp [mapAlgHom_apply, hφ]

/-- **The chain rule for the exponential series** `exp (a X)`, with the derivation acting on the
coefficients: `D (exp (a X)) = D a X exp (a X)`. -/
theorem mapCoeffsPowerSeries_rescale_exp {A : Type*} [CommRing A] [Algebra R A] [Algebra ℚ A]
    (D : Derivation R A A) (a : A) :
    D.mapCoeffsPowerSeries (rescale a (exp A)) = C (D a) * X * rescale a (exp A) := by
  ext n
  rw [coeff_mapCoeffsPowerSeries, coeff_rescale_exp, map_rat_smul, leibniz_pow, mul_assoc,
    coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    have hfac : (1 / (n + 1).factorial : ℚ) * (n + 1 : ℕ) = 1 / n.factorial := by
      rw [Nat.cast_add_one, mul_comm, Nat.natCast_add_one_mul_div_factorial_succ]
    simp only [coeff_succ_X_mul, coeff_rescale_exp, ← hfac, Nat.add_sub_cancel, smul_eq_mul,
      mul_comm (D a), smul_mul_assoc]
    module

/-- The constant series `D` of operators acts on `A⟦X⟧` as the coefficientwise extension of the
derivation `D`. -/
theorem endEquiv_C_apply (D : Derivation R A A) (f : A⟦X⟧) :
    endEquiv R A (C (D : Module.End R A)) f = D.mapCoeffsPowerSeries f := by
  ext n
  rw [coeff_endEquiv_C_apply, coeff_mapCoeffsPowerSeries, coeFn_coe]

/-- The coefficientwise extensions of commuting derivations to `A⟦X⟧` commute. -/
theorem pairwise_commute_endEquiv_C {ι : Type*} {d : ι → Derivation R A A}
    (hd : Pairwise fun i j ↦ Commute (d i : Module.End R A) (d j)) :
    Pairwise fun i j ↦ Commute (endEquiv R A (C (d i : Module.End R A)))
      (endEquiv R A (C (d j : Module.End R A))) :=
  fun _ _ h ↦ ((hd h).map C).map (endEquiv R A)

end Derivation
