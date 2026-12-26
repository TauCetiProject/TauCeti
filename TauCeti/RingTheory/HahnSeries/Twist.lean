/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.Algebra.Algebra.Equiv

/-!
# Twisting Hahn series by a character of the exponent monoid

Let `χ : Multiplicative Γ →* R` be a character of the exponent monoid `Γ` with values in a
commutative semiring `R`, and let `A` be an `R`-algebra. Multiplying the coefficient of `t ^ g` by
`χ g` is an `R`-algebra endomorphism of `HahnSeries Γ A`, the **twist** by `χ`: it can only shrink
supports, and it is multiplicative because `χ (g + h) = χ g * χ h` for every pair of exponents
`(g, h)` contributing to a coefficient of a product, while scalars from `R` commute with the
coefficients in `A`. Twisting by a product of characters is the composite of the twists, so
unit-valued characters give `R`-algebra automorphisms. Taking the coefficients in an arbitrary
`R`-algebra `A`, rather than in `R` itself, follows the convention of Mathlib's
`HahnSeries.embDomainAlgHom`.

For Laurent series and `χ k = a ^ k` this is the rescaling `f (X) ↦ f (a X)`. For rational
exponents, a character of `ℚ` trivial on `ℤ` built from a compatible system of roots of unity
gives the coefficientwise Galois action on Puiseux series, `t ^ (k / n) ↦ ζₙ ^ k t ^ (k / n)`.

## Main definitions

* `HahnSeries.twistLinearMap χ` is the `R`-linear endomorphism of `HahnSeries Γ V` multiplying the
  coefficient of degree `g` by `χ (.ofAdd g)` for any `R`-module `V`.
* `HahnSeries.twistLinearEquiv χ` is the linear automorphism associated to a unit-valued
  character. It preserves supports and its inverse is the twist by the inverse character.
* `HahnSeries.twist χ`: the `R`-algebra endomorphism of `HahnSeries Γ A` multiplying the
  coefficient of `t ^ g` by `χ g`.
* `HahnSeries.twistEquiv`: the twists by unit-valued characters, as a homomorphism to the
  `R`-algebra automorphisms of `HahnSeries Γ A`.

## Main results

* `HahnSeries.coeff_twist`, `HahnSeries.coeff_twistEquiv`, `HahnSeries.coeff_twistEquiv_symm`:
  the twisted coefficients.
* `HahnSeries.of_twistLinearMap_smul`: twisting module-valued series is semilinear for convolution.
* `HahnSeries.twistEquiv_symm`: the inverse of the twist by `χ` is the twist by `χ⁻¹`.
* `HahnSeries.twist_one`, `HahnSeries.twist_mul`: twisting is a monoid action of the characters.
* `HahnSeries.twist_single`, `HahnSeries.twistEquiv_single`: the twist of a monomial.
* `HahnSeries.support_twistEquiv`, `HahnSeries.orderTop_twistEquiv`: twisting by a unit-valued
  character preserves supports and orders.
-/

public section

open Finset

namespace HahnSeries

variable {Γ R A : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [CommSemiring R] [Semiring A]
  [Algebra R A]

variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- The linear endomorphism multiplying the coefficient of `t ^ g` by `χ g`. -/
noncomputable def twistLinearMap (χ : Multiplicative Γ →* R) :
    HahnSeries Γ V →ₗ[R] HahnSeries Γ V where
  toFun x := {
    coeff := fun g ↦ χ (.ofAdd g) • x.coeff g
    isPWO_support' :=
      x.isPWO_support.mono (Function.support_smul_subset_right (fun g ↦ χ (.ofAdd g)) x.coeff) }
  map_add' x y := by
    ext g
    exact smul_add _ _ _
  map_smul' r x := by
    ext g
    exact smul_comm _ _ _

/-- Twisting multiplies the coefficient of degree `g` by `χ (.ofAdd g)`. -/
@[simp]
theorem coeff_twistLinearMap (χ : Multiplicative Γ →* R) (x : HahnSeries Γ V) (g : Γ) :
    (twistLinearMap χ x).coeff g = χ (.ofAdd g) • x.coeff g := by rfl

/-- A linear twist does not enlarge the support. -/
theorem support_twistLinearMap_subset (χ : Multiplicative Γ →* R) (x : HahnSeries Γ V) :
    (twistLinearMap χ x).support ⊆ x.support := fun g hg ↦
  (mem_support x g).2 fun h ↦ (mem_support _ g).1 hg (by rw [coeff_twistLinearMap, h, smul_zero])

/-- Twisting a monomial of degree `g` multiplies its coefficient by the character at `g`. -/
@[simp]
theorem twistLinearMap_single (χ : Multiplicative Γ →* R) (g : Γ) (a : V) :
    twistLinearMap χ (single g a) = single g (χ (.ofAdd g) • a) := by
  classical
  ext h
  rw [coeff_twistLinearMap, coeff_single, coeff_single, ← Pi.single_apply, ← Pi.single_apply]
  exact Pi.apply_single (fun i (b : V) ↦ χ (.ofAdd i) • b) (fun _ ↦ smul_zero _) g a h

/-- The trivial character acts as the identity on module-valued series. -/
@[simp]
theorem twistLinearMap_one :
    twistLinearMap (1 : Multiplicative Γ →* R) = LinearMap.id (M := HahnSeries Γ V) := by
  ext x g
  simp

/-- A product of characters acts by the composite of the two linear twists. -/
theorem twistLinearMap_mul (χ ψ : Multiplicative Γ →* R) :
    (twistLinearMap (χ * ψ) : Module.End R (HahnSeries Γ V)) =
      (twistLinearMap χ).comp (twistLinearMap ψ) := by
  ext x g
  rw [coeff_twistLinearMap, LinearMap.comp_apply, coeff_twistLinearMap, coeff_twistLinearMap,
    mul_apply, mul_smul]

/-- A unit-valued character acts on module-valued Hahn series by multiplying the
coefficient at each exponent by the corresponding unit. Products act by composition. -/
noncomputable def twistLinearEquiv :
    (Multiplicative Γ →* Rˣ) →* (HahnSeries Γ V ≃ₗ[R] HahnSeries Γ V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).toMonoidHom.comp
    (({ toFun := twistLinearMap
        map_one' := twistLinearMap_one
        map_mul' := twistLinearMap_mul } :
      (Multiplicative Γ →* R) →* Module.End R (HahnSeries Γ V)).comp
        (MonoidHom.compHom (Units.coeHom R))).toHomUnits

/-- Forgetting invertibility recovers the linear twist by the underlying character. -/
theorem twistLinearEquiv_apply (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ V) :
    twistLinearEquiv χ x = twistLinearMap ((Units.coeHom R).comp χ) x := by
  simp [twistLinearEquiv]

@[simp]
theorem coeff_twistLinearEquiv (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ V) (g : Γ) :
    (twistLinearEquiv χ x).coeff g = (χ (.ofAdd g) : R) • x.coeff g := by
  rw [twistLinearEquiv_apply, coeff_twistLinearMap, MonoidHom.comp_apply, Units.coeHom_apply]

@[simp]
theorem twistLinearEquiv_single (χ : Multiplicative Γ →* Rˣ) (g : Γ) (v : V) :
    twistLinearEquiv χ (single g v) = single g ((χ (.ofAdd g) : R) • v) := by
  rw [twistLinearEquiv_apply, twistLinearMap_single, MonoidHom.comp_apply, Units.coeHom_apply]

/-- The inverse twist is the twist by the pointwise inverse character. -/
theorem twistLinearEquiv_symm (χ : Multiplicative Γ →* Rˣ) :
    (twistLinearEquiv χ).symm = (twistLinearEquiv χ⁻¹ : HahnSeries Γ V ≃ₗ[R] HahnSeries Γ V) := by
  exact (map_inv (twistLinearEquiv (V := V)) χ).symm

@[simp]
theorem coeff_twistLinearEquiv_symm (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ V) (g : Γ) :
    ((twistLinearEquiv χ).symm x).coeff g = (((χ (.ofAdd g))⁻¹ : Rˣ) : R) • x.coeff g := by
  rw [twistLinearEquiv_symm, coeff_twistLinearEquiv, inv_apply]

@[simp]
theorem support_twistLinearEquiv (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ V) :
    (twistLinearEquiv χ x).support = x.support := by
  ext g
  simp only [mem_support, coeff_twistLinearEquiv, ne_eq, Units.isUnit, IsUnit.smul_eq_zero]

variable [IsOrderedCancelAddMonoid Γ]

open HahnModule in
/-- Twisting both factors of a convolution twists its value, even when some
character values are zero divisors and the supports shrink. -/
private theorem twistLinearMap_smul [Module A V] [IsScalarTower R A V]
    (χ : Multiplicative Γ →* R) (c : HahnSeries Γ A) (x : HahnModule Γ A V) :
    twistLinearMap χ ((of A).symm (c • x)) =
      (of A).symm (twistLinearMap χ c • of A (twistLinearMap χ ((of A).symm x))) := by
  ext a
  rw [coeff_twistLinearMap, HahnModule.coeff_smul, smul_sum,
    HahnModule.coeff_smul_left c.isPWO_support (support_twistLinearMap_subset χ c),
    Equiv.symm_apply_apply]
  -- Use the original supports in both sums, with zero summands off the twisted support.
  refine Eq.symm (sum_subset (vaddAntidiagonal_mono_right a
    (Set.VAddAntidiagonal.finite_of_isPWO c.isPWO_support ((of A).symm x).isPWO_support a) _
    (support_twistLinearMap_subset χ ((of A).symm x))) ?_ |>.trans ?_)
  · intro ij hij hij'
    simp only [mem_vaddAntidiagonal, mem_support, ne_eq, not_and] at hij hij'
    rw [not_not.1 fun h ↦ hij' hij.1 h hij.2.2, smul_zero]
  · refine sum_congr rfl fun ij hij ↦ ?_
    rw [mem_vaddAntidiagonal] at hij
    have he : ij.1 + ij.2 = a := hij.2.2
    rw [coeff_twistLinearMap, coeff_twistLinearMap, ← he, ofAdd_add, map_mul, mul_smul,
      smul_assoc, smul_comm (χ (Multiplicative.ofAdd ij.2))]

/-- The **twist** of Hahn series by a character `χ` of the exponent monoid: the `R`-algebra
endomorphism multiplying the coefficient of `t ^ g` by `χ g`. -/
noncomputable def twist (χ : Multiplicative Γ →* R) : HahnSeries Γ A →ₐ[R] HahnSeries Γ A where
  toFun := twistLinearMap χ
  map_one' := by
    rw [← single_zero_one, twistLinearMap_single, ofAdd_zero, map_one, one_smul]
  map_mul' x y := by
    simpa only [of_symm_smul_of_eq_mul, Equiv.symm_apply_apply] using
      twistLinearMap_smul χ x (HahnModule.of A y)
  map_zero' := (twistLinearMap χ).map_zero
  map_add' := (twistLinearMap χ).map_add
  commutes' r := by
    rw [algebraMap_apply, C_apply, twistLinearMap_single, ofAdd_zero, map_one, one_smul]

open HahnModule in
/-- The Hahn module twist is semilinear over the algebra twist. -/
theorem of_twistLinearMap_smul [Module A V] [IsScalarTower R A V]
    (χ : Multiplicative Γ →* R) (c : HahnSeries Γ A) (x : HahnModule Γ A V) :
    of A (twistLinearMap χ ((of A).symm (c • x))) =
      twist χ c • of A (twistLinearMap χ ((of A).symm x)) := by
  rw [twistLinearMap_smul, Equiv.apply_symm_apply]
  rfl

/-- The underlying linear map of the algebra twist is the module twist. -/
@[simp]
theorem twist_toLinearMap (χ : Multiplicative Γ →* R) :
    (twist χ : HahnSeries Γ A →ₐ[R] HahnSeries Γ A).toLinearMap = twistLinearMap χ := by
  ext x g
  rfl

/-- Twisting multiplies the coefficient of degree `g` by `χ (.ofAdd g)`. -/
@[simp]
theorem coeff_twist (χ : Multiplicative Γ →* R) (x : HahnSeries Γ A) (g : Γ) :
    (twist χ x).coeff g = χ (.ofAdd g) • x.coeff g :=
  coeff_twistLinearMap χ x g

/-- Twisting does not enlarge the support. -/
theorem support_twist_subset (χ : Multiplicative Γ →* R) (x : HahnSeries Γ A) :
    (twist χ x).support ⊆ x.support :=
  support_twistLinearMap_subset χ x

/-- The twist of the monomial `a t ^ g` by `χ` is `χ g a t ^ g`. -/
@[simp]
theorem twist_single (χ : Multiplicative Γ →* R) (g : Γ) (a : A) :
    twist χ (single g a) = single g (χ (.ofAdd g) • a) :=
  twistLinearMap_single χ g a

/-- Twisting by the trivial character is the identity. -/
@[simp]
theorem twist_one : twist (1 : Multiplicative Γ →* R) = AlgHom.id R (HahnSeries Γ A) := by
  ext x g
  simp

/-- Twisting by a product of characters is the composite of the twists. -/
theorem twist_mul (χ ψ : Multiplicative Γ →* R) :
    (twist (χ * ψ) : HahnSeries Γ A →ₐ[R] HahnSeries Γ A) = (twist χ).comp (twist ψ) := by
  ext x g
  simp [mul_smul]

/-- The twists by unit-valued characters, as a homomorphism to the `R`-algebra automorphisms of
`HahnSeries Γ A`: the automorphism attached to `χ` multiplies the coefficient of `t ^ g` by
`χ g`, and its inverse twists by `χ⁻¹` (`HahnSeries.twistEquiv_symm`). -/
noncomputable def twistEquiv :
    (Multiplicative Γ →* Rˣ) →* (HahnSeries Γ A ≃ₐ[R] HahnSeries Γ A) :=
  (AlgEquiv.algHomUnitsEquiv R (HahnSeries Γ A)).toMonoidHom.comp
    (({ toFun := twist
        map_one' := twist_one
        map_mul' := twist_mul } :
      (Multiplicative Γ →* R) →* (HahnSeries Γ A →ₐ[R] HahnSeries Γ A)).comp
        (MonoidHom.compHom (Units.coeHom R))).toHomUnits

/-- The automorphism attached to a unit-valued character `χ` is the twist by `χ`. -/
theorem twistEquiv_apply (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ A) :
    twistEquiv χ x = twist ((Units.coeHom R).comp χ) x := by
  rw [twistEquiv, AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply, MonoidHom.comp_apply,
    MonoidHom.compHom_apply_apply, MonoidHom.coe_mk, OneHom.coe_mk]

/-- The automorphism attached to a unit-valued character `χ` multiplies the coefficient of `t ^ g`
by `χ g`. -/
@[simp]
theorem coeff_twistEquiv (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ A) (g : Γ) :
    (twistEquiv χ x).coeff g = (χ (.ofAdd g) : R) • x.coeff g := by
  rw [twistEquiv_apply, coeff_twist, MonoidHom.comp_apply, Units.coeHom_apply]

/-- Forgetting multiplication gives the module-valued twist. -/
@[simp]
theorem twistEquiv_toLinearEquiv (χ : Multiplicative Γ →* Rˣ) :
    (twistEquiv χ : HahnSeries Γ A ≃ₐ[R] HahnSeries Γ A).toLinearEquiv =
      twistLinearEquiv χ := by
  ext x g
  simp

/-- The automorphism attached to a unit-valued character `χ` sends the monomial `a t ^ g` to
`χ g a t ^ g`. -/
@[simp]
theorem twistEquiv_single (χ : Multiplicative Γ →* Rˣ) (g : Γ) (a : A) :
    twistEquiv χ (single g a) = single g ((χ (.ofAdd g) : R) • a) := by
  rw [twistEquiv_apply, twist_single, MonoidHom.comp_apply, Units.coeHom_apply]

/-- The inverse of the automorphism attached to a unit-valued character `χ` is the automorphism
attached to `χ⁻¹`. -/
theorem twistEquiv_symm (χ : Multiplicative Γ →* Rˣ) :
    (twistEquiv χ).symm = (twistEquiv χ⁻¹ : HahnSeries Γ A ≃ₐ[R] HahnSeries Γ A) := by
  rw [← AlgEquiv.aut_inv, ← map_inv]

/-- The inverse of the automorphism attached to a unit-valued character `χ` multiplies the
coefficient of `t ^ g` by the inverse of `χ g`. -/
@[simp]
theorem coeff_twistEquiv_symm (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ A) (g : Γ) :
    ((twistEquiv χ).symm x).coeff g = (((χ (.ofAdd g))⁻¹ : Rˣ) : R) • x.coeff g := by
  rw [twistEquiv_symm, coeff_twistEquiv, inv_apply]

/-- Twisting by a unit-valued character preserves the support. -/
@[simp]
theorem support_twistEquiv (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ A) :
    (twistEquiv χ x).support = x.support := by
  ext g
  simp only [mem_support, coeff_twistEquiv, ne_eq, Units.isUnit, IsUnit.smul_eq_zero]

/-- Twisting by a unit-valued character preserves the order. -/
@[simp]
theorem orderTop_twistEquiv (χ : Multiplicative Γ →* Rˣ) (x : HahnSeries Γ A) :
    (twistEquiv χ x).orderTop = x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  rw [orderTop_of_ne_zero hx,
    orderTop_of_ne_zero ((map_ne_zero_iff _ (twistEquiv χ).injective).mpr hx)]
  simp only [support_twistEquiv]

end HahnSeries
