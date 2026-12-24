/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Power series of operators

Let `S` be an algebra over a commutative semiring `A`. A power series `Φ = ∑ Φₙ Xⁿ` whose
coefficients are `A`-linear endomorphisms of `S` acts on `S⟦X⟧` by
`Φ (∑ sⱼ Xʲ) = ∑ₙ (∑_{i + j = n} Φᵢ sⱼ) Xⁿ`. The action is `A⟦X⟧`-linear, and every `A⟦X⟧`-linear
endomorphism of `S⟦X⟧` arises in this way from a unique series, because it is determined by its
values on the constant series. No continuity is assumed.

So identities between `A⟦X⟧`-linear operators on `S⟦X⟧`, such as formal differential or difference
operators, can be checked in the ring of power series over `Module.End A S`. In particular an
operator is invertible as soon as its constant term is, by `PowerSeries.isUnit_iff_constantCoeff`.

## Main definitions

* `PowerSeries.endEquiv A S`: the ring isomorphism from power series over `Module.End A S` to
  `Module.End A⟦X⟧ S⟦X⟧`.
* `AlgHom.mapPowerSeries φ`: the change of coefficients along a homomorphism `φ` of `A`-algebras, as
  a homomorphism of `A⟦X⟧`-algebras.

## Main results

* `PowerSeries.linearMap_ext_C`: an `A⟦X⟧`-linear map between power series rings is determined by
  its values on the constant series.
* `PowerSeries.coeff_endEquiv_apply`, `PowerSeries.coeff_endEquiv_apply_C`: the formula for the
  action.
* `PowerSeries.commute_endEquiv`: series with commuting coefficients act by commuting operators.
-/

public section

noncomputable section

open Finset

namespace PowerSeries

variable {A S T : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S] [CommSemiring T]
  [Algebra A T]

/-- Let `S` be an algebra over an `R`-algebra `A`. Then `R` acts on `S⟦X⟧` through `A⟦X⟧`. -/
instance isScalarTower_powerSeries {R : Type*} [CommSemiring R] [Algebra R A] [Algebra R S]
    [IsScalarTower R A S] : IsScalarTower R A⟦X⟧ S⟦X⟧ :=
  .of_algebraMap_eq fun r ↦ by
    rw [algebraMap_apply, algebraMap_apply, algebraMap_C, ← IsScalarTower.algebraMap_apply]

/-- An `A⟦X⟧`-linear map between power series rings is determined by its values on the constant
series. No continuity is assumed. -/
@[ext high]
theorem linearMap_ext_C {f g : S⟦X⟧ →ₗ[A⟦X⟧] T⟦X⟧} (h : ∀ s, f (C s) = g (C s)) : f = g := by
  -- Subtracting the constant term leaves a multiple of the scalar `X`.
  have hX (f : S⟦X⟧ →ₗ[A⟦X⟧] T⟦X⟧) (φ : S⟦X⟧) : f (X * φ) = X * f φ := by
    rw [← X_smul_eq_X_mul (A := A), map_smul, X_smul_eq_X_mul]
  have key (n : ℕ) : ∀ φ, coeff n (f φ) = coeff n (g φ) := by
    induction n with
    | zero =>
      intro φ
      rw [eq_X_mul_shift_add_const φ]
      simp [hX, h]
    | succ n ih =>
      intro φ
      rw [eq_X_mul_shift_add_const φ]
      simp only [map_add, h, hX, coeff_succ_X_mul, ih]
  exact LinearMap.ext fun φ ↦ PowerSeries.ext fun n ↦ key n φ

/-- The `A⟦X⟧`-linear endomorphism of `S⟦X⟧` given by a power series of operators. -/
private def endAction (Φ : (Module.End A S)⟦X⟧) : Module.End A⟦X⟧ S⟦X⟧ where
  toFun f := mk fun n ↦ ∑ p ∈ antidiagonal n, coeff p.1 Φ (coeff p.2 f)
  map_add' f g := by
    ext n
    simp [sum_add_distrib]
  map_smul' a f := by
    ext n
    simp only [Algebra.smul_def, algebraMap_apply'', coeff_mk, coeff_mul, map_sum, coeff_map,
      RingHom.id_apply]
    simp only [← Algebra.smul_def, map_smul, smul_sum, sum_sigma']
    refine sum_nbij' (fun ⟨⟨i, _⟩, ⟨k, l⟩⟩ ↦ ⟨(k, i + l), (i, l)⟩)
      (fun ⟨⟨k, _⟩, ⟨i, l⟩⟩ ↦ ⟨(i, k + l), (k, l)⟩) ?_ ?_ ?_ ?_ ?_ <;>
      aesop (add simp [add_left_comm])

@[simp]
private theorem coeff_endAction (Φ : (Module.End A S)⟦X⟧) (f : S⟦X⟧) (n : ℕ) :
    coeff n (endAction Φ f) = ∑ p ∈ antidiagonal n, coeff p.1 Φ (coeff p.2 f) :=
  coeff_mk n fun n ↦ ∑ p ∈ antidiagonal n, coeff p.1 Φ (coeff p.2 f)

private theorem coeff_endAction_C (Φ : (Module.End A S)⟦X⟧) (s : S) (n : ℕ) :
    coeff n (endAction Φ (C s)) = coeff n Φ s := by
  rw [coeff_endAction, sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hp hne
    have : j ≠ 0 := by rintro rfl; simp_all
    simp [coeff_C, this]
  · simp

variable (A S) in
/-- **Power series of operators are operators on power series.** The ring isomorphism sending a
power series `Φ` of `A`-linear endomorphisms of `S` to the `A⟦X⟧`-linear endomorphism
`∑ sⱼ Xʲ ↦ ∑ₙ (∑_{i + j = n} Φᵢ sⱼ) Xⁿ` of `S⟦X⟧`. The inverse reads off the coefficients of the
values on the constant series. -/
def endEquiv : (Module.End A S)⟦X⟧ ≃+* Module.End A⟦X⟧ S⟦X⟧ where
  toFun := endAction
  invFun f := mk fun n ↦
    { toFun s := coeff n (f (C s))
      map_add' s t := by simp
      map_smul' a s := by
        rw [← C_smul_C, map_smul, Algebra.smul_def, algebraMap_apply'', map_C, coeff_C_mul,
          RingHom.id_apply, Algebra.smul_def] }
  left_inv Φ := by
    ext n s
    simp only [coeff_mk]
    exact coeff_endAction_C Φ s n
  right_inv f := linearMap_ext_C fun s ↦ by
    ext n
    rw [coeff_endAction_C, coeff_mk, LinearMap.coe_mk, AddHom.coe_mk]
  map_mul' Φ Ψ := linearMap_ext_C fun s ↦ by
    ext n
    simp only [mul_apply_eq_comp, coeff_endAction_C, coeff_endAction Φ, coeff_mul,
      LinearMap.sum_apply]
  map_add' Φ Ψ := linearMap_ext_C fun s ↦ by
    ext n
    simp only [LinearMap.add_apply, map_add, coeff_endAction_C]

/-- The coefficients of the action of a power series of operators. -/
theorem coeff_endEquiv_apply (Φ : (Module.End A S)⟦X⟧) (f : S⟦X⟧) (n : ℕ) :
    coeff n (endEquiv A S Φ f) = ∑ p ∈ antidiagonal n, coeff p.1 Φ (coeff p.2 f) :=
  coeff_endAction Φ f n

/-- On a constant series, a power series of operators acts coefficientwise. -/
@[simp]
theorem coeff_endEquiv_apply_C (Φ : (Module.End A S)⟦X⟧) (s : S) (n : ℕ) :
    coeff n (endEquiv A S Φ (C s)) = coeff n Φ s :=
  coeff_endAction_C Φ s n

/-- The coefficients of the series of an operator are read off from its values on constants. -/
@[simp]
theorem coeff_endEquiv_symm_apply (f : Module.End A⟦X⟧ S⟦X⟧) (s : S) (n : ℕ) :
    coeff n ((endEquiv A S).symm f) s = coeff n (f (C s)) := by
  rw [← coeff_endEquiv_apply_C, RingEquiv.apply_symm_apply]

/-- The constant term of the action is the action of the constant term. -/
@[simp]
theorem constantCoeff_endEquiv_apply (Φ : (Module.End A S)⟦X⟧) (f : S⟦X⟧) :
    constantCoeff (endEquiv A S Φ f) = constantCoeff Φ (constantCoeff f) := by
  simpa using coeff_endEquiv_apply Φ f 0

/-- A constant series of operators acts on every coefficient. -/
@[simp]
theorem coeff_endEquiv_C_apply (φ : Module.End A S) (f : S⟦X⟧) (n : ℕ) :
    coeff n (endEquiv A S (C φ) f) = φ (coeff n f) := by
  rw [coeff_endEquiv_apply, sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hp hne
    have : i ≠ 0 := by rintro rfl; simp_all
    simp [coeff_C, this]
  · simp

/-- The series `X` acts as the scalar `X`. -/
@[simp]
theorem endEquiv_X : endEquiv A S X = (X : A⟦X⟧) • 1 := linearMap_ext_C fun s ↦ by
  ext n
  rcases n with - | - | n <;> simp [X_smul_eq_X_mul, coeff_X]

/-- Series of operators whose coefficients commute act by commuting operators. -/
theorem commute_endEquiv {Φ Ψ : (Module.End A S)⟦X⟧}
    (h : ∀ i j, Commute (coeff i Φ) (coeff j Ψ)) :
    Commute (endEquiv A S Φ) (endEquiv A S Ψ) := by
  refine Commute.map (PowerSeries.ext fun n ↦ ?_) (endEquiv A S)
  rw [coeff_mul, coeff_mul, ← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ h p.2 p.1

end PowerSeries

namespace AlgHom

open PowerSeries

variable {A S T : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S] [CommSemiring T]
  [Algebra A T]

/-- The map `S⟦X⟧ → T⟦X⟧` applying a homomorphism `φ : S → T` of `A`-algebras to every coefficient,
as a homomorphism of `A⟦X⟧`-algebras. `PowerSeries.mapAlgHom φ` is the same map as a homomorphism of
`A`-algebras. -/
def mapPowerSeries (φ : S →ₐ[A] T) : S⟦X⟧ →ₐ[A⟦X⟧] T⟦X⟧ where
  toRingHom := PowerSeries.map (φ : S →+* T)
  commutes' a := by
    ext n
    simp [algebraMap_apply'']

/-- `AlgHom.mapPowerSeries φ` is the change of coefficients `PowerSeries.map φ`. -/
@[simp]
theorem mapPowerSeries_apply (φ : S →ₐ[A] T) (f : S⟦X⟧) :
    φ.mapPowerSeries f = PowerSeries.map (φ : S →+* T) f :=
  (rfl)

end AlgHom
