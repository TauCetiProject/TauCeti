/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Pontryagin self-duality of a topological ring through a character

Let `A` be a commutative topological ring and `ψ` a continuous additive character of `A` with
values in the unit circle. Every `y : A` gives the continuous character `x ↦ ψ (x y)` of `A`, and
`AddChar.mulShiftDual ψ hψ : Multiplicative A →* PontryaginDual (Multiplicative A)` is the
resulting homomorphism. This file shows that it is an isomorphism of topological groups as soon
as it is bijective and `A` is locally compact and σ-compact, by the open mapping theorem for
σ-compact groups (`MonoidHom.isOpenMap_of_sigmaCompact`); the Pontryagin dual is locally compact,
hence a Baire space. Bijectivity amounts to two conditions on `ψ`:

* injectivity is primitivity of `ψ`: `ψ (· y)` is trivial only for `y = 0`
  (`AddChar.mulShiftDual_injective`);
* surjectivity says that every continuous character is `ψ (a ·)` for some `a`
  (`AddChar.mulShiftDual_surjective`).

Both conditions pass from `ψ` to `ψ (u ·)` for a unit `u` (`AddChar.IsPrimitive.mulShift_of_isUnit`,
`AddChar.exists_eq_mulShift_mulShift_of_isUnit`).

## Main definitions

* `AddChar.toPontryaginDual`: a continuous additive character as an element of the Pontryagin
  dual.
* `AddChar.mulShiftDual`: `y ↦ (x ↦ ψ (x y))`.
* `AddChar.mulShiftContinuousMulEquiv`: the topological isomorphism of `A` onto its Pontryagin
  dual.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§2.2, 4.1.
-/

public section

noncomputable section

open Function

namespace AddChar

section Group

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

/-- A continuous additive character of `A`, as an element of the Pontryagin dual of
`Multiplicative A`. -/
@[expose] def toPontryaginDual (χ : AddChar A Circle) (hχ : Continuous χ) :
    PontryaginDual (Multiplicative A) where
  toMonoidHom := toMonoidHomEquiv χ
  continuous_toFun := hχ.comp continuous_toAdd

/-- `toPontryaginDual` evaluates the character. -/
@[simp]
theorem toPontryaginDual_apply (χ : AddChar A Circle) (hχ : Continuous χ) (x : A) :
    χ.toPontryaginDual hχ (.ofAdd x) = χ x :=
  (rfl)

end Group

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (ψ : AddChar A Circle)

/-- **The multiplication pairing into the Pontryagin dual**: `y ↦ (x ↦ ψ (x y))`, as a
homomorphism from `A` to its Pontryagin dual. -/
def mulShiftDual (hψ : Continuous ψ) : Multiplicative A →* PontryaginDual (Multiplicative A) where
  toFun y := (ψ.mulShift y.toAdd).toPontryaginDual (hψ.comp (continuous_const.mul continuous_id))
  map_one' := PontryaginDual.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp
  map_mul' y y' := PontryaginDual.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    change ψ ((y * y').toAdd * x) = ψ (y.toAdd * x) * ψ (y'.toAdd * x)
    rw [toAdd_mul, add_mul, map_add_eq_mul]

/-- `mulShiftDual` sends `y` to the character `x ↦ ψ (x y)`. -/
@[simp]
theorem mulShiftDual_apply_apply (hψ : Continuous ψ) (y x : A) :
    mulShiftDual ψ hψ (.ofAdd y) (.ofAdd x) = ψ (x * y) := by
  simp [mulShiftDual, mul_comm]

variable {ψ}

/-- `mulShiftDual` is continuous for the compact-open topology on the Pontryagin dual. -/
theorem continuous_mulShiftDual (hψ : Continuous ψ) : Continuous (mulShiftDual ψ hψ) := by
  refine (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous_iff.2 ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact hψ.comp ((continuous_toAdd.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd))

/-- **Injectivity of the multiplication pairing** for a primitive character `ψ`. -/
theorem mulShiftDual_injective (hψ : Continuous ψ) (hprim : ψ.IsPrimitive) :
    Injective (mulShiftDual ψ hψ) := by
  intro y y' h
  refine Multiplicative.toAdd.injective
    (to_mulShift_inj_of_isPrimitive hprim (DFunLike.ext _ _ fun x ↦ ?_))
  have := DFunLike.congr_fun h (.ofAdd x)
  rw [← ofAdd_toAdd y, ← ofAdd_toAdd y', mulShiftDual_apply_apply, mulShiftDual_apply_apply]
    at this
  rw [mulShift_apply, mulShift_apply, mul_comm, this, mul_comm]

/-- **Surjectivity of the multiplication pairing** when every continuous character of `A` is
`ψ (a ·)` for some `a`. -/
theorem mulShiftDual_surjective (hψ : Continuous ψ)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Surjective (mulShiftDual ψ hψ) := by
  intro χ
  obtain ⟨a, ha⟩ := hsurj (toMonoidHomEquiv.symm χ.toMonoidHom) (χ.continuous.comp continuous_ofAdd)
  refine ⟨.ofAdd a, PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [mulShiftDual_apply_apply, mul_comm, ← mulShift_apply, ← ha]
  rfl

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- A primitive character stays primitive after scaling by a unit. -/
theorem IsPrimitive.mulShift_of_isUnit (hprim : ψ.IsPrimitive) {u : A} (hu : IsUnit u) :
    (ψ.mulShift u).IsPrimitive := fun a ha ↦ by
  rw [mulShift_mulShift]
  exact hprim fun h ↦ ha (hu.mul_right_eq_zero.mp h)

omit [IsTopologicalRing A] in
/-- If every continuous character of `A` is `ψ (a ·)` for some `a`, then for a unit `u` every
continuous character is also `ψ (u a ·)` for some `a`. -/
theorem exists_eq_mulShift_mulShift_of_isUnit
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) {u : A}
    (hu : IsUnit u) (χ : AddChar A Circle) (hχ : Continuous χ) :
    ∃ a, χ = (ψ.mulShift u).mulShift a := by
  obtain ⟨b, rfl⟩ := hsurj χ hχ
  exact ⟨hu.unit⁻¹ * b, by rw [mulShift_mulShift, ← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩

section OpenMapping

variable [LocallyCompactSpace A] [SigmaCompactSpace A]


variable (ψ) in
/-- **Pontryagin self-duality of a ring through a character.** For a locally compact,
σ-compact commutative topological ring `A` and a continuous primitive character `ψ` of `A`
such that every continuous character is `ψ (a ·)` for some `a`, `y ↦ (x ↦ ψ (x y))` is an
isomorphism of topological groups from `A` onto its Pontryagin dual. -/
def mulShiftContinuousMulEquiv (hψ : Continuous ψ) (hprim : ψ.IsPrimitive)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Multiplicative A ≃ₜ* PontryaginDual (Multiplicative A) :=
  -- `Multiplicative A` is definitionally `A`, so it inherits σ-compactness.
  have : SigmaCompactSpace (Multiplicative A) := ‹SigmaCompactSpace A›
  have hs := mulShiftDual_surjective hψ hsurj
  let e := MulEquiv.ofBijective (mulShiftDual ψ hψ) ⟨mulShiftDual_injective hψ hprim, hs⟩
  { e with
    continuous_toFun := continuous_mulShiftDual hψ
    continuous_invFun := (Equiv.toHomeomorphOfContinuousOpen e.toEquiv
      (continuous_mulShiftDual hψ)
      ((mulShiftDual ψ hψ).isOpenMap_of_sigmaCompact hs
        (continuous_mulShiftDual hψ))).symm.continuous }

/-- `mulShiftContinuousMulEquiv` sends `y` to the character `x ↦ ψ (x y)`. -/
@[simp]
theorem mulShiftContinuousMulEquiv_apply_apply (hψ : Continuous ψ) (hprim : ψ.IsPrimitive)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (y x : A) :
    mulShiftContinuousMulEquiv ψ hψ hprim hsurj (.ofAdd y) (.ofAdd x) = ψ (x * y) :=
  mulShiftDual_apply_apply ψ hψ y x

end OpenMapping

end AddChar
