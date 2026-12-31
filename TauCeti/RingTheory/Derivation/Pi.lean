/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations into a product of modules

A family of derivations `D i : A → M i` bundles into one derivation `Derivation.pi D` of `A` with
values in the product `∀ i, M i`, whose `i`-th coordinate is `D i`. Through the universal property
of the Kähler differentials, such a derivation into a product detects linear independence of
differential forms coordinate by coordinate; the main example is the family of Euler derivations
of a Laurent ring.

## Main definitions

* `Derivation.pi`: the derivation into a product of modules with given coordinates.
-/

public section

namespace Derivation

variable {R A ι : Type*} {M : ι → Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)] [∀ i, Module R (M i)]

/-- The derivation into the product `∀ i, M i` of modules whose `i`-th coordinate is the
derivation `D i`. -/
def pi (D : ∀ i, Derivation R A (M i)) : Derivation R A (∀ i, M i) where
  toLinearMap := LinearMap.pi fun i ↦ (D i).toLinearMap
  map_one_eq_zero' := funext fun i ↦ (D i).map_one_eq_zero
  leibniz' f g := funext fun i ↦ by simp [Derivation.leibniz]

/-- The `i`-th coordinate of `Derivation.pi D` is the derivation `D i`. -/
@[simp]
theorem pi_apply (D : ∀ i, Derivation R A (M i)) (f : A) (i : ι) : pi D f i = D i f :=
  (rfl)

/-- A derivation into a product equals `pi D` if and only if each coordinate equals `D i`. -/
theorem eq_pi_iff (D : ∀ i, Derivation R A (M i)) (E : Derivation R A (∀ i, M i)) :
    E = pi D ↔ ∀ i f, E f i = D i f := by
  refine ⟨fun h i f ↦ by rw [h, pi_apply], fun h ↦ ?_⟩
  ext f i
  exact h i f

/-- The product of zero derivations is zero. -/
@[simp]
theorem pi_zero : pi (0 : ∀ i, Derivation R A (M i)) = 0 := by
  ext f i
  simp

/-- `Derivation.pi` preserves addition. -/
@[simp]
theorem pi_add (D E : ∀ i, Derivation R A (M i)) : pi (D + E) = pi D + pi E := by
  ext f i
  simp

/-- `Derivation.pi` preserves `A`-scalar multiplication. -/
@[simp]
theorem pi_smul [∀ i, SMulCommClass R A (M i)] (a : A) (D : ∀ i, Derivation R A (M i)) :
    pi (a • D) = a • pi D := by
  ext f i
  simp

/-- The universal property of a product for derivations: derivations into `∀ i, M i` are
`A`-linearly equivalent to families of derivations into each `M i`. -/
def piEquiv [∀ i, SMulCommClass R A (M i)] :
    (∀ i, Derivation R A (M i)) ≃ₗ[A] Derivation R A (∀ i, M i) where
  toFun := pi
  map_add' := pi_add
  map_smul' := pi_smul
  invFun E i :=
    { toLinearMap := (LinearMap.proj (R := R) i).comp E.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' f g := by simp [Derivation.leibniz] }
  left_inv D := by ext i f; rfl
  right_inv E := by ext f i; rfl

/-- Applying `piEquiv` gives `Derivation.pi`. -/
@[simp]
theorem piEquiv_apply [∀ i, SMulCommClass R A (M i)] (D : ∀ i, Derivation R A (M i)) :
    piEquiv D = pi D :=
  (rfl)

/-- Evaluating the `i`-th coordinate of `piEquiv.symm E` at `f` gives `E f i`. -/
@[simp]
theorem piEquiv_symm_apply_apply [∀ i, SMulCommClass R A (M i)] (E : Derivation R A (∀ i, M i))
    (i : ι) (f : A) : piEquiv.symm E i f = E f i :=
  (rfl)

/-- The inverse of `piEquiv` projects onto the `i`-th coordinate derivation via `compDer`. -/
theorem piEquiv_symm_apply [∀ i, IsScalarTower R A (M i)] (E : Derivation R A (∀ i, M i))
    (i : ι) : piEquiv.symm E i = (LinearMap.proj i).compDer E := by
  ext f
  simp

end Derivation
