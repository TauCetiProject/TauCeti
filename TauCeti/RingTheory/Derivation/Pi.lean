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

end Derivation
