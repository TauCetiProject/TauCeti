/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Products of primitive roots of unity of coprime orders

In a commutative monoid, the product of a primitive `a`-th root of unity and a primitive `b`-th
root of unity, for coprime `a` and `b`, is a primitive `a * b`-th root of unity, since commuting
elements of coprime orders have the product of their orders as the order of their product.

## Main results

* `IsPrimitiveRoot.mul_of_coprime`: a product of primitive roots of unity of coprime orders is a
  primitive root of unity of the product order.
-/

public section

namespace IsPrimitiveRoot

variable {M : Type*} [CommMonoid M] {ζ ξ : M} {a b : ℕ}

/-- The product of a primitive `a`-th and a primitive `b`-th root of unity, for coprime `a` and
`b`, is a primitive `a * b`-th root of unity. -/
theorem mul_of_coprime (hζ : IsPrimitiveRoot ζ a) (hξ : IsPrimitiveRoot ξ b) (h : a.Coprime b) :
    IsPrimitiveRoot (ζ * ξ) (a * b) := by
  rw [hζ.eq_orderOf, hξ.eq_orderOf] at h ⊢
  rw [IsPrimitiveRoot.iff_orderOf, (Commute.all ζ ξ).orderOf_mul_eq_mul_orderOf_of_coprime h]

end IsPrimitiveRoot
