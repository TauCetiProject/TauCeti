/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite products of ideals

In a nontrivial commutative semiring without zero divisors, for instance a domain, a product of
ideals indexed by a finite set is zero exactly when one of the factors is zero
(`Ideal.prod_eq_bot`). Mathlib states this for multisets of ideals of a domain, as
`Ideal.multiset_prod_eq_bot`.
-/

public section

namespace Ideal

/-- In a nontrivial commutative semiring without zero divisors, for instance a domain, a finite
product of ideals is zero exactly when one of the factors is zero. This is the `Finset` form of
`Ideal.multiset_prod_eq_bot`. -/
@[simp]
theorem prod_eq_bot {R ι : Type*} [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    {s : Finset ι} {J : ι → Ideal R} :
    ∏ i ∈ s, J i = ⊥ ↔ ∃ i ∈ s, J i = ⊥ :=
  Finset.prod_eq_zero_iff

end Ideal
