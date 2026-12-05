/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Basic properties of fractional ideals

Mathlib proves that the submodules of an algebra without zero divisors have no zero divisors and
that the fractional ideals of a Dedekind domain form a cancellative monoid with zero. Between the
two sits the general fact recorded here, pulled back from the submodule instance along the injective
coercion `FractionalIdeal.coeToSubmodule`: the fractional ideals of any commutative ring inside an
algebra without zero divisors have no zero divisors, so a product of nonzero fractional ideals is
nonzero. In particular the nonzero fractional ideals of an order in a number field, which need not
be invertible, form the submonoid `(FractionalIdeal O⁰ K)⁰`.

A fractional ideal of a ring that is not a field is a proper subset of the fraction field
(`FractionalIdeal.exists_notMem_of_not_isField`): in a number field `K`, no fractional ideal of
`𝓞 K` is all of `K`.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]

/-- A product of fractional ideals is zero only if a factor is, when the ambient algebra has no
zero divisors. -/
instance [NoZeroDivisors P] : NoZeroDivisors (FractionalIdeal S P) :=
  coeToSubmodule_injective.noZeroDivisors _ coeToSubmodule_zero coeToSubmodule_mul

/-- A fractional ideal of a ring `R` that is not a field omits some element of the fraction field
`K` of `R`. -/
theorem exists_notMem_of_not_isField {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hR : ¬IsField R) (I : FractionalIdeal R⁰ K) : ∃ x : K, x ∉ I := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  by_contra! h
  obtain ⟨a, ha, hI⟩ := I.isFractional
  refine hR ((IsFractionRing.surjective_iff_isField (K := K)).1 fun x ↦ ?_)
  have ha0 : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero ha)
  obtain ⟨y, hy⟩ := hI (x / algebraMap R K a) (h _)
  exact ⟨y, by rw [hy, Algebra.smul_def, mul_div_cancel₀ _ ha0]⟩

end FractionalIdeal
