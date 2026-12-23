/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extending ring homomorphisms to a fraction field

Let `F` be the fraction field of a commutative ring `A`. A ring homomorphism from `A` to a field
extends to `F` exactly when it is injective.

## Main results

* `IsFractionRing.exists_comp_algebraMap_eq_iff_injective`: the criterion. The extension is
  Mathlib's `IsFractionRing.lift`, and it is unique by `IsFractionRing.ringHom_ext`.
-/

public section

namespace IsFractionRing

/-- A ring homomorphism from a commutative ring `A` to a field extends to the fraction field `F` of
`A` if and only if it is injective. -/
theorem exists_comp_algebraMap_eq_iff_injective {A F K : Type*} [CommRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field K] (φ : A →+* K) :
    (∃ g : F →+* K, g.comp (algebraMap A F) = φ) ↔ Function.Injective φ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.injective.comp (IsFractionRing.injective A F)
  · exact fun h => ⟨lift h, IsLocalization.lift_comp _⟩

end IsFractionRing
