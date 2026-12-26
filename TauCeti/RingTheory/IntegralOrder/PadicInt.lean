/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Maximality of orders over the p-adic integers

For an order over `ℤ_[p]`, maximality at `p` is equivalent to maximality among finite
overorders in its ambient `ℚ_[p]`-algebra, including when that algebra is not reduced.
This specializes `TauCeti.IntegralOrder.isMaximalAt_iff_isMaximalOrder` using
`Irreducible.isLocalizationAway_fractionRing` for the uniformizer `p`.
-/

public section

namespace TauCeti.IntegralOrder

/-- For an order over the `p`-adic integers, the localization predicate at `p` is equivalent
to maximality among orders in its `p`-adic fraction algebra, also for degenerate algebras. -/
theorem isMaximalAt_padicInt_iff_isMaximalOrder (p : ℕ) [Fact p.Prime]
    {E : Type*} [CommRing E] [Algebra ℤ_[p] E] [Algebra ℚ_[p] E]
    [IsScalarTower ℤ_[p] ℚ_[p] E] {Λ : Subalgebra ℤ_[p] E} (hΛ : IsOrder ℚ_[p] Λ) :
    IsMaximalAt (p : ℤ_[p]) Λ ↔ IsMaximalOrder ℚ_[p] Λ := by
  have : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
    PadicInt.irreducible_p.isLocalizationAway_fractionRing
  exact isMaximalAt_iff_isMaximalOrder hΛ

end TauCeti.IntegralOrder
