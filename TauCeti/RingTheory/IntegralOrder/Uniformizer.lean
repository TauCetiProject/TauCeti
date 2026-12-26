/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Uniformizer maximality and orders in the fraction algebra

For an order `Λ` over a discrete valuation ring `D` with fraction field `K`, inverting a
uniformizer in `Λ` gives its ambient `K`-algebra `E`. Consequently maximality at the uniformizer
is equivalent to maximality among all `D`-orders in `E`, including when `E` is not reduced.
The same comparison holds for any principal localization of the base ring, so the main
argument is stated with `IsLocalization.Away π K`. For a DVR this instance is supplied by
`Irreducible.isLocalizationAway_fractionRing`; the `ℤ_p` specialization is stated explicitly.

This comparison permits localization-based maximality tests on finite algebras to be used
with orders embedded in their fraction algebras. It requires neither a field structure on `E`
nor a nondegenerate trace pairing.

The localization of the order is identified using
`Submodule.isLocalizedModule_subtype_of_span_eq_top` and Mathlib's
`isLocalizedModule_iff_isLocalization`.
-/

public section

namespace TauCeti.IntegralOrder

section Localization

variable {D K E : Type*} [CommRing D] [CommRing K] [CommRing E]
  [Algebra D K] [Algebra D E] [Algebra K E] [IsScalarTower D K E]
  {π : D} [IsLocalization.Away π K] {Λ : Subalgebra D E}

/-- If `K = D[1/π]` and `Λ` is a `D`-order in a commutative `K`-algebra, then maximality of
`Λ` inside `Λ[1/π]` is equivalent to absence of proper finite overorders in that algebra.
The ambient algebra may have nilpotents. -/
theorem isMaximalAt_iff_isMaximalOrder (hΛ : IsOrder K Λ) :
    IsMaximalAt π Λ ↔ IsMaximalOrder K Λ := by
  have := hΛ.finite
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Λ (Submonoid.powers π)) E :=
    isLocalizedModule_iff_isLocalization.1
      (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top (Submonoid.powers π)
        hΛ.span_eq_top)
  have : IsLocalization.Away (algebraMap D Λ π) E := by
    simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using hloc
  rw [isMaximalAt_iff_forall_isIntegral_of_isLocalization (E := E) π]
  refine ⟨fun h ↦ ⟨hΛ, fun Γ hΓ _ x hx ↦ ?_⟩, fun h x hx ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h x (hΓ.isIntegral hx)
    exact ha ▸ a.property
  · exact ⟨⟨x, h.mem_of_isIntegral hx⟩, rfl⟩

end Localization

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
