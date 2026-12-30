/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Valuation subrings of compatible valuations

When a valuation `v : Valuation R Γ₀` is compatible with a `ValuativeRel` structure on `R`, its
integer ring `v.integer` agrees with the canonical valuation ring
`(ValuativeRel.valuation R).integer`. Over a field `K`, this yields the canonical ring isomorphism
`Valuation.valuationSubringEquivInteger : v.valuationSubring ≃+* (ValuativeRel.valuation K).integer`,
which acts as the identity on underlying field elements.

## Main definitions

* `Valuation.valuationSubringEquivInteger`: identification `v.valuationSubring ≃+* 𝒪[K]` for a
  valuation `v` compatible with a `ValuativeRel` structure on a field `K`.

## Main results

* `Valuation.integer_eq_valuativeRel_integer`: a valuation compatible with a `ValuativeRel`
  structure has the same integer ring as `ValuativeRel.valuation R`.
* `Valuation.coe_valuationSubringEquivInteger_apply` and
  `Valuation.coe_valuationSubringEquivInteger_symm_apply`: on underlying field elements,
  `Valuation.valuationSubringEquivInteger` and its inverse are the identity.
-/

public section

namespace Valuation

/-- A valuation compatible with a `ValuativeRel` structure has the same integer ring as the
canonical valuation `ValuativeRel.valuation R`. -/
theorem integer_eq_valuativeRel_integer {R Γ₀ : Type*} [Ring R] [ValuativeRel R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) [v.Compatible] :
    v.integer = (ValuativeRel.valuation R).integer := by
  ext x
  exact (ValuativeRel.isEquiv v (ValuativeRel.valuation R)).le_one_iff_le_one

/-- Identification `v.valuationSubring ≃+* 𝒪[K]` for a valuation `v` compatible with a
`ValuativeRel` structure on a field `K`. -/
noncomputable def valuationSubringEquivInteger {K Γ₀ : Type*} [Field K] [ValuativeRel K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [v.Compatible] :
    v.valuationSubring ≃+* (ValuativeRel.valuation K).integer :=
  RingEquiv.subringCongr v.integer_eq_valuativeRel_integer

/-- On underlying field elements, `Valuation.valuationSubringEquivInteger` is the identity. -/
@[simp]
theorem coe_valuationSubringEquivInteger_apply {K Γ₀ : Type*} [Field K] [ValuativeRel K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [v.Compatible]
    (x : v.valuationSubring) :
    (v.valuationSubringEquivInteger x : K) = x :=
  RingEquiv.coe_subringCongr_apply _ x

/-- On underlying field elements, `(Valuation.valuationSubringEquivInteger v).symm` is the
identity. -/
@[simp]
theorem coe_valuationSubringEquivInteger_symm_apply {K Γ₀ : Type*} [Field K] [ValuativeRel K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [v.Compatible]
    (x : (ValuativeRel.valuation K).integer) :
    (v.valuationSubringEquivInteger.symm x : K) = x := by
  rw [valuationSubringEquivInteger, RingEquiv.subringCongr_symm]
  exact RingEquiv.coe_subringCongr_apply _ x

end Valuation
