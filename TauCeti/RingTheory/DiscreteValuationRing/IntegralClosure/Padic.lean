/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-!
# Discrete valuation rings of p-adic extensions

`integralClosure.isDiscreteValuationRing_padicInt` makes the integral closure of the p-adic
integers in a finite extension of the p-adic field a DVR. It uses
`TauCeti.integralClosure.isDiscreteValuationRing` with the p-adic field as the fraction field.
-/

public section

/-- The p-adic integers act faithfully on every field extension of the p-adic numbers. -/
instance (priority := low) PadicInt.faithfulSMul_of_isScalarTower {p : ℕ} [Fact p.Prime]
    {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] :
    FaithfulSMul ℤ_[p] Ω :=
  FaithfulSMul.of_field_isFractionRing ℤ_[p] Ω ℚ_[p] Ω

namespace TauCeti.integralClosure

/-- The integral closure of `ℤ_[p]` in a finite extension of `ℚ_[p]` is a DVR. -/
instance isDiscreteValuationRing_padicInt {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] :
    IsDiscreteValuationRing (integralClosure ℤ_[p] K) :=
  isDiscreteValuationRing ℤ_[p] ℚ_[p] K

end TauCeti.integralClosure
