/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Finiteness of field extensions from their valuation subrings

For compatible valuations on a field extension, finiteness of the extension of valuation
subrings implies finiteness of the field extension. The proof passes to the fraction fields
using integrality and localization.
-/

public section

open scoped nonZeroDivisors

namespace Valuation

variable {K Γ L Δ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ] [Algebra K L] (v : Valuation K Γ) (w : Valuation L Δ)
  [v.HasExtension w] [Module.Finite v.valuationSubring w.valuationSubring]

include v w in
/-- A finite extension of compatible valuation subrings gives a finite extension of their
fraction fields. -/
theorem moduleFinite_of_moduleFinite_valuationSubring : Module.Finite K L := by
  have : Algebra.IsAlgebraic K L :=
    isAlgebraic_of_isFractionRing v.valuationSubring w.valuationSubring K L
  have : IsIntegralClosure w.valuationSubring v.valuationSubring L :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid w.valuationSubring v.valuationSubring⁰) L :=
    IsIntegralClosure.isLocalization v.valuationSubring K L w.valuationSubring
  exact Module.Finite.of_isLocalization v.valuationSubring w.valuationSubring v.valuationSubring⁰

end Valuation
