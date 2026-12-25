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
# Field extensions with an integral or finite extension of valuation subrings

Let `w` be a valuation on a field `L` extending a valuation `v` on a subfield `K`. If the valuation
subring of `w` is integral over that of `v`, it is the integral closure of the latter in `L`. So it
depends only on `v`, and `w` is equivalent to its composite with every `K`-automorphism of `L`. If
the extension of valuation subrings is finite, then so is `L / K`; the proof passes to the fraction
fields using integrality and localization.

## Main results

* `Valuation.HasExtension.isIntegralClosure_valuationSubring`: an integral extension of valuation
  subrings is an integral closure.
* `Valuation.HasExtension.isEquiv_comap_algEquiv`: `w ∘ σ` is equivalent to `w` for `σ ∈ Gal(L/K)`.
* `Valuation.moduleFinite_of_moduleFinite_valuationSubring`: `L / K` is finite if the extension of
  valuation subrings is.
-/

public section

open scoped nonZeroDivisors

namespace Valuation

namespace HasExtension

variable {K Γ L Δ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ] [Algebra K L] (v : Valuation K Γ) (w : Valuation L Δ)
  [v.HasExtension w] [Algebra.IsIntegral v.valuationSubring w.valuationSubring]

/-- If the valuation subring of an extension `w` of `v` is integral over that of `v`, it is the
integral closure of that of `v`. -/
theorem isIntegralClosure_valuationSubring :
    IsIntegralClosure w.valuationSubring v.valuationSubring L :=
  IsIntegralClosure.of_isIntegrallyClosed _ _ _

include v in
/-- If the valuation subring of an extension `w` of `v` to `L` is integral over that of `v`, every
`K`-automorphism `σ` of `L` preserves `w`, up to equivalence. -/
theorem isEquiv_comap_algEquiv (σ : L ≃ₐ[K] L) : (w.comap (σ : L →+* L)).IsEquiv w := by
  have := isIntegralClosure_valuationSubring v w
  have hw (x : L) : w x ≤ 1 ↔ IsIntegral v.valuationSubring x := by
    rw [IsIntegralClosure.isIntegral_iff (A := w.valuationSubring)]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  refine isEquiv_iff_val_le_one.2 fun {x} ↦ ?_
  rw [comap_apply, hw, hw]
  exact isIntegral_algEquiv (σ.restrictScalars v.valuationSubring)

end HasExtension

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
    HasExtension.isIntegralClosure_valuationSubring v w
  have : IsLocalization (Algebra.algebraMapSubmonoid w.valuationSubring v.valuationSubring⁰) L :=
    IsIntegralClosure.isLocalization v.valuationSubring K L w.valuationSubring
  exact Module.Finite.of_isLocalization v.valuationSubring w.valuationSubring v.valuationSubring⁰

end Valuation
