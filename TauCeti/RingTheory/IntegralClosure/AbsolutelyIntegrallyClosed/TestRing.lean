/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Splitting
public import TauCeti.RingTheory.TestRing

import TauCeti.RingTheory.Valuation.Ideal.Map

/-!
# Test rings `B / J B` of valuation rings

Let `D` be absolutely integrally closed, `γ : D →+* K` a map to a field and `B` a valuation ring of
`K` containing the image of `D`. For a radical ideal `J` of `D`, the quotient `B / J B` by the
extended ideal is a test ring: `B` is one, and `J B` is radical
(`Ideal.IsRadical.map_of_isAbsolutelyIntegrallyClosed`). For other absolutely integrally closed
subrings `B` this can fail: for `J = 0`, `B / J B = B` is a domain, so it is a test ring only if
of any two elements of `B` one divides the other.

## Main definitions and results

* `TauCeti.absolutelyIntegrallyClosedSubrings.isTestRing_quotient_extendedIdeal`: `B / J B` is a
  test ring.
* `TauCeti.absolutelyIntegrallyClosedSubrings.quotientTestRing`: `B / J B` as an object of
  `TestRingCat`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` (the radicality step of
`isAcyclicOver_of_mem_or_inv_mem`).
-/

public section

namespace TauCeti.absolutelyIntegrallyClosedSubrings

universe u

/-- If `D` is absolutely integrally closed, `J` is a radical ideal of `D` and `B` is a valuation
ring of `K` containing the image of `D`, then `B / J B` is a test ring: `B` is one, and `J B` is
radical. -/
theorem isTestRing_quotient_extendedIdeal {D : Type*} [CommRing D] [IsAbsolutelyIntegrallyClosed D]
    {K : Type*} [Field K] {γ : D →+* K} {J : Ideal D} (hJ : J.IsRadical)
    (B : absolutelyIntegrallyClosedSubrings γ) (hB : ∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    IsTestRing (B.val ⧸ extendedIdeal J B) := by
  let V := ValuationSubring.ofSubring B.val hB
  have : IsAbsolutelyIntegrallyClosed V := inferInstanceAs (IsAbsolutelyIntegrallyClosed B.val)
  have : IsTestRing V := IsTestRing.of_preValuationRing
  exact IsTestRing.quotient (A := V) (hJ.map_of_isAbsolutelyIntegrallyClosed (W := V) (toRingHom B))

/-- The test ring `B / J B` for a valuation ring `B` and a radical ideal `J`. -/
abbrev quotientTestRing {D : Type u} [CommRing D] [IsAbsolutelyIntegrallyClosed D] {K : Type u}
    [Field K] {γ : D →+* K} {J : Ideal D} (hJ : J.IsRadical)
    (B : absolutelyIntegrallyClosedSubrings γ) (hB : ∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    TestRingCat.{u} :=
  ⟨(quotientFunctor J γ).obj B,
    (CommRingCat.isTestRing_iff _).mpr (isTestRing_quotient_extendedIdeal hJ B hB)⟩

end TauCeti.absolutelyIntegrallyClosedSubrings

