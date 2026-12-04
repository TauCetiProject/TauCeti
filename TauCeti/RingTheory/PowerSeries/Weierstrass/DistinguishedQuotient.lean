/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly

/-!
# Nonzerodivisors on the quotient by a distinguished polynomial

Let `A` be a ring complete for an ideal `I` and `g ∈ A[u]` a polynomial distinguished at `I`.
By Weierstrass division, `A⟦u⟧ ⧸ (g) ≃ A[u] ⧸ (g)` is a free `A`-module
(`PowerSeries.IsWeierstrassFactorizationAt.free_quotient`). Hence every nonzerodivisor of `A`
stays a nonzerodivisor on `A⟦u⟧ ⧸ (g)`. This is the transversality of prisms whose ring is a
power series ring, such as the Breuil–Kisin prism `(W(k)⟦u⟧, (E))` and the `q`-de Rham prism
`(ℤ_p⟦q - 1⟧, ([p]_q))` (Bhatt and Scholze, Example 2.20 and Example 3.3).

## Main results

* `Polynomial.IsDistinguishedAt.isLeftRegular_algebraMap_quotient_span_coe`: nonzerodivisors of
  `A` stay nonzerodivisors on `A⟦u⟧ ⧸ (g)` for a distinguished polynomial `g`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 and Example 3.3.
-/

public section

open scoped PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {g : Polynomial A}

/-- **Nonzerodivisors of `A` stay nonzerodivisors on `A⟦u⟧ ⧸ (g)`** for a polynomial `g`
distinguished at an ideal `I` for which `A` is complete: by Weierstrass division the quotient is
`A[u] ⧸ (g)`, a free `A`-module. -/
theorem isLeftRegular_algebraMap_quotient_span_coe (hg : g.IsDistinguishedAt I) {a : A}
    (ha : IsRegular a) :
    IsLeftRegular (algebraMap A (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)}) a) := by
  have := hg.isWeierstrassFactorizationAt.free_quotient
  exact (isSMulRegular_algebraMap_iff (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)})).mpr
    (Module.IsTorsionFree.isSMulRegular ha)

end Polynomial.IsDistinguishedAt
