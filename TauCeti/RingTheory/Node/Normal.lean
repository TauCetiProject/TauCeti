/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Node.Coordinate.Open
import TauCeti.RingTheory.Node.Coordinate.Quotient
import TauCeti.RingTheory.Node.Flat

/-!
# For `a ≠ 0`, the algebra `xy = a` over a normal domain is a normal domain

Let `a` be a nonzero element of a domain `R`. Then `R[x, y] ⧸ (xy - a)` is a domain, and it is
integrally closed if `R` is. No finiteness hypothesis on `R` is made. For `a = 0` both statements
fail: `x` and `y` are then zero divisors, and the two branches of the node are separated by an
integral element (`TauCeti.NodeAlgebra.not_isIntegrallyClosed`).

Inverting either coordinate gives the Laurent polynomial ring over `R`, which is a normal domain if
`R` is, and each coordinate is a nonzerodivisor modulo the other. For `a ≠ 0` the coordinates are
also nonzerodivisors, and the nodal algebra is the intersection of these two localizations in its
fraction field, hence normal if `R` is.

## Main results

* `TauCeti.NodeAlgebra.isDomain`: over a domain, the algebra of `xy = a` with `a ≠ 0` is a domain.
* `TauCeti.NodeAlgebra.isIntegrallyClosed_of_isLocalizationAway_coord`: over an integrally closed
  domain, the localization at a coordinate is integrally closed, for every `a`.
* `TauCeti.NodeAlgebra.isIntegrallyClosed`: over an integrally closed domain, the algebra of
  `xy = a` with `a ≠ 0` is integrally closed.

## References

* [Stacks Project, Example 55.14.1](https://stacks.math.columbia.edu/tag/0CDC), where `R` is a
  discrete valuation ring.
-/

public section

open Polynomial

namespace TauCeti.NodeAlgebra

variable {R : Type*} [CommRing R] [IsDomain R] {a : R}

/-- Over a domain, the algebra of `xy = a` with `a ≠ 0` is a domain. -/
theorem isDomain (ha : a ≠ 0) : IsDomain (NodeAlgebra R a) := by
  have : IsDomain (Localization.Away (X : R[X])) :=
    IsLocalization.isDomain_localization (M := .powers (X : R[X]))
      (Submonoid.powers_le.mpr monic_X.mem_nonZeroDivisors)
  have : IsDomain (Localization.Away (coord a 0)) :=
    (localizationAwayCoordEquiv a 0).toMulEquiv.isDomain
  exact (IsLocalization.injective (Localization.Away (coord a 0)) (Submonoid.powers_le.mpr
    (coord_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha) 0))).isDomain (algebraMap _ _)

/-- Over an integrally closed domain, the localization of the nodal algebra at a coordinate is
integrally closed, being a Laurent polynomial ring. This includes the split node `a = 0`. -/
theorem isIntegrallyClosed_of_isLocalizationAway_coord [IsIntegrallyClosed R] (a : R) (i : Fin 2)
    (S : Type*) [CommRing S] [Algebra (NodeAlgebra R a) S] [IsLocalization.Away (coord a i) S] :
    IsIntegrallyClosed S := by
  have : IsIntegrallyClosed (Localization.Away (X : R[X])) :=
    isIntegrallyClosed_of_isLocalization (R := R[X]) _ (.powers X)
      (Submonoid.powers_le.mpr monic_X.mem_nonZeroDivisors)
  let e := (localizationAwayCoordEquiv a i).symm.toRingEquiv.trans
    (IsLocalization.algEquiv (.powers (coord a i)) _ S).toRingEquiv
  exact .of_equiv e

/-- **The algebra of `xy = a` with `a ≠ 0` is normal.** Over an integrally closed domain, this
algebra is integrally closed. -/
theorem isIntegrallyClosed [IsIntegrallyClosed R] (ha : a ≠ 0) :
    IsIntegrallyClosed (NodeAlgebra R a) := by
  have := isDomain ha
  have (i : Fin 2) := isIntegrallyClosed_of_isLocalizationAway_coord a i
    (Localization.Away (coord a i))
  exact .of_localizationAway_of_forall_dvd (y := coord a 1) (S := Localization.Away (coord a 0))
    (T := Localization.Away (coord a 1))
    (isRegular_iff_mem_nonZeroDivisors.mpr
      (coord_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha) 0)).left.isSMulRegular
    fun _ ↦ coord_dvd_of_dvd_coord_one_sub_mul (i := 0)

end TauCeti.NodeAlgebra
