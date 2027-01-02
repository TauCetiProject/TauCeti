/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GlobalDimension.Weak

/-!
# Global dimension of principal left ideal domains

For a noncommutative ring `R`, Mathlib's `Ideal R` is the type of left ideals, so
`IsPrincipalIdealRing R` says that every left ideal of `R` is principal. If moreover `R` has no
zero divisors, every module has projective dimension at most `1`
(`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`), so `R` is left hereditary: its
left global dimension is at most `1` (`TauCeti.globalDimension_le_one_of_isPrincipalIdealRing`).

Unless `R` is a division ring or the zero ring, it has a nonzero element that is not a unit, so it
is not von Neumann regular (`TauCeti.isVonNeumannRegularRing_iff_forall_isUnit`), and in
particular not semisimple. Its left global dimension and its weak global dimension are then both
`1` (`TauCeti.globalDimension_eq_one_of_isPrincipalIdealRing`,
`TauCeti.weakGlobalDimension_eq_one_of_isPrincipalIdealRing`), by the corresponding statements for
left hereditary rings (`TauCeti.globalDimension_eq_one_iff_not_isSemisimpleRing`) and for rings of
weak global dimension at most `1`
(`TauCeti.weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularRing`). Both are the case of the
one-object category `SingleObj Rᵐᵒᵖ` of statements for preadditive categories
(`TauCeti.ModCat.globalDimension_eq_one_iff_not_isSemisimpleCategory`,
`TauCeti.ModCat.weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularCategory`).

The right global dimension of such a ring is at least its weak global dimension `1`
(`TauCeti.weakGlobalDimension_le_globalDimension_mulOpposite`), and it can be strictly larger:
Jategaonkar's principal left ideal domains have right global dimension `n` for any `1 ≤ n ≤ ∞`.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, proof of Theorem 4.10, p. 438, for principal left ideal domains that are not
  division rings having left global dimension `1`, and Theorem 4.10 for their right global
  dimension.
-/

public section

universe v u

namespace TauCeti

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] [Small.{v} R]

/-- **A principal left ideal ring without zero divisors is left hereditary**: its left global
dimension is at most `1`, since every module has projective dimension at most `1`
(`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). -/
theorem globalDimension_le_one_of_isPrincipalIdealRing : globalDimension.{v} R ≤ 1 :=
  (CategoryTheory.Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 1).2 fun _ ↦
    inferInstance

/-- **A principal left ideal domain that is not a division ring has weak global dimension `1`.**
If every left ideal of a ring `R` without zero divisors is principal and some nonzero element of
`R` is not a unit, then `R` has weak global dimension `1`. -/
theorem weakGlobalDimension_eq_one_of_isPrincipalIdealRing {a : R} (ha : a ≠ 0)
    (ha' : ¬ IsUnit a) : weakGlobalDimension.{v} R = 1 :=
  (weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularRing R
    ((weakGlobalDimension_le_globalDimension R).trans
      globalDimension_le_one_of_isPrincipalIdealRing)).2
      fun h ↦ ha' (isVonNeumannRegularRing_iff_forall_isUnit.1 h a ha)

/-- **A principal left ideal domain that is not a division ring has left global dimension `1`.**
If every left ideal of a ring `R` without zero divisors is principal and some nonzero element of
`R` is not a unit, then `R` has left global dimension `1`. -/
theorem globalDimension_eq_one_of_isPrincipalIdealRing {a : R} (ha : a ≠ 0) (ha' : ¬ IsUnit a) :
    globalDimension.{v} R = 1 :=
  (globalDimension_eq_one_iff_not_isSemisimpleRing R
    globalDimension_le_one_of_isPrincipalIdealRing).2
      fun _ ↦ ha' (isVonNeumannRegularRing_iff_forall_isUnit.1 inferInstance a ha)

end TauCeti
