/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# Continuous first cohomology and an invertible subgroup index

The general restriction–corestriction criterion of `CoprimeDescent` gives bijectivity of
restriction onto the conjugation invariants for an open normal subgroup of finite index when
index multiplication is invertible. Here the index is assumed to act by a unit of the coefficient
semiring, including continuous vector-space coefficients over a characteristic-zero field.
No discreteness or bounded exponent assumption is required.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §1.5–1.6,
  for restriction and corestriction.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM

variable {G : Type uG} {M : Type uM} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Restriction onto the conjugation invariants for continuous module coefficients when the
subgroup index acts by a unit of the coefficient semiring. -/
theorem explicitResConj1_bijective_of_isUnit (R : Type*) [Semiring R] [Module R M]
    [SMulCommClass G R M] [ContinuousConstSMul R M]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G))
    (hR : IsUnit (N.index : R)) : Function.Bijective (explicitResConj1 G M N) := by
  have hbij (A : Type (max uG uM)) [AddCommMonoid A] [Module R A] :
      Function.Bijective (N.index • · : A → A) := by
    simpa only [Nat.cast_smul_eq_nsmul] using hR.smul_bijective (β := A)
  exact explicitResConj1_bijective_of_index_nsmul N hN (hbij (H1 G M)) (hbij (H1 N M)).injective

/-- Restriction onto the conjugation invariants for continuous vector-space coefficients over
a characteristic-zero field. -/
theorem explicitResConj1_bijective_of_charZero (R : Type*) [Field R] [CharZero R] [Module R M]
    [SMulCommClass G R M] [ContinuousConstSMul R M]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G)) :
    Function.Bijective (explicitResConj1 G M N) :=
  explicitResConj1_bijective_of_isUnit R N hN
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero))

end TauCeti.ContCohomology
