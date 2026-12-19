/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import TauCeti.RingTheory.Norm.Projective

/-!
# The integral norm of a finite projective algebra

For a finite projective extension of integrally closed domains,
`Algebra.intNorm_eq_projectiveNorm` identifies the norm defined using fraction fields
with the determinant of multiplication over the base ring.
-/

public section

attribute [local instance] FractionRing.liftAlgebra in
/-- For a finite projective extension of integrally closed domains, the norm defined
using the fraction fields agrees with the determinant of multiplication. -/
theorem Algebra.intNorm_eq_projectiveNorm (R S : Type*) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra R S] [Module.Finite R S] [Module.Projective R S] :
    Algebra.intNorm R S = Algebra.projectiveNorm R := by
  ext x
  apply IsFractionRing.injective R (FractionRing R)
  rw [Algebra.algebraMap_intNorm_fractionRing, ← Algebra.projectiveNorm_baseChange_tmul,
    Algebra.projectiveNorm_eq_norm, ← Algebra.norm_eq_of_algEquiv
      (Algebra.IsPushout.equiv R (FractionRing R) S (FractionRing S)),
    Algebra.IsPushout.equiv_tmul, map_one, one_mul]
