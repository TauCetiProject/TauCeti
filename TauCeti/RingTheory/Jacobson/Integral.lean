/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Integral algebras over semilocal rings

For an integral algebra over a commutative semilocal ring, the extended Jacobson radical
cuts out precisely the maximal ideals of the algebra. If the algebra is also quasi-finite,
each closed fiber has finitely many points, and the algebra is semilocal.
-/

public section

namespace TauCeti

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [IsSemilocalRing R]
  [Algebra.IsIntegral R S]

/-- Over a semilocal ring, the radical of the extended Jacobson radical is the Jacobson
radical of the integral algebra. -/
theorem radical_map_jacobson_of_isIntegral :
    ((Ring.jacobson R).map (algebraMap R S)).radical = Ring.jacobson S := by
  refine le_antisymm ((Ring.isRadical_jacobson S).radical_le_iff.mpr
    (Ideal.map_le_ringJacobson_of_isIntegral le_rfl)) ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, hPrime⟩ ↦ ?_
  have hMax : (P.under R).IsMaximal :=
    (jacobson_le_iff_isMaximal_of_isPrime R (P.under R)).mp
      (Ideal.map_le_iff_le_comap.mp hP)
  have := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) P hMax
  exact Ring.jacobson_le_of_isMaximal P

/-- An integral quasi-finite algebra over a commutative semilocal ring is semilocal.
This applies in particular to module-finite algebras. -/
theorem IsSemilocalRing.of_isIntegral_of_quasiFinite [Algebra.QuasiFinite R S] :
    IsSemilocalRing S := by
  have := (isSemilocalRing_iff_finite_maximalSpectrum R).mp ‹IsSemilocalRing R›
  exact (isSemilocalRing_iff_finite_maximalSpectrum S).mpr
    (finite_maximalSpectrum_of_isIntegral_of_quasiFinite R)

end TauCeti
