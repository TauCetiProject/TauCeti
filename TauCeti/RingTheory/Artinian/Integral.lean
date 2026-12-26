/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Descent of Artinianity along integral extensions
-/

public section

namespace TauCeti

/-- A reduced subring over which an Artinian ring is integral is Artinian. -/
theorem isArtinianRing_of_isIntegral_of_faithfulSMul (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] [IsArtinianRing B] [IsReduced A] :
    IsArtinianRing A := by
  have hsurj := Algebra.IsIntegral.comap_surjective A B
  have : Finite (PrimeSpectrum A) := Finite.of_surjective _ hsurj
  have hmax (p : PrimeSpectrum A) : p.asIdeal.IsMaximal := by
    obtain ⟨q, rfl⟩ := hsurj p
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (algebraMap_isIntegral_iff.mpr inferInstance) q.asIdeal
  have : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.mpr fun I hI ↦ hmax ⟨I, hI⟩
  have : IsSemilocalRing A := (isSemilocalRing_iff_finite_maximalSpectrum A).mpr
    (Finite.of_injective _ MaximalSpectrum.toPrimeSpectrum_injective)
  have hss : IsSemisimpleRing (A ⧸ Ring.jacobson A) := inferInstance
  rw [Ring.jacobson_eq_nilradical_of_krullDimLE_zero,
    nilradical_eq_bot_iff.mpr inferInstance] at hss
  exact (RingEquiv.quotientBot A).isArtinianRing

end TauCeti
