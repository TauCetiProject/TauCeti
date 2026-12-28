/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.BaseChangeEquiv

/-!
# Naturality of the equivalence removing an inner completion

A linear map of modules can be extended and completed directly or
first completed over the starting ring. The canonical equivalences
between the two results identify the induced morphisms.
-/

public noncomputable section

open scoped TensorProduct

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J) (hI : I.FG)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N)

local notation "F" => LinearMap.baseChange S (LinearMap.restrictScalars R (map I f))

theorem baseChangeOfEquiv_symm_naturality (x : AdicCompletion J (S ⊗[R] M)) :
    (baseChangeOfEquiv h hI N).symm (map J (f.baseChange S) x) =
      map J (F) ((baseChangeOfEquiv h hI M).symm x) := by
  have he : (of I N).baseChange S ∘ₗ f.baseChange S = (F) ∘ₗ (of I M).baseChange S := by
    ext m
    simp [map_of]
  rw [baseChangeOfEquiv_symm_apply, baseChangeOfEquiv_symm_apply,
    map_comp_apply, map_comp_apply, he]

theorem baseChangeOfEquiv_naturality (x : AdicCompletion J (S ⊗[R] AdicCompletion I M)) :
    baseChangeOfEquiv h hI N (map J (F) x) =
      map J (f.baseChange S) (baseChangeOfEquiv h hI M x) := by
  apply (baseChangeOfEquiv h hI N).symm.injective
  rw [LinearEquiv.symm_apply_apply, baseChangeOfEquiv_symm_naturality,
    LinearEquiv.symm_apply_apply]

include h hI in
/-- Completing before extension and then completing again does not change
the bijectivity of the induced map. -/
theorem map_baseChange_map_bijective_iff :
    Function.Bijective (map J (F)) ↔ Function.Bijective (map J (f.baseChange S)) := by
  have he : baseChangeOfEquiv h hI N ∘ map J (F) =
      map J (f.baseChange S) ∘ baseChangeOfEquiv h hI M :=
    funext (baseChangeOfEquiv_naturality h hI f)
  rw [← Function.Bijective.of_comp_iff' (baseChangeOfEquiv h hI N).bijective,
    he, Function.Bijective.of_comp_iff _ (baseChangeOfEquiv h hI M).bijective]

end AdicCompletion
