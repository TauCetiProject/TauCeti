/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Continuity

/-!
# Invariance of boundedness and integral elements under changes of affinoid norm

The equivalence `IsAffinoidAlgebra.toContinuousAlgEquiv` preserves and reflects
norm-bounded sets (`IsAffinoidAlgebra.bounded_iff_of_toContinuousAlgEquiv`) and
power-bounded elements
(`IsAffinoidAlgebra.isPowerBounded_iff_of_toContinuousAlgEquiv`). Applying these results
to the identity algebra isomorphism compares two complete norms on the same algebra.
-/

public section

namespace ContinuousLinearEquiv

/-- A continuous linear equivalence preserves and reflects bounded sets. -/
theorem isBounded_image_iff {K : Type*} [NontriviallyNormedField K] {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] [NormedSpace K A] [NormedSpace K B]
    (f : A ≃L[K] B) {S : Set A} : Bornology.IsBounded (f '' S) ↔ Bornology.IsBounded S := by
  refine ⟨fun h ↦ ?_, f.lipschitzWith.isBounded_image⟩
  have hS : f.symm '' (f '' S) = S := f.left_inv.image_image S
  simpa only [hS] using f.symm.lipschitzWith.isBounded_image h

end ContinuousLinearEquiv

namespace TauCeti.IsAffinoidAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

/-- Under `toContinuousAlgEquiv`, a set is norm-bounded exactly when its image is. -/
theorem bounded_iff_of_toContinuousAlgEquiv (hB : IsAffinoidAlgebra K B) (e : A ≃ₐ[K] B)
    {S : Set A} :
    Bornology.IsBounded ((hB.toContinuousAlgEquiv e) '' S) ↔ Bornology.IsBounded S := by
  let f : A ≃L[K] B := (hB.toContinuousAlgEquiv e).toContinuousLinearEquiv
  exact f.isBounded_image_iff

/-- Under `toContinuousAlgEquiv`, an element is power-bounded exactly when its image is. -/
theorem isPowerBounded_iff_of_toContinuousAlgEquiv (hB : IsAffinoidAlgebra K B) (e : A ≃ₐ[K] B)
    {a : A} :
    Huber.IsPowerBounded (hB.toContinuousAlgEquiv e a) ↔ Huber.IsPowerBounded a := by
  let f : A ≃A[K] B := hB.toContinuousAlgEquiv e
  have hf : Huber.IsPowerBounded (f a) ↔ Huber.IsPowerBounded a :=
    Huber.isPowerBounded_ringEquiv_iff f.toAlgEquiv.toRingEquiv f.continuous f.symm.continuous
  exact hf

end TauCeti.IsAffinoidAlgebra
