/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Continuity
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv

/-!
# Invariance of boundedness and power-boundedness under changes of affinoid norm

Over a complete, nontrivially normed ultrametric field, an algebra isomorphism between
complete ultrametric normed commutative algebras with affinoid target preserves and
reflects norm-bounded sets (`IsAffinoidAlgebra.isBounded_image_iff`) and power-bounded elements
(`IsAffinoidAlgebra.isPowerBounded_apply_iff`). Both results use
`IsAffinoidAlgebra.toContinuousAlgEquiv` to obtain continuity in both directions. Applying them
to the identity algebra isomorphism compares two complete ultrametric norms on the same algebra.
-/

public section

namespace TauCeti.IsAffinoidAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

/-- An algebra isomorphism onto a completely normed affinoid algebra preserves and reflects
norm-bounded sets when the source is also complete and the norms are ultrametric. -/
theorem isBounded_image_iff (hB : IsAffinoidAlgebra K B) (e : A ≃ₐ[K] B) {S : Set A} :
    Bornology.IsBounded (e '' S) ↔ Bornology.IsBounded S := by
  simpa only [ContinuousAlgEquiv.coe_coeCLE, coe_toContinuousAlgEquiv] using
    (hB.toContinuousAlgEquiv e : A ≃L[K] B).isBounded_image_iff (s := S)

/-- An algebra isomorphism onto a completely normed affinoid algebra preserves and reflects
power-bounded elements when the source is also complete and the norms are ultrametric. -/
theorem isPowerBounded_apply_iff (hB : IsAffinoidAlgebra K B) (e : A ≃ₐ[K] B) {a : A} :
    Huber.IsPowerBounded (e a) ↔ Huber.IsPowerBounded a := by
  -- Not a simp lemma: the left-hand side does not determine the affinoid witness.
  simpa only [coe_toContinuousAlgEquiv] using
    (hB.toContinuousAlgEquiv e).isPowerBounded_apply_iff (a := a)

end TauCeti.IsAffinoidAlgebra
