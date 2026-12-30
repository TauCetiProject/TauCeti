/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# The point topology on dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and let `A` be
a commutative `R`-algebra with a T1 topology. The points of the dynamic unipotent subgroup `U(λ)`
are the points of a closed subgroup scheme, so they are closed in `G(A)`. If `A` is locally compact
with continuous addition and multiplication and `U(λ)` is of finite type, they are a locally compact
group.

## Main results

* `BialgHom.isClosed_unipotent`: `U(λ)(A)` is closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.PointTopology

namespace BialgHom

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] [T1Space A] (l : H →ₐc[R] LaurentPolynomial R)

/-- The points of the dynamic unipotent subgroup are closed in the points of the ambient group. -/
theorem isClosed_unipotent : IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact isClosed_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

/-- The points of a dynamic unipotent subgroup of finite type, with values in a locally compact
ring, form a locally compact group. The ambient group need not be of finite type. -/
instance locallyCompactSpace_unipotent [IsTopologicalSemiring A] [LocallyCompactSpace A]
    [Algebra.FiniteType R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    LocallyCompactSpace (unipotent A l) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact (quotientPointsContinuousMulEquiv A (.of R H)
    l.unipotentDefiningHopfIdeal).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

end BialgHom
