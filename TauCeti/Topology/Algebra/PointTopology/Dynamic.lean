/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology on dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and let `A` be
a commutative `R`-algebra with a T1 topology. The points of the dynamic unipotent subgroup `U(λ)`
are the points of a closed subgroup scheme, so they are closed in `G(A)`. If `A` is locally compact
with continuous addition and multiplication and the base change of `U(λ)` to `A` is of finite type,
they are a locally compact group.

## Main results

* `BialgHom.isClosed_unipotent`: `U(λ)(A)` is closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the base change of
  `U(λ)` to `A` is of finite type.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.PointTopology
open scoped TensorProduct

namespace BialgHom

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] [T1Space A] (l : H →ₐc[R] LaurentPolynomial R)

/-- The points of the dynamic unipotent subgroup are closed in the points of the ambient group. -/
theorem isClosed_unipotent : IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact isClosed_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

/-- The points of a dynamic unipotent subgroup with values in a locally compact T1 ring `A` form a
locally compact group when the base change of the subgroup to `A` is of finite type, in particular
when the subgroup is. The ambient group need not be of finite type. -/
instance locallyCompactSpace_unipotent [IsTopologicalSemiring A] [LocallyCompactSpace A]
    [Algebra.FiniteType A (A ⊗[R] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))] :
    LocallyCompactSpace (unipotent A l) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

end BialgHom
