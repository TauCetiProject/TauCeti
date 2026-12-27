/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.SesquilinearForm
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian

/-!
# The invariant sesquilinear form on a permutation representation

Let `R` be a commutative star semiring and `X` a type with an action of a group `G`. The form
`MonoidAlgebra.sesqForm` on `R[X]`, for which the basis `X` is orthonormal, is invariant under the
permutation representation `Representation.ofMulAction R G X`.

## Main results

* `Representation.sesqForm_ofMulAction`: the form is invariant.
* `Representation.isInvariantSesqForm_sesqForm`: the same, as a
  `Representation.IsInvariantSesqForm`.

## References

* J.-P. Serre, *Linear representations of finite groups*, §1.3.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {R G X : Type*} [CommSemiring R] [StarRing R] [Group G] [MulAction G X]

/-- The form on `R[X]` is invariant under the permutation representation of `G`. -/
@[simp]
theorem sesqForm_ofMulAction (g : G) (f' f : R[X]) :
    MonoidAlgebra.sesqForm (ofMulAction R G X g f') (ofMulAction R G X g f) =
      MonoidAlgebra.sesqForm f' f := by
  have h : MonoidAlgebra.map (starRingEnd R : R →+ R) (ofMulAction R G X g f') =
      ofMulAction R G X g (MonoidAlgebra.map (starRingEnd R : R →+ R) f') :=
    MonoidAlgebra.map_mapDomain (starRingEnd R : R →+ R) (g • ·) f'
  rw [MonoidAlgebra.sesqForm_eq_permutationForm, MonoidAlgebra.sesqForm_eq_permutationForm, h,
    TauCeti.permutationForm_ofMulAction_invariant]

/-- The form on `R[X]` is an invariant sesquilinear form for the permutation representation. -/
theorem isInvariantSesqForm_sesqForm :
    IsInvariantSesqForm (ofMulAction R G X) MonoidAlgebra.sesqForm :=
  isInvariantSesqForm_iff.2 sesqForm_ofMulAction

end Representation
