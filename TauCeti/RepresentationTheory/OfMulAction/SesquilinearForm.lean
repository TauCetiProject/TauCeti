/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single x r => simp [coeff_ofMulAction]

/-- The form on `R[X]` is an invariant sesquilinear form for the permutation representation. -/
theorem isInvariantSesqForm_sesqForm :
    IsInvariantSesqForm (ofMulAction R G X) MonoidAlgebra.sesqForm :=
  isInvariantSesqForm_iff.2 sesqForm_ofMulAction

end Representation
