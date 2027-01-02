/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Extension of scalars of a polynomial ring along the identity

Over the base ring itself, the identification `A ⊗[R] R[X_σ] ≃ A[X_σ]` of
`MvPolynomial.algebraTensorAlgEquiv` is the left unitor `R ⊗[R] R[X_σ] ≃ R[X_σ]`. This passes from
the action of points over a general algebra on polynomial functions to the action of points over
the base ring.

## Main results

* `MvPolynomial.algebraTensorAlgEquiv_self_apply`: over the base ring, `algebraTensorAlgEquiv` is
  `TensorProduct.lid`.
-/

public section

open scoped TensorProduct

namespace MvPolynomial

/-- Over the base ring itself, the identification `R ⊗[R] R[X_σ] ≃ R[X_σ]` is the left unitor. -/
theorem algebraTensorAlgEquiv_self_apply {R σ : Type*} [CommSemiring R]
    (x : R ⊗[R] MvPolynomial σ R) :
    algebraTensorAlgEquiv R R x = TensorProduct.lid R _ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => simp [algebraTensorAlgEquiv_tmul, map_id]
  | add u v hu hv => simp only [map_add, hu, hv]

end MvPolynomial
