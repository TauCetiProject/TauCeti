/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Hessian
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# The Hessian matrix of a multivariate polynomial

The Hessian matrix of a polynomial `p` is `TauCeti.hessian pderiv p`, the matrix of its second
partial derivatives. This file records how it transforms under a linear change of variables.

## Main results

* `MvPolynomial.hessian_linearSubst`: the Hessian matrix of `p(Mx)` is `Mᵀ (∂²p)(Mx) M`.
-/

public section

open Matrix

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- **The chain rule for the Hessian matrix under a linear change of variables**: the Hessian
matrix of `p(Mx)` is `Mᵀ (∂²p)(Mx) M`. -/
theorem hessian_linearSubst (M : Matrix σ σ R) (p : MvPolynomial σ R) :
    TauCeti.hessian pderiv (linearSubst M p) =
      (M.map C)ᵀ * (TauCeti.hessian pderiv p).map (linearSubst M) * M.map C := by
  ext1 i j
  simp only [TauCeti.hessian_apply, pderiv_linearSubst, map_sum, pderiv_C_mul, Matrix.mul_apply,
    transpose_apply, map_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end MvPolynomial
