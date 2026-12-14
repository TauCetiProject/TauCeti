/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity under `MvPolynomial.expand`

The substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a polynomial homogeneous of degree
`k` to one homogeneous of degree `n * k` (`MvPolynomial.IsHomogeneous.expand`).
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a polynomial homogeneous of
degree `k` to one homogeneous of degree `n * k`. -/
theorem IsHomogeneous.expand {k : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous k) (n : ℕ) :
    (expand n p).IsHomogeneous (n * k) := by
  rw [coe_expand]
  exact hp.eval₂ C _ (fun _ => isHomogeneous_C _ _) fun i => isHomogeneous_X_pow i n

end MvPolynomial
