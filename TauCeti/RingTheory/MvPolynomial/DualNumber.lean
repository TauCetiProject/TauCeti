/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt

/-!
# Evaluating multivariate polynomials at dual numbers

The square-zero evaluation formula in `TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt` specializes
to dual numbers `A[ε]` over a commutative `R`-algebra `A`, where `ε² = 0`. At an
infinitesimal point `ε x` with `x : σ → A`, a polynomial `p` over `R` has value `p(0) + ε ℓ(x)`,
where `ℓ` is its homogeneous component of degree one. If `p(0) = 0`, a direction `x` is tangent
to the hypersurface at the origin exactly when `ℓ(x) = 0`.

Specialising to the point whose coordinate `i` is `ε` and whose other coordinates are `0` reads
off the constant coefficient and the coefficient of `Xᵢ`:

  `p(ε eᵢ) = p(0) + (coefficient of Xᵢ in p) ε`.

As this evaluation is a ring homomorphism, it extracts the linear coefficient of `Xᵢ` from an
element that is only known through a universal property, such as the image of an element of the
Lazard ring in a polynomial ring.

## Main results

* `MvPolynomial.aeval_inr` evaluates a polynomial at an infinitesimal point via its degree-one
  homogeneous component.
* `MvPolynomial.aeval_single_eps` extracts the constant coefficient and one linear coefficient.
-/

public section

namespace MvPolynomial

variable {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **Evaluation at an infinitesimal point.** Evaluating a polynomial `p` over `R` at the point
`ε x` of `A[ε]`, where `ε² = 0` and `x` has coordinates in an `R`-algebra `A`, gives the constant
coefficient of `p` plus `ε` times the value at `x` of the homogeneous component of degree one of
`p`. -/
theorem aeval_inr (p : MvPolynomial σ R) (x : σ → A) :
    aeval (fun i ↦ (TrivSqZeroExt.inr (x i) : TrivSqZeroExt A A)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (aeval x (homogeneousComponent 1 p)) := by
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  rw [← hq, aeval_rename, constantCoeff_rename, ← rename_homogeneousComponent, aeval_rename,
    homogeneousComponent_one_eq_sum]
  simpa [Function.comp_def, constantCoeff_eq, coeff_pderiv, map_sum, Algebra.smul_def] using
    aeval_inl_add_inr (R := R) (A := A) (M := A) q 0 (x ∘ Subtype.val)

/-- Evaluating `p` at the point `ε eᵢ` of `A[ε]` gives
`p(0) + (coefficient of Xᵢ in p) ε`. -/
theorem aeval_single_eps [DecidableEq σ] (i : σ) (p : MvPolynomial σ R) :
    aeval (Pi.single i (DualNumber.eps : DualNumber A)) p =
      algebraMap R (DualNumber A) (constantCoeff p) +
        p.coeff (Finsupp.single i 1) • DualNumber.eps := by
  have h := aeval_single_inr (R := R) (A := A) (M := A) i (1 : A) p
  rw [TrivSqZeroExt.inr_smul, ← DualNumber.eps, ← TrivSqZeroExt.algebraMap_eq_inl'] at h
  exact h

end MvPolynomial
