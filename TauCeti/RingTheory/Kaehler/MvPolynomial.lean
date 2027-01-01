/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Coordinate expansion of Kähler differentials for multivariate polynomials

This file records the coordinate expansion of `KaehlerDifferential.D R (MvPolynomial σ R) p` as a
finite sum over `p.vars` (valid for arbitrary, possibly infinite variable sets `σ`), the special
case `D = KaehlerDifferential.D` of `MvPolynomial.derivation_apply_eq_sum_vars`, together with its
specialization to a `[Fintype σ]` sum, mirroring `KaehlerDifferential.polynomial_D_apply`. The
derivations dual to the basis `d (X i)` of the Kähler differentials are the partial derivatives.
The contractions of all one-forms with a derivation lie in every submodule which contains its
values on the variables.

## Main results

* `KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars`:
  `D R (MvPolynomial σ R) p = ∑ i ∈ p.vars, MvPolynomial.pderiv i p • D R (MvPolynomial σ R) (X i)`.
* `KaehlerDifferential.mvPolynomial_D_apply`: the corresponding sum over `i : σ` when `[Fintype σ]`.
* `KaehlerDifferential.dualDerivation_mvPolynomialBasis`: the derivation dual to `d (X i)` is
  `MvPolynomial.pderiv i`.
* `MvPolynomial.derivation_eq_sum_smul_pderiv`: `D = ∑ i, D (X i) • pderiv i` for a derivation `D`
  of a polynomial ring in finitely many variables.
* `Derivation.liftKaehlerDifferential_mem_of_forall_X_mem`: if `D (X i) ∈ N` for all `i`, then the
  contraction of every one-form with `D` lies in `N`.
-/

public section

namespace KaehlerDifferential

variable {R σ : Type*} [CommRing R]

/-- Over a multivariate polynomial ring `MvPolynomial σ R` (with `σ` possibly infinite), the
universal Kähler differential of `p` is the finite sum over `p.vars` of its formal partial
derivatives times `D (X i)`. -/
theorem mvPolynomial_D_apply_eq_sum_vars (p : MvPolynomial σ R) :
    KaehlerDifferential.D R (MvPolynomial σ R) p =
      ∑ i ∈ p.vars,
        MvPolynomial.pderiv i p •
          KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i) :=
  MvPolynomial.derivation_apply_eq_sum_vars _ p

/-- Over a multivariate polynomial ring on a finite variable set `σ`, the universal Kähler
differential of `p` is `∑ i : σ, MvPolynomial.pderiv i p • D (X i)`. -/
theorem mvPolynomial_D_apply [Fintype σ] (p : MvPolynomial σ R) :
    KaehlerDifferential.D R (MvPolynomial σ R) p =
      ∑ i : σ,
        MvPolynomial.pderiv i p •
          KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i) := by
  classical
  rw [mvPolynomial_D_apply_eq_sum_vars]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, zero_smul]

/-- The derivations dual to the basis `d (X i)` of the Kähler differentials of a polynomial ring
are the partial derivatives. -/
@[simp]
theorem dualDerivation_mvPolynomialBasis (i : σ) :
    (mvPolynomialBasis R σ).dualDerivation i = MvPolynomial.pderiv i :=
  Derivation.ext fun p ↦ by
    rw [Module.Basis.dualDerivation_apply, mvPolynomialBasis_repr_apply]

end KaehlerDifferential

/-- For finitely many variables, every derivation of a polynomial ring is the combination
`∑ i, D (X i) • ∂/∂X i` of the partial derivatives. -/
theorem MvPolynomial.derivation_eq_sum_smul_pderiv {R σ : Type*} [CommSemiring R] [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) : D = ∑ i, D (X i) • pderiv i :=
  Derivation.ext fun p ↦ by
    simp [derivation_apply_eq_sum D p, ← Derivation.coeFn_coe, mul_comm]

/-- If the values of a derivation on the variables lie in a submodule, then so do its contractions
with all one-forms. -/
theorem Derivation.liftKaehlerDifferential_mem_of_forall_X_mem {R σ M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module (MvPolynomial σ R) M]
    [IsScalarTower R (MvPolynomial σ R) M] {D : Derivation R (MvPolynomial σ R) M}
    {N : Submodule (MvPolynomial σ R) M} (hD : ∀ i, D (MvPolynomial.X i) ∈ N)
    (ω : Ω[MvPolynomial σ R⁄R]) : D.liftKaehlerDifferential ω ∈ N := by
  induction ω using KaehlerDifferential.inductionOn with
  | D p =>
    rw [D.liftKaehlerDifferential_comp_D, MvPolynomial.derivation_apply_eq_sum_vars]
    exact N.sum_mem fun i _ ↦ N.smul_mem _ (hD i)
  | smul p ω ih => simpa using N.smul_mem p ih
  | add ω η hω hη => simpa using N.add_mem hω hη
