/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Evaluating multivariate polynomials at dual numbers

Evaluating a polynomial `p` over `R` at a point `v + w` of a trivial square-zero extension
`TrivSqZeroExt A M` — where `A` is a commutative `R`-algebra and `M` is a central `A`-module —
gives the first-order Taylor expansion

  `p(v + w) = p(v) + ∑ⱼ ∂ⱼp(v) • wⱼ`,

summed over the variables `p.vars` of `p` (or over all `j` when the variable type is finite).
In particular, evaluating `p` at a dual-number point `v + ε w` in `A[ε]` (`ε² = 0`) computes
directional derivatives of `p` as values over the dual numbers.

At an infinitesimal point `w` lying over the origin (`v = 0`), the value is
`p(0) + ∑ⱼ (coeff of Xⱼ in p) • wⱼ`; over `A[ε]` this is `p(0) + ε ℓ(x)`, where `ℓ` is the
homogeneous component of degree one of `p`. Hence a point of `A[ε]` lying over the origin is a
zero of `p` exactly when `p(0) = 0` and the linear part of `p` vanishes at it: the tangent space
at the origin of the zero locus of an ideal is cut out by the linear parts of its elements.

Specialising to the point whose coordinate `i` is `ε` and whose other coordinates are `0` reads
off the constant coefficient and the coefficient of `Xᵢ`:

  `p(ε eᵢ) = p(0) + (coefficient of Xᵢ in p) ε`.

As this evaluation is a ring homomorphism, it extracts the linear coefficient of `Xᵢ` from an
element that is only known through a universal property, such as the image of an element of the
Lazard ring in a polynomial ring.

## Main results

* `MvPolynomial.aeval_inl_add_inr_eq_sum_vars`, `MvPolynomial.aeval_inl_add_inr`:
  `p(v + w) = p(v) + ∑ⱼ ∂ⱼp(v) • wⱼ` in `TrivSqZeroExt A M`, over an arbitrary variable type
  (summed over `p.vars`) and over a `Fintype`.
* `MvPolynomial.aeval_inr_eq_sum_vars`, `MvPolynomial.aeval_inr`: `p(w) = p(0) + ∑ⱼ p_j • wⱼ` in
  `TrivSqZeroExt A M`, and `p(ε x) = p(0) + ε ℓ(x)` in `A[ε]` with `ℓ` the degree-one homogeneous
  component of `p`.
* `MvPolynomial.aeval_single_inr`, `MvPolynomial.aeval_single_eps`:
  `p(m eᵢ) = p(0) + (coefficient of Xᵢ in p) • m` and
  `p(ε eᵢ) = p(0) + (coefficient of Xᵢ in p) ε`.
-/

public section

namespace MvPolynomial

section TrivSqZeroExt

variable {σ R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower R A M]

/-- **Evaluation in a trivial square-zero extension.** Evaluating a polynomial `f` over `R` at
`v + w` in `TrivSqZeroExt A M` gives `f(v)` in the base `A` plus `∑ j ∈ f.vars, ∂ⱼf(v) • w j` in
the square-zero module `M`. -/
theorem aeval_inl_add_inr_eq_sum_vars (f : MvPolynomial σ R) (v : σ → A) (w : σ → M) :
    aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt A M) f =
      TrivSqZeroExt.inl (aeval v f) +
        TrivSqZeroExt.inr (∑ j ∈ f.vars, aeval v (pderiv j f) • w j) := by
  let φ : MvPolynomial σ R →ₐ[R] TrivSqZeroExt A M :=
    aeval fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)
  have hfst (p : MvPolynomial σ R) : (φ p).fst = aeval v p := by
    have h := comp_aeval_apply (fun j ↦ (TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        TrivSqZeroExt A M)) (TrivSqZeroExt.fstHom R A M) p
    simpa [φ] using h
  -- The `M`-component of `φ` is an `R`-derivation when `M` is given the `MvPolynomial σ R`-module
  -- structure induced by `aeval v`.
  let : Module (MvPolynomial σ R) M := Module.compHom M (aeval v).toRingHom
  have hsmul (p : MvPolynomial σ R) (m : M) : p • m = aeval v p • m := rfl
  have : IsScalarTower R (MvPolynomial σ R) M :=
    { smul_assoc := fun r p m ↦ by simp only [hsmul, map_smul, smul_assoc] }
  let D : Derivation R (MvPolynomial σ R) M :=
    { toLinearMap := (TrivSqZeroExt.sndHom A M).restrictScalars R ∘ₗ φ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun p q ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          TrivSqZeroExt.sndHom_apply, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.snd_mul,
          hfst, op_smul_eq_smul, hsmul] }
  ext
  · simpa using hfst f
  · simpa [D, φ, hsmul] using derivation_apply_eq_sum_vars D f

/-- **Evaluation in a trivial square-zero extension (finitely many variables).** Evaluating a
polynomial `f` over `R` at `v + w` in `TrivSqZeroExt A M` gives its value at `v` plus
`∑ j, ∂ⱼf(v) • w j`. -/
theorem aeval_inl_add_inr [Fintype σ] (f : MvPolynomial σ R) (v : σ → A) (w : σ → M) :
    aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt A M) f =
      TrivSqZeroExt.inl (aeval v f) + TrivSqZeroExt.inr (∑ j, aeval v (pderiv j f) • w j) := by
  rw [aeval_inl_add_inr_eq_sum_vars]
  congr 2
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_smul]

/-- **Evaluation at an infinitesimal point in a trivial square-zero extension.** Evaluating `p`
over `R` at `w` in the square-zero ideal `M` of `TrivSqZeroExt A M` gives the constant
coefficient of `p` plus `∑ i ∈ p.vars, (coeff of Xᵢ in p) • w i`. -/
theorem aeval_inr_eq_sum_vars (p : MvPolynomial σ R) (w : σ → M) :
    aeval (fun i ↦ (TrivSqZeroExt.inr (w i) : TrivSqZeroExt A M)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (∑ i ∈ p.vars, p.coeff (Finsupp.single i 1) • w i) := by
  simpa [constantCoeff_eq, coeff_pderiv, algebraMap_smul] using
    aeval_inl_add_inr_eq_sum_vars (A := A) p 0 w

/-- Evaluating `p` at the point of `TrivSqZeroExt A M` whose coordinate `i` is `inr m` and whose
other coordinates are `0` gives `p(0) + inr ((coefficient of Xᵢ in p) • m)`. -/
theorem aeval_single_inr [DecidableEq σ] (i : σ) (m : M) (p : MvPolynomial σ R) :
    aeval (Pi.single i (TrivSqZeroExt.inr m : TrivSqZeroExt A M)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (p.coeff (Finsupp.single i 1) • m) := by
  have hsingle : (Pi.single i (TrivSqZeroExt.inr m : TrivSqZeroExt A M) : σ → TrivSqZeroExt A M) =
      fun j ↦ TrivSqZeroExt.inr ((Pi.single i m : σ → M) j) := by
    funext j
    by_cases hji : j = i <;> simp [hji]
  rw [hsingle, aeval_inr_eq_sum_vars]
  congr 2
  by_cases hi : i ∈ p.vars
  · simp [Pi.single_apply, hi]
  · have hcoeff : p.coeff (Finsupp.single i 1) = 0 := by
      simpa [coeff_pderiv] using congrArg (fun q : MvPolynomial σ R ↦ q.coeff 0)
        (pderiv_eq_zero_of_notMem_vars hi)
    simp [Pi.single_apply, hi, hcoeff]

end TrivSqZeroExt

section DualNumber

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

end DualNumber

end MvPolynomial
