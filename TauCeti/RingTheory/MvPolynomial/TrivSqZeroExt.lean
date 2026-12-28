/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Evaluating multivariate polynomials in a trivial square-zero extension

Let `A` be a commutative algebra over a commutative semiring `R`, and let `M` be a central
`A`-module with compatible `R`-action. A point of `TrivSqZeroExt A M` in the variables `σ`
consists of a base point `v : σ → A` and a direction `w : σ → M`. Evaluating a polynomial
`p` over `R` there gives `p(v)` in the first component. The second component is a derivation
along `v` sending each `Xᵢ` to `w i`, so partial derivatives determine its values.

## Main results

* `MvPolynomial.aeval_inl_add_inr_eq_sum_vars` gives the directional derivative
  `∑ j ∈ p.vars, ∂ⱼp(v) • w j` in the second component, even for infinitely many variables.
  `MvPolynomial.aeval_inl_add_inr` sums over all variables of a finite type.
* `MvPolynomial.aeval_inr_eq_sum_vars` specializes to the origin, where the second component is
  `∑ j ∈ p.vars, (coefficient of Xⱼ in p) • w j`. For `w = m eᵢ`,
  `MvPolynomial.aeval_single_inr` reduces this sum to `(coefficient of Xᵢ in p) • m`.
-/

public section

namespace MvPolynomial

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
  have hφ : (TrivSqZeroExt.fstHom R A M).comp φ = aeval v := by
    ext i
    simp [φ]
  -- Regard M as a module over the polynomial algebra by evaluation at v.
  let : Algebra (MvPolynomial σ R) A := (aeval v).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial σ R) A := IsScalarTower.of_algHom (aeval v)
  let : Module (MvPolynomial σ R) M := Module.compHom M (aeval v).toRingHom
  have : IsScalarTower (MvPolynomial σ R) A M :=
    IsScalarTower.of_compHom (MvPolynomial σ R) A M
  have hsmul (p : MvPolynomial σ R) (m : M) : p • m = aeval v p • m := rfl
  have : IsScalarTower R (MvPolynomial σ R) M :=
    ⟨fun r p m ↦ by simp only [hsmul, map_smul, smul_assoc]⟩
  let D : Derivation R (MvPolynomial σ R) M :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R (MvPolynomial σ R) A).symm ⟨φ, hφ⟩
  have hD (p : MvPolynomial σ R) : D p = (φ p).snd :=
    TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ p
  have hX (i : σ) : D (X i) = w i := by
    rw [hD]
    simp [φ]
  have hfst : (φ f).fst = aeval v f := DFunLike.congr_fun hφ f
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (φ f), hfst, ← hD, derivation_apply_eq_sum_vars]
  simp only [hX, hsmul]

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

end MvPolynomial
