/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Sum
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# The de Rham algebra of a polynomial ring is free graded-commutative

For a linearly ordered variable set `σ`, the algebraic de Rham algebra
`ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]` of the polynomial ring
`MvPolynomial σ R` over an arbitrary commutative ring `R` is the free graded-commutative
`R`-algebra on the variables `X j` in degree `0` followed by their differentials `dX j` in
degree `1`: its standard monomials `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` are the monomial basis
`TauCeti.KaehlerDeRham.mvPolynomialFormBasis`. The API of `TauCeti.IsFreeGradedCommutative`
(graded commutativity, vanishing in negative degrees, maps out of it) therefore applies to it.

## Main definitions

* `TauCeti.KaehlerDeRham.mvPolynomialFormExponentEquiv`: the indices `(a, s)` of the monomial
  basis are the exponent vectors of the generators `X j, dX j`.

## Main results

* `TauCeti.KaehlerDeRham.standardMonomial_mvPolynomialFormExponentEquiv`: the standard monomial
  of the exponent vector of `(a, s)` is the basis vector `X ^ a • dX_s`.
* `TauCeti.KaehlerDeRham.isFreeGradedCommutative_mvPolynomial`: the de Rham algebra of
  `MvPolynomial σ R` is free graded-commutative on the `X j` and the `dX j`.
-/

public section

open Finsupp TauCeti.ExteriorAlgebra

namespace TauCeti.KaehlerDeRham

variable (R σ : Type*)

/-- The indices `(a, s)` of the monomial basis `mvPolynomialFormBasis` are the exponent vectors of
the generators `X j` in degree `0` followed by `dX j` in degree `1`: the pair `(a, s)` corresponds
to the exponents `a` on the `X j` and the indicator of `s` on the `dX j`. -/
noncomputable def mvPolynomialFormExponentEquiv :
    (σ →₀ ℕ) × Finset σ ≃ ExponentVector (Sum.elim (fun _ : σ ↦ 0) (fun _ : σ ↦ 1) ∘ ofLex) where
  toFun x := ⟨sumLexFinsuppEquivProdFinsupp.symm (x.1, ∑ j ∈ x.2, single j 1), fun i hi ↦ by
    classical
    obtain ⟨i | j, rfl⟩ := toLex.surjective i
    · simp at hi
    · rw [sumLexFinsuppEquivProdFinsupp_symm_toLex_inr, finsetSum_single_one_apply]
      split_ifs <;> simp⟩
  invFun f :=
    ((sumLexFinsuppEquivProdFinsupp f.val).1, (sumLexFinsuppEquivProdFinsupp f.val).2.support)
  left_inv x := by
    classical
    refine Prod.ext (by simp only [Equiv.apply_symm_apply]) (Finset.ext fun j ↦ ?_)
    simp only [Equiv.apply_symm_apply, mem_support_iff, finsetSum_single_one_apply]
    split_ifs <;> simp [*]
  right_inv f := by
    classical
    obtain ⟨f, hf⟩ := f
    have h : ∑ j ∈ (sumLexFinsuppEquivProdFinsupp f).2.support, single j 1 =
        (sumLexFinsuppEquivProdFinsupp f).2 := by
      ext j
      have := hf (toLex (Sum.inr j)) (by simp)
      simp only [finsetSum_single_one_apply, mem_support_iff, snd_sumLexFinsuppEquivProdFinsupp]
      split_ifs <;> omega
    exact Subtype.ext (by simp only [h, Prod.mk.eta, Equiv.symm_apply_apply])

variable {R σ}

/-- The exponent vector of `(a, s)` has exponents `a` on the `X j` and the indicator of `s` on the
`dX j`. -/
theorem coe_mvPolynomialFormExponentEquiv (x : (σ →₀ ℕ) × Finset σ) :
    (mvPolynomialFormExponentEquiv σ x).val =
      x.1.mapDomain (toLex ∘ Sum.inl) + (∑ j ∈ x.2, single j 1).mapDomain (toLex ∘ Sum.inr) :=
  sumLexFinsuppEquivProdFinsupp_symm_apply _

variable [CommRing R] [LinearOrder σ]

/-- The standard monomial of the exponent vector of `(a, s)` in the generators `X j, dX j` is the
monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, the basis vector of `mvPolynomialFormBasis`. -/
theorem standardMonomial_mvPolynomialFormExponentEquiv (x : (σ →₀ ℕ) × Finset σ) :
    standardMonomial
        (Sum.elim
          (fun j : σ ↦ algebraMap (MvPolynomial σ R)
            (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) (MvPolynomial.X j))
          (fun j : σ ↦ ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j))) ∘ ofLex)
        (mvPolynomialFormExponentEquiv σ x).val = mvPolynomialFormBasis R σ x := by
  rw [coe_mvPolynomialFormExponentEquiv, standardMonomial_sumElim_ofLex,
    mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort, Algebra.smul_def,
    standardMonomial_finsetSum_single_one, List.map_map]
  congr 1
  · rw [← Function.comp_def (algebraMap _ _), ← map_standardMonomial, standardMonomial_eq_prod,
      MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
  · simp [Function.comp_def]

variable (R σ)

/-- **The de Rham algebra of a polynomial ring is free graded-commutative** on the variables `X j`
in degree `0` followed by their differentials `dX j` in degree `1`: the monomial forms
`X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, `s₁ < ⋯ < sₖ`, form a basis over `R`. -/
theorem isFreeGradedCommutative_mvPolynomial :
    IsFreeGradedCommutative
      (restrictScalarsIntegerGrading R (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])
      (Sum.elim
        (fun j : σ ↦ algebraMap (MvPolynomial σ R)
          (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) (MvPolynomial.X j))
        (fun j : σ ↦ ExteriorAlgebra.ι (MvPolynomial σ R)
          (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j))) ∘ ofLex)
      (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) ∘ ofLex) := by
  have hsm : (fun f : ExponentVector (Sum.elim (fun _ : σ ↦ 0) (fun _ : σ ↦ 1) ∘ ofLex) ↦
      standardMonomial
        (Sum.elim
          (fun j : σ ↦ algebraMap (MvPolynomial σ R)
            (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) (MvPolynomial.X j))
          (fun j : σ ↦ ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j))) ∘ ofLex) f.val) ∘
        mvPolynomialFormExponentEquiv σ = mvPolynomialFormBasis R σ :=
    funext standardMonomial_mvPolynomialFormExponentEquiv
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · obtain ⟨i | i, rfl⟩ := toLex.surjective i
    · exact algebraMap_mem_restrictScalarsIntegerGrading_zero _
    · exact ι_mem_restrictScalarsIntegerGrading_one _
  · obtain ⟨i | i, rfl⟩ := toLex.surjective i <;> obtain ⟨j | j, rfl⟩ := toLex.surjective j
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inl, Nat.cast_zero, mul_zero,
        Int.negOnePow_zero, one_smul, ← map_mul, mul_comm]
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero,
        zero_mul, Int.negOnePow_zero, one_smul]
      exact Algebra.commutes _ _
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero,
        mul_zero, Int.negOnePow_zero, one_smul]
      exact (Algebra.commutes _ _).symm
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inr, Nat.cast_one, mul_one,
        Int.negOnePow_one, Units.neg_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  · exact (linearIndependent_equiv (mvPolynomialFormExponentEquiv σ)).1
      (hsm ▸ (mvPolynomialFormBasis R σ).linearIndependent)
  · rw [← (mvPolynomialFormExponentEquiv σ).surjective.range_comp, hsm, Module.Basis.span_eq]

end TauCeti.KaehlerDeRham
