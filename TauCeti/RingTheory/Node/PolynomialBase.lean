/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.Node.NormalForm
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Nodal algebras over a polynomial ring

Let `p` be a polynomial over a commutative ring `A`. The nodal algebra
`TauCeti.NodeAlgebra A[X] p = A[X][t, β] ⧸ (t β - p)` is the `A`-algebra with generators `q, β, t`
and the single relation `β t = p(q)`. Its weight grading corresponds to the weights `0, 1, -1` of
`q, β, t`, for which the relation is homogeneous of degree `0`. If `p = X - c` is linear, then
`q = c + t β` can be eliminated, and the algebra is the polynomial ring `A[t, β]`.

## Main definitions

* `TauCeti.NodeAlgebra.mvPolynomialEquiv p`: the presentation by three generators and one relation.
* `TauCeti.NodeAlgebra.linearEquiv hp`: the isomorphism of `A[X][t, β] ⧸ (t β - p)` with the
  polynomial ring `A[t, β]`, for `p = X - c`.

## Main results

* `TauCeti.NodeAlgebra.isWeightedHomogeneous_polynomialRelation`: the relation has weight `0`.
* `TauCeti.NodeAlgebra.map_weightedHomogeneousSubmodule`: the elements of weight `n` of the nodal
  algebra are the classes of the weighted homogeneous polynomials of degree `n`.
* `TauCeti.NodeAlgebra.isWeightedHomogeneous_linearEquiv_iff`: for `p = X - c`, the weights of
  `t, β` in the polynomial ring `A[t, β]` are `-1, 1`.
-/

public section

noncomputable section

open MvPolynomial Polynomial

namespace TauCeti.NodeAlgebra

variable {A : Type*} [CommRing A]

/-- The polynomials in an element of weight `0` have weight `0`. -/
private theorem isWeightedHomogeneous_polynomial_aeval {σ M : Type*} [AddCommMonoid M] {w : σ → M}
    {g : MvPolynomial σ A} (hg : IsWeightedHomogeneous w g 0) (f : A[X]) :
    IsWeightedHomogeneous w (Polynomial.aeval g f) 0 :=
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := A) (w := w)
  Algebra.adjoin_le (S := SetLike.GradeZero.subalgebra (weightedHomogeneousSubmodule A w))
    (Set.singleton_subset_iff.mpr hg) (Polynomial.aeval_mem_adjoin_singleton A g)

private theorem algebraMap_base_mem_weightSubmodule_zero (p : A[X]) (a : A) :
    algebraMap A (NodeAlgebra A[X] p) a ∈ weightSubmodule p 0 := by
  rw [IsScalarTower.algebraMap_apply A A[X]]
  exact algebraMap_mem_weightSubmodule_zero p _

section Presentation

variable (p : A[X])

/-- The relation `β t - p(q)` among the generators `q, β, t` of `NodeAlgebra A[X] p`. -/
def polynomialRelation : MvPolynomial (Fin 3) A :=
  .X 1 * .X 2 - Polynomial.aeval (.X 0) p

theorem polynomialRelation_def :
    polynomialRelation p = .X 1 * .X 2 - Polynomial.aeval (.X 0) p :=
  (rfl)

/-- A triple `(q, β, t)` satisfies the relation exactly when `β t = p(q)`. -/
@[simp]
theorem aeval_polynomialRelation_eq_zero_iff {B : Type*} [CommRing B] [Algebra A B]
    (v : Fin 3 → B) :
    MvPolynomial.aeval v (polynomialRelation p) = 0 ↔ v 1 * v 2 = Polynomial.aeval (v 0) p := by
  rw [polynomialRelation_def, map_sub, map_mul, ← Polynomial.aeval_algHom_apply]
  simp [sub_eq_zero]

/-- The map from the polynomial ring in `q, β, t`. -/
def ofMvPolynomial : MvPolynomial (Fin 3) A →ₐ[A] NodeAlgebra A[X] p :=
  MvPolynomial.aeval ![algebraMap A[X] _ .X, coord p 1, coord p 0]

@[simp]
theorem ofMvPolynomial_X (i : Fin 3) :
    ofMvPolynomial p (.X i) = ![algebraMap A[X] (NodeAlgebra A[X] p) .X, coord p 1, coord p 0] i :=
  MvPolynomial.aeval_X _ _

private theorem ofMvPolynomial_polynomialRelation :
    ofMvPolynomial p (polynomialRelation p) = 0 := by
  rw [ofMvPolynomial, aeval_polynomialRelation_eq_zero_iff]
  simp [mul_comm (coord p 1), Polynomial.aeval_algebraMap_apply]

private theorem quotient_mk_X_mul_X :
    Ideal.Quotient.mk (Ideal.span {polynomialRelation p}) (.X 2) * Ideal.Quotient.mk _ (.X 1) =
      Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {polynomialRelation p}) (.X 0)) p := by
  have h := Polynomial.aeval_algHom_apply
    (Ideal.Quotient.mkₐ A (Ideal.span {polynomialRelation p})) (.X 0) p
  rw [Ideal.Quotient.mkₐ_eq_mk] at h
  rw [h, ← map_mul, mul_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← polynomialRelation_def]
  exact Ideal.mem_span_singleton_self _

/-- `ofMvPolynomial` on the quotient by the relation. -/
private def ofQuotient :
    (MvPolynomial (Fin 3) A ⧸ Ideal.span {polynomialRelation p}) →ₐ[A] NodeAlgebra A[X] p :=
  Ideal.Quotient.liftₐ _ (ofMvPolynomial p) fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, ofMvPolynomial_polynomialRelation, mul_zero]

private theorem ofQuotient_mk (f : MvPolynomial (Fin 3) A) :
    ofQuotient p (Ideal.Quotient.mk _ f) = ofMvPolynomial p f :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (Ideal.Quotient.lift_mk _ _ _)

/-- The nodal algebra over `A[X]` with parameter `p` is the quotient of the polynomial ring in
`q, β, t` by the relation `β t = p(q)`. -/
def mvPolynomialEquiv :
    (MvPolynomial (Fin 3) A ⧸ Ideal.span {polynomialRelation p}) ≃ₐ[A] NodeAlgebra A[X] p :=
  AlgEquiv.ofAlgHom (ofQuotient p)
    (liftAlgHom (Polynomial.aeval (Ideal.Quotient.mk _ (.X 0))) (Ideal.Quotient.mk _ (.X 2))
      (Ideal.Quotient.mk _ (.X 1)) (quotient_mk_X_mul_X p))
    (algHom_ext_of_algebra (fun f ↦ by
        simp [← Polynomial.aeval_algHom_apply, ofQuotient_mk, Polynomial.aeval_algebraMap_apply])
      (by simp [ofQuotient_mk]) (by simp [ofQuotient_mk]))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [ofQuotient_mk]))

@[simp]
theorem mvPolynomialEquiv_mk (f : MvPolynomial (Fin 3) A) :
    mvPolynomialEquiv p (Ideal.Quotient.mk _ f) = ofMvPolynomial p f :=
  ofQuotient_mk p f

@[simp]
theorem mvPolynomialEquiv_symm_algebraMap (f : A[X]) :
    (mvPolynomialEquiv p).symm (algebraMap A[X] _ f) =
      Ideal.Quotient.mk _ (Polynomial.aeval (.X 0) f) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_mk]
  simp [← Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply]

@[simp]
theorem mvPolynomialEquiv_symm_coord (i : Fin 2) :
    (mvPolynomialEquiv p).symm (coord p i) = Ideal.Quotient.mk _ (![.X 2, .X 1] i) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_mk]
  fin_cases i <;> simp

/-- The relation has weight `0` when `q, β, t` have the weights `0, 1, -1`. -/
theorem isWeightedHomogeneous_polynomialRelation :
    IsWeightedHomogeneous (![0, 1, -1] : Fin 3 → ℤ) (polynomialRelation p) 0 := by
  rw [polynomialRelation_def]
  exact ((isWeightedHomogeneous_X A _ 1).mul (isWeightedHomogeneous_X A _ 2)).sub
    (isWeightedHomogeneous_polynomial_aeval (isWeightedHomogeneous_X A _ 0) p)

/-- The elements of weight `n` are the classes of the weighted homogeneous polynomials of degree `n`
in `q, β, t`, for the weights `0, 1, -1`. -/
theorem map_weightedHomogeneousSubmodule (n : ℤ) :
    (weightedHomogeneousSubmodule A (![0, 1, -1] : Fin 3 → ℤ) n).map
        (ofMvPolynomial p).toLinearMap =
      (weightSubmodule p n).restrictScalars A := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun f hf ↦ ?_) fun x hx ↦ ?_
  · refine IsWeightedHomogeneous.eval₂_mem (𝒜 := weightSubmodule p) hf
      (algebraMap_base_mem_weightSubmodule_zero p) fun i ↦ ?_
    fin_cases i
    exacts [algebraMap_mem_weightSubmodule_zero p _, coord_one_mem_weightSubmodule p,
      coord_zero_mem_weightSubmodule p]
  · rw [Submodule.restrictScalars_mem, weightSubmodule_def] at hx
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hf : ofMvPolynomial p (Polynomial.aeval (.X 0) f) = algebraMap A[X] _ f := by
      simp [← Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply]
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · refine ⟨Polynomial.aeval (.X 0) f * .X 1 ^ k, ?_, by simp [hf, Algebra.smul_def]⟩
      simpa using (isWeightedHomogeneous_polynomial_aeval (isWeightedHomogeneous_X A _ 0) f).mul
        ((isWeightedHomogeneous_X A (![0, 1, -1] : Fin 3 → ℤ) 1).pow k)
    · refine ⟨Polynomial.aeval (.X 0) f * .X 2 ^ k, ?_, by simp [hf, Algebra.smul_def]⟩
      simpa using (isWeightedHomogeneous_polynomial_aeval (isWeightedHomogeneous_X A _ 0) f).mul
        ((isWeightedHomogeneous_X A (![0, 1, -1] : Fin 3 → ℤ) 2).pow k)

end Presentation

section Linear

variable {p : A[X]} {c : A} (hp : p = .X - .C c)

/-- If the parameter is `X - c`, the variable `X = c + t β` can be eliminated, and the nodal algebra
is the polynomial ring in its two coordinates. -/
def linearEquiv : NodeAlgebra A[X] p ≃ₐ[A] MvPolynomial (Fin 2) A :=
  AlgEquiv.ofAlgHom
    (liftAlgHom (Polynomial.aeval (.C c + .X 0 * .X 1)) (.X 0) (.X 1) (by simp [hp]))
    (MvPolynomial.aeval (coord p))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    (algHom_ext_of_algebra (fun f ↦ by
        simp [← Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, hp,
          IsScalarTower.algebraMap_apply A A[X] (NodeAlgebra A[X] _)])
      (by simp) (by simp))

@[simp]
theorem linearEquiv_coord (i : Fin 2) : linearEquiv hp (coord p i) = .X i := by
  rw [linearEquiv, AlgEquiv.ofAlgHom_apply, liftAlgHom_coord]
  fin_cases i <;> rfl

@[simp]
theorem linearEquiv_algebraMap (f : A[X]) :
    linearEquiv hp (algebraMap A[X] _ f) = Polynomial.aeval (.C c + .X 0 * .X 1) f := by
  rw [linearEquiv, AlgEquiv.ofAlgHom_apply, liftAlgHom_algebraMap]

@[simp]
theorem linearEquiv_symm_X (i : Fin 2) : (linearEquiv hp).symm (.X i) = coord p i := by
  rw [AlgEquiv.symm_apply_eq, linearEquiv_coord]

/-- The weight grading corresponds to the grading of `A[t, β]` in which `t, β` have the weights
`-1, 1`. -/
theorem isWeightedHomogeneous_linearEquiv_iff {n : ℤ} {x : NodeAlgebra A[X] p} :
    IsWeightedHomogeneous (![-1, 1] : Fin 2 → ℤ) (linearEquiv hp x) n ↔
      x ∈ weightSubmodule p n := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← (linearEquiv hp).symm_apply_apply x]
    refine IsWeightedHomogeneous.eval₂_mem (𝒜 := weightSubmodule p) hx
      (algebraMap_base_mem_weightSubmodule_zero p) fun i ↦ ?_
    fin_cases i
    exacts [coord_zero_mem_weightSubmodule p, coord_one_mem_weightSubmodule p]
  · rw [weightSubmodule_def] at hx
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hf : IsWeightedHomogeneous (![-1, 1] : Fin 2 → ℤ)
        (Polynomial.aeval (.C c + .X 0 * .X 1 : MvPolynomial (Fin 2) A) f) 0 :=
      isWeightedHomogeneous_polynomial_aeval ((isWeightedHomogeneous_C _ c).add
        ((isWeightedHomogeneous_X A _ 0).mul (isWeightedHomogeneous_X A _ 1))) f
    rw [Algebra.smul_def, map_mul, linearEquiv_algebraMap]
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hf.mul ((isWeightedHomogeneous_X A (![-1, 1] : Fin 2 → ℤ) 1).pow k)
    · simpa using hf.mul ((isWeightedHomogeneous_X A (![-1, 1] : Fin 2 → ℤ) 0).pow k)

end Linear

end TauCeti.NodeAlgebra
