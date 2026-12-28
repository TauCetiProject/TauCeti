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

* `TauCeti.NodeAlgebra.mvPolynomialQuotientEquiv p`: the presentation by three generators and one
  relation.
* `TauCeti.NodeAlgebra.mvPolynomialEquivOfEqXSubC hp`: the isomorphism of `A[X][t, β] ⧸ (t β - p)`
  with the polynomial ring `A[t, β]`, for `p = X - c`.

## Main results

* `TauCeti.NodeAlgebra.ker_ofMvPolynomial`: the relation `β t = p(q)` generates all relations among
  `q, β, t`.
* `TauCeti.NodeAlgebra.isWeightedHomogeneous_polynomialRelation`: the relation has weight `0`.
* `TauCeti.NodeAlgebra.map_weightedHomogeneousSubmodule_ofMvPolynomial`: the elements of weight `n`
  of the nodal algebra are the classes of the weighted homogeneous polynomials of degree `n`.
* `TauCeti.NodeAlgebra.isWeightedHomogeneous_mvPolynomialEquivOfEqXSubC_iff`: for `p = X - c`, the
  weights of `t, β` in the polynomial ring `A[t, β]` are `-1, 1`.
-/

public section

noncomputable section

open MvPolynomial Polynomial

namespace TauCeti.NodeAlgebra

variable {A : Type*} [CommRing A]

section Presentation

variable (p : A[X])

/-- The relation `β t - p(q)` among the generators `q, β, t` of `NodeAlgebra A[X] p`. -/
def polynomialRelation : MvPolynomial (Fin 3) A :=
  .X 1 * .X 2 - Polynomial.aeval (.X 0) p

theorem polynomialRelation_def :
    polynomialRelation p = .X 1 * .X 2 - Polynomial.aeval (.X 0) p :=
  (rfl)

/-- For `p = X ^ m - 1`, the relation is `β t - (q ^ m - 1)`. -/
theorem polynomialRelation_X_pow_sub_one (m : ℕ) :
    polynomialRelation (.X ^ m - 1 : A[X]) = .X 1 * .X 2 - (.X 0 ^ m - 1) := by
  simp [polynomialRelation_def]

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

theorem ofMvPolynomial_def :
    ofMvPolynomial p = MvPolynomial.aeval ![algebraMap A[X] _ .X, coord p 1, coord p 0] :=
  (rfl)

@[simp]
theorem ofMvPolynomial_X (i : Fin 3) :
    ofMvPolynomial p (.X i) =
      ![algebraMap A[X] (NodeAlgebra A[X] p) .X, coord p 1, coord p 0] i := by
  rw [ofMvPolynomial_def, MvPolynomial.aeval_X]

/-- The generators of `NodeAlgebra A[X] p` satisfy the relation `β t = p(q)`. -/
@[simp]
theorem ofMvPolynomial_polynomialRelation :
    ofMvPolynomial p (polynomialRelation p) = 0 := by
  rw [ofMvPolynomial_def, aeval_polynomialRelation_eq_zero_iff]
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
def mvPolynomialQuotientEquiv :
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
theorem mvPolynomialQuotientEquiv_mk (f : MvPolynomial (Fin 3) A) :
    mvPolynomialQuotientEquiv p (Ideal.Quotient.mk _ f) = ofMvPolynomial p f := by
  rw [mvPolynomialQuotientEquiv, AlgEquiv.ofAlgHom_apply, ofQuotient_mk]

@[simp]
theorem mvPolynomialQuotientEquiv_symm_ofMvPolynomial (f : MvPolynomial (Fin 3) A) :
    (mvPolynomialQuotientEquiv p).symm (ofMvPolynomial p f) = Ideal.Quotient.mk _ f := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialQuotientEquiv_mk]

/-- The nodal algebra over `A[X]` is generated by `q, β, t` over `A`. -/
theorem ofMvPolynomial_surjective : Function.Surjective (ofMvPolynomial p) := fun x ↦ by
  obtain ⟨y, rfl⟩ := (mvPolynomialQuotientEquiv p).surjective x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨f, (mvPolynomialQuotientEquiv_mk p f).symm⟩

/-- The relation `β t = p(q)` generates all relations among `q, β, t`. -/
theorem ker_ofMvPolynomial :
    RingHom.ker (ofMvPolynomial p : MvPolynomial (Fin 3) A →+* NodeAlgebra A[X] p) =
      Ideal.span {polynomialRelation p} := by
  ext f
  rw [RingHom.mem_ker, RingHom.coe_coe, ← mvPolynomialQuotientEquiv_mk,
    EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

@[simp]
theorem mvPolynomialQuotientEquiv_symm_algebraMap (f : A[X]) :
    (mvPolynomialQuotientEquiv p).symm (algebraMap A[X] _ f) =
      Ideal.Quotient.mk _ (Polynomial.aeval (.X 0) f) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialQuotientEquiv_mk]
  simp [← Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply]

@[simp]
theorem mvPolynomialQuotientEquiv_symm_coord (i : Fin 2) :
    (mvPolynomialQuotientEquiv p).symm (coord p i) = Ideal.Quotient.mk _ (![.X 2, .X 1] i) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialQuotientEquiv_mk]
  fin_cases i <;> simp

/-- The relation has weight `0` when `q, β, t` have the weights `0, 1, -1`. -/
theorem isWeightedHomogeneous_polynomialRelation :
    IsWeightedHomogeneous (![0, 1, -1] : Fin 3 → ℤ) (polynomialRelation p) 0 := by
  have h0 : IsWeightedHomogeneous (![0, 1, -1] : Fin 3 → ℤ) (.X 0 : MvPolynomial (Fin 3) A) 0 := by
    simpa using isWeightedHomogeneous_X A (![0, 1, -1] : Fin 3 → ℤ) 0
  have h12 := (isWeightedHomogeneous_X A (![0, 1, -1] : Fin 3 → ℤ) 1).mul
    (isWeightedHomogeneous_X A _ 2)
  rw [polynomialRelation_def]
  exact IsWeightedHomogeneous.sub (by simpa using h12) (h0.polynomial_aeval p)

/-- The elements of weight `n` are the classes of the weighted homogeneous polynomials of degree `n`
in `q, β, t`, for the weights `0, 1, -1`. -/
theorem map_weightedHomogeneousSubmodule_ofMvPolynomial (n : ℤ) :
    (weightedHomogeneousSubmodule A (![0, 1, -1] : Fin 3 → ℤ) n).map
        (ofMvPolynomial p).toLinearMap =
      (weightSubmodule p n).restrictScalars A := by
  have hg (i : Fin 3) : ![algebraMap A[X] (NodeAlgebra A[X] p) .X, coord p 1, coord p 0] i ∈
      (weightSubmodule p ((![0, 1, -1] : Fin 3 → ℤ) i)).restrictScalars A := by
    rw [Submodule.restrictScalars_mem]
    fin_cases i
    exacts [algebraMap_mem_weightSubmodule_zero p _, coord_one_mem_weightSubmodule p,
      coord_zero_mem_weightSubmodule p]
  have hsurj := ofMvPolynomial_surjective p
  rw [ofMvPolynomial_def] at hsurj ⊢
  exact map_aeval_weightedHomogeneousSubmodule
    (fun n ↦ (weightSubmodule p n).restrictScalars A) hg hsurj n

end Presentation

section Linear

variable {p : A[X]} {c : A} (hp : p = .X - .C c)

/-- If the parameter is `X - c`, the variable `X = c + t β` can be eliminated, and the nodal algebra
is the polynomial ring in its two coordinates. -/
def mvPolynomialEquivOfEqXSubC : NodeAlgebra A[X] p ≃ₐ[A] MvPolynomial (Fin 2) A :=
  AlgEquiv.ofAlgHom
    (liftAlgHom (Polynomial.aeval (.C c + .X 0 * .X 1)) (.X 0) (.X 1) (by simp [hp]))
    (MvPolynomial.aeval (coord p))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    (algHom_ext_of_algebra (fun f ↦ by
        simp [← Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, hp,
          IsScalarTower.algebraMap_apply A A[X] (NodeAlgebra A[X] _)])
      (by simp) (by simp))

@[simp]
theorem mvPolynomialEquivOfEqXSubC_coord (i : Fin 2) :
    mvPolynomialEquivOfEqXSubC hp (coord p i) = .X i := by
  rw [mvPolynomialEquivOfEqXSubC, AlgEquiv.ofAlgHom_apply, liftAlgHom_coord]
  fin_cases i <;> simp

@[simp]
theorem mvPolynomialEquivOfEqXSubC_algebraMap (f : A[X]) :
    mvPolynomialEquivOfEqXSubC hp (algebraMap A[X] _ f) =
      Polynomial.aeval (.C c + .X 0 * .X 1) f := by
  rw [mvPolynomialEquivOfEqXSubC, AlgEquiv.ofAlgHom_apply, liftAlgHom_algebraMap]

/-- The inverse isomorphism evaluates a polynomial at the two coordinates. -/
theorem mvPolynomialEquivOfEqXSubC_symm_apply (f : MvPolynomial (Fin 2) A) :
    (mvPolynomialEquivOfEqXSubC hp).symm f = MvPolynomial.aeval (coord p) f := by
  rw [mvPolynomialEquivOfEqXSubC, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply]

@[simp]
theorem mvPolynomialEquivOfEqXSubC_symm_X (i : Fin 2) :
    (mvPolynomialEquivOfEqXSubC hp).symm (.X i) = coord p i := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquivOfEqXSubC_coord]

/-- The weight grading corresponds to the grading of `A[t, β]` in which `t, β` have the weights
`-1, 1`. -/
theorem isWeightedHomogeneous_mvPolynomialEquivOfEqXSubC_iff {n : ℤ} {x : NodeAlgebra A[X] p} :
    IsWeightedHomogeneous (![-1, 1] : Fin 2 → ℤ) (mvPolynomialEquivOfEqXSubC hp x) n ↔
      x ∈ weightSubmodule p n := by
  -- The `A[X]`-submodules of the grading are also stable under `A`.
  have := SMulMemClass.ofIsScalarTower (Submodule A[X] (NodeAlgebra A[X] p)) A A[X]
    (NodeAlgebra A[X] p)
  have hg (i : Fin 2) : coord p i ∈ weightSubmodule p ((![-1, 1] : Fin 2 → ℤ) i) := by
    fin_cases i
    exacts [coord_zero_mem_weightSubmodule p, coord_one_mem_weightSubmodule p]
  have hinj : Function.Injective (MvPolynomial.aeval (R := A) (coord p)) := fun f g h ↦
    (mvPolynomialEquivOfEqXSubC hp).symm.injective (by
      rwa [mvPolynomialEquivOfEqXSubC_symm_apply, mvPolynomialEquivOfEqXSubC_symm_apply])
  obtain ⟨f, rfl⟩ := (mvPolynomialEquivOfEqXSubC hp).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, mvPolynomialEquivOfEqXSubC_symm_apply]
  exact ⟨fun h ↦ h.aeval_mem hg, isWeightedHomogeneous_of_aeval_mem (weightSubmodule p) hg hinj⟩

end Linear

end TauCeti.NodeAlgebra
