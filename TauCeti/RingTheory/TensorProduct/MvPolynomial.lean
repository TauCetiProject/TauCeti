/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.TensorProduct.IsIntegral

/-!
# Extension of scalars of multivariate polynomials

Under the identification `A ⊗[R] R[X_σ] ≃ A[X_σ]` of `MvPolynomial.algebraTensorAlgEquiv`, the
power `(u + a v) ^ i` of polynomials `u, v` over `R` and a scalar `a` of `A` is the image of the
tensor `∑ₗ (i choose l) aˡ ⊗ uⁱ⁻ˡ vˡ`. Contracting the `A`-leg of this tensor against a
linear functional gives a weighted sum of the binomial terms. For `A = R[t]` and `a = -t`,
coefficient functionals extract individual terms: the coefficient of `tⁿ` in `(u - t v) ^ i`
is `(-1)ⁿ (i choose n) uⁱ⁻ⁿ vⁿ`.

An element of `R[X_σ] ⊗[R] N` is determined by its coefficients, the images of the coefficient
functionals `MvPolynomial.lcoeff R e` on the polynomial leg.

Mathlib's `MvPolynomial.tensorEquivSum : S[X_σ] ⊗[R] R[X_ι] ≃ₐ[S] S[X_(σ ⊕ ι)]` sends `p ⊗ 1` to
`rename Sum.inl p` and `1 ⊗ q` to `rename Sum.inr q` (with coefficients pushed to `S`).

Evaluating `S[X_ι]` at `1 ⊗ₜ yᵢ` inside `S ⊗[R] A` factors as `(algebraTensorAlgEquiv R S).symm`
followed by `lTensor S (aeval y)`
(`MvPolynomial.aeval_one_tmul_eq_lTensor_comp_algebraTensorAlgEquiv_symm`,
`MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm`). Consequently, module-finiteness
and integrality of `MvPolynomial.aeval y` are preserved under arbitrary base change `S / R`
(`MvPolynomial.finite_aeval_one_tmul`, `MvPolynomial.isIntegral_aeval_one_tmul`).

## Main declarations

* `MvPolynomial.isBaseChange_mapAlgHom` identifies extension of coefficients with base change.
* `MvPolynomial.isBaseChange_quotientMap_mapAlgHom` identifies the quotient by extended equations
  with the base change of the original quotient.
* `MvPolynomial.apply_algebraTensorAlgEquiv_eq` compares linear coordinate equations and their
  scalar extensions on arbitrary tensors.
* `MvPolynomial.algebraTensorAlgEquiv_sum_tmul_pow_mul_pow`: the binomial expansion of
  `(u + a v) ^ i` on the tensor side.
* `MvPolynomial.ext_lid_rTensor_lcoeff`: elements of `R[X_σ] ⊗[R] N` with the same coefficients
  are equal.
* `MvPolynomial.tensorEquivSum_tmul_one`, `MvPolynomial.tensorEquivSum_one_tmul`:
  `MvPolynomial.tensorEquivSum` on the two factor inclusions.
* `MvPolynomial.aeval_one_tmul_eq_lTensor_comp_algebraTensorAlgEquiv_symm`,
  `MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm`: `aeval (1 ⊗ₜ y ·)` factors
  through `MvPolynomial.algebraTensorAlgEquiv` and `Algebra.TensorProduct.lTensor`.
* `MvPolynomial.finite_aeval_one_tmul`, `MvPolynomial.isIntegral_aeval_one_tmul`: scalar extension
  preserves module-finiteness and integrality of `MvPolynomial.aeval`.
-/

public section

open scoped TensorProduct

namespace MvPolynomial

/-- Extending the coefficients of multivariate polynomials realizes base change
along any homomorphism of commutative semirings. -/
theorem isBaseChange_mapAlgHom (σ R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] :
    IsBaseChange A (mapAlgHom (σ := σ) (Algebra.ofId R A)).toLinearMap := by
  let polynomialAlgebra := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := A)
  have hmap : (mapAlgHom (σ := σ) (Algebra.ofId R A)).toLinearMap =
      (IsScalarTower.toAlgHom R (MvPolynomial σ R) (MvPolynomial σ A)).toLinearMap := by
    apply LinearMap.ext
    intro p
    simp only [AlgHom.toLinearMap_apply, mapAlgHom_apply, IsScalarTower.toAlgHom_apply,
      MvPolynomial.algebraMap_def, Algebra.toRingHom_ofId]
  rw [hmap]
  exact Algebra.IsPushout.out (R := R) (S := A) (R' := MvPolynomial σ R) (S' := MvPolynomial σ A)

/-- The quotient of a multivariate polynomial ring by an extended ideal realizes base change
of the original quotient along the coefficient homomorphism. -/
theorem isBaseChange_quotientMap_mapAlgHom {R S σ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal (MvPolynomial σ R)) (J : Ideal (MvPolynomial σ S))
    (hJ : J = I.map (map (algebraMap R S))) :
    IsBaseChange S (Ideal.quotientMapₐ (I := I) J (mapAlgHom (Algebra.ofId R S))
      (by rw [hJ]; exact Ideal.le_comap_map)).toLinearMap := by
  subst J
  let e := algebraTensorAlgEquiv (σ := σ) R S
  set J := I.map (Algebra.TensorProduct.includeRightRingHom (A := S) (R := R)) with hJ_def
  have he : I.map (map (algebraMap R S)) = J.map e.toRingHom := by
    rw [hJ_def, Ideal.map_map]
    apply congrArg (fun f : MvPolynomial σ R →+* MvPolynomial σ S ↦ I.map f)
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, Algebra.TensorProduct.includeRightRingHom_apply]
    simp [e]
  let q := Ideal.quotientEquivAlg J (I.map (map (algebraMap R S))) e he
  refine IsBaseChange.of_equiv
    ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial σ R) S I).trans
      q).toLinearEquiv ?_
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, AlgHom.toLinearMap_apply]
  have hq : q (Ideal.Quotient.mk J ((1 : S) ⊗ₜ[R] p)) =
      Ideal.Quotient.mk (I.map (map (algebraMap R S))) (e (1 ⊗ₜ[R] p)) :=
    Ideal.quotientEquivAlg_mk (I := J) (J := I.map (map (algebraMap R S))) e he _
  rw [hq]
  have hmap := Ideal.quotient_map_mkₐ (I := I) (I.map (map (algebraMap R S)))
    (mapAlgHom (Algebra.ofId R S)) Ideal.le_comap_map (x := p)
  rw [hmap, Ideal.Quotient.mkₐ_eq_mk]
  simp [e]

section LinearMap

open TensorProduct

variable {R S σ δ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  (f : MvPolynomial σ R →ₗ[R] (δ → R)) (g : MvPolynomial σ S →ₗ[S] (δ → S))
  (h : ∀ p i, g (map (algebraMap R S) p) i = algebraMap R S (f p i))
include h

/-- For compatible polynomial linear maps with scalar-valued coordinates, evaluation after
changing coefficients agrees with tensoring the original linear map and taking a coordinate. -/
theorem apply_algebraTensorAlgEquiv_eq (x : S ⊗[R] MvPolynomial σ R) (i : δ) :
    g (algebraTensorAlgEquiv R S x) i =
      TensorProduct.rid R S (piRightHom R S S (fun _ : δ ↦ R) (f.baseChange S x) i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s p =>
    rw [algebraTensorAlgEquiv_tmul, map_smul, Pi.smul_apply, h, LinearMap.baseChange_tmul,
      piRightHom_tmul, TensorProduct.rid_tmul, smul_eq_mul, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

end LinearMap

section Binomial

variable {R : Type*} [CommSemiring R] {σ : Type*} {A : Type*} [CommSemiring A] [Algebra R A]

/-- The binomial expansion of `(u + a v) ^ i` under `A ⊗[R] R[X_σ] ≃ A[X_σ]`: it is the image of
`∑ₗ (i choose l) aˡ ⊗ uⁱ⁻ˡ vˡ`. -/
theorem algebraTensorAlgEquiv_sum_tmul_pow_mul_pow (a : A) (u v : MvPolynomial σ R) (i : ℕ) :
    algebraTensorAlgEquiv R A
        (∑ l ∈ Finset.range (i + 1), ((i.choose l : R) • a ^ l) ⊗ₜ[R] (u ^ (i - l) * v ^ l)) =
      (map (algebraMap R A) u + C a * map (algebraMap R A) v) ^ i := by
  rw [add_comm (map _ u), add_pow, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [algebraTensorAlgEquiv_tmul, smul_eq_C_mul, Algebra.smul_def]
  simp only [map_mul, map_pow, map_natCast]
  ring

end Binomial

section Ext

variable {R : Type*} [CommSemiring R] {σ : Type*} {N : Type*} [AddCommMonoid N] [Module R N]

/-- Elements of `R[X_σ] ⊗[R] N` with the same coefficients are equal. -/
theorem ext_lid_rTensor_lcoeff {x y : MvPolynomial σ R ⊗[R] N}
    (h : ∀ e, TensorProduct.lid R N ((lcoeff R e).rTensor N x) =
      TensorProduct.lid R N ((lcoeff R e).rTensor N y)) : x = y := by
  classical
  have hcoord (e : σ →₀ ℕ) : (basisMonomials σ R).coord e = lcoeff R e :=
    (basisMonomials σ R).ext fun s ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      simp [coeff_monomial, Finsupp.single_apply]
  apply (TensorProduct.equivFinsuppOfBasisLeft (basisMonomials σ R)).injective
  ext e
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply,
    hcoord, h]

end Ext

section TensorEquivSum

variable {R σ ι S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- `MvPolynomial.tensorEquivSum` sends `p ⊗ 1` to `rename Sum.inl p`. -/
@[simp]
theorem tensorEquivSum_tmul_one (p : MvPolynomial σ S) :
    tensorEquivSum R σ ι S (p ⊗ₜ 1) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
  | mul_X p j hp =>
    rw [← mul_one (1 : MvPolynomial ι R), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hp,
      map_mul]
    simp

/-- `MvPolynomial.tensorEquivSum` sends `1 ⊗ q` to `rename Sum.inr (map (algebraMap R S) q)`. -/
@[simp]
theorem tensorEquivSum_one_tmul (q : MvPolynomial ι R) :
    tensorEquivSum R σ ι S (1 ⊗ₜ q) = rename Sum.inr (map (algebraMap R S) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [TensorProduct.tmul_add, hp, hq]
  | mul_X q j hq =>
    rw [← mul_one (1 : MvPolynomial σ S), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hq,
      map_mul]
    simp

end TensorEquivSum

section BaseChange

section CommSemiring

variable {ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Evaluating polynomials over `S` at `1 ⊗ₜ[R] y i` in `S ⊗[R] A` factors as the `S`-algebra
isomorphism `(algebraTensorAlgEquiv R S).symm` followed by `lTensor S (aeval y)`. -/
theorem aeval_one_tmul_eq_lTensor_comp_algebraTensorAlgEquiv_symm {S : Type*} [CommSemiring S]
    [Algebra R S] (y : ι → A) :
    aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i) =
      (Algebra.TensorProduct.lTensor S (aeval (R := R) y)).comp
        (algebraTensorAlgEquiv R S).symm.toAlgHom :=
  algHom_ext fun i ↦ by simp

/-- Evaluating a polynomial over `S` at `1 ⊗ₜ[R] y i` in `S ⊗[R] A` agrees with transporting along
`(algebraTensorAlgEquiv R S).symm` and applying `id_S ⊗ aeval y`. -/
theorem aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm {S : Type*} [CommSemiring S]
    [Algebra R S] (y : ι → A) (p : MvPolynomial ι S) :
    aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i) p =
      Algebra.TensorProduct.map (AlgHom.id R S) (aeval (R := R) y)
        ((algebraTensorAlgEquiv R S).symm p) := by
  have hl : (Algebra.TensorProduct.lTensor (S := S) S (aeval (R := R) y)).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R S) (aeval (R := R) y) := by
    ext <;> simp
  rw [aeval_one_tmul_eq_lTensor_comp_algebraTensorAlgEquiv_symm, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, ← AlgHom.restrictScalars_apply R, hl]

private theorem aeval_one_tmul_toRingHom {S : Type*} [CommSemiring S] [Algebra R S] (y : ι → A) :
    (aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i)).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id R S) (aeval (R := R) y)).toRingHom.comp
        (algebraTensorAlgEquiv R S).symm.toRingHom :=
  RingHom.ext (aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm y)

end CommSemiring

section CommRing

variable {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Module-finiteness of `MvPolynomial.aeval y` is preserved under base change to any `R`-algebra
`S`. -/
theorem finite_aeval_one_tmul (S : Type*) [CommRing S] [Algebra R S] {y : ι → A}
    (hfin : (aeval (R := R) y).Finite) :
    (aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i)).Finite := by
  rw [AlgHom.Finite, aeval_one_tmul_toRingHom]
  exact (RingHom.Finite.tensorProductMap (AlgHom.Finite.id R S) hfin).comp
    (RingHom.Finite.of_surjective _ (algebraTensorAlgEquiv R S).symm.surjective)

/-- Integrality of `MvPolynomial.aeval y` is preserved under base change to any `R`-algebra `S`. -/
theorem isIntegral_aeval_one_tmul (S : Type*) [CommRing S] [Algebra R S] {y : ι → A}
    (hint : (aeval (R := R) y).toRingHom.IsIntegral) :
    (aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i)).toRingHom.IsIntegral := by
  rw [aeval_one_tmul_toRingHom]
  exact RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (algebraTensorAlgEquiv R S).symm.surjective)
    (RingHom.IsIntegral.tensorProductMap (f := AlgHom.id R S)
      (RingHom.isIntegral_of_surjective _ Function.surjective_id) hint)

end CommRing

end BaseChange

end MvPolynomial
