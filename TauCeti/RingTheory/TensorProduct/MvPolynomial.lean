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
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.IsIntegral

/-!
# Extension of scalars of multivariate polynomials

Under the identification `A ⊗[R] R[X_σ] ≃ A[X_σ]` of `MvPolynomial.algebraTensorAlgEquiv`, the
power `(u + a v) ^ i` of polynomials `u, v` over `R` and a scalar `a` of `A` is the image of the
tensor `∑ₗ (i choose l) aˡ ⊗ uⁱ⁻ˡ vˡ`. Contracting the `A`-leg of this tensor against a
linear functional gives a weighted sum of the binomial terms. For `A = R[t]` and `a = -t`,
coefficient functionals extract individual terms: the coefficient of `tⁿ` in `(u - t v) ^ i`
is `(-1)ⁿ (i choose n) uⁱ⁻ⁿ vⁿ`.

An algebra map from an `R`-algebra to a polynomial algebra over `S` is a base change along `R → S`
as soon as it sends some family of generators to the variables
(`MvPolynomial.isBaseChange_of_adjoin_range_eq_top`).

An element of `R[X_σ] ⊗[R] N` is determined by its coefficients, the images of the coefficient
functionals `MvPolynomial.lcoeff R e` on the polynomial leg.

Mathlib's `MvPolynomial.tensorEquivSum : S[X_σ] ⊗[R] R[X_ι] ≃ₐ[S] S[X_(σ ⊕ ι)]` sends `p ⊗ 1` to
`rename Sum.inl p` and `1 ⊗ q` to `rename Sum.inr q` (with coefficients pushed to `S`).

If `T` is the base change along `A → k` of an `A`-algebra `E` that is an algebra over `A[X_σ]`,
then `T` is also the base change of `E` along `A[X_σ] → k[X_σ]`.

Evaluating `S[X_ι]` at `1 ⊗ₜ yᵢ` inside `S ⊗[R] A` factors as `(algebraTensorAlgEquiv R S).symm`
followed by `lTensor S (aeval y)`
(`MvPolynomial.aeval_one_tmul_eq_lTensor_comp_algebraTensorAlgEquiv_symm`,
`MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm`). Consequently, module-finiteness
and integrality of `MvPolynomial.aeval y` are preserved under arbitrary base change `S / R`
(`MvPolynomial.finite_aeval_one_tmul`, `MvPolynomial.isIntegral_aeval_one_tmul`).

## Main declarations

* `MvPolynomial.isBaseChange_mapAlgHom` identifies extension of coefficients with base change.
* `MvPolynomial.isBaseChange_of_adjoin_range_eq_top`: an algebra map sending generators of `A` over
  `R` to the variables of a polynomial algebra over `S` is the base change of `A` to `S`.
* `MvPolynomial.isPushout_of_isPushout`: base change along the coefficients is base change along
  the polynomial rings; `MvPolynomial.isScalarTower_of_algebraMap_X` provides the scalar tower.
* `MvPolynomial.apply_algebraTensorAlgEquiv_eq` compares linear coordinate equations and their
  scalar extensions on arbitrary tensors.
* `MvPolynomial.coeff_algebraTensorAlgEquiv`: the coefficients of the image of a tensor in
  `A[X_σ]` are its coordinates in the base-changed monomial basis.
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

/-- **Recognizing a polynomial algebra as a base change.** Let `A` be an `R`-algebra generated by a
family `x`, and let `S` be an `R`-algebra. An `R`-algebra map `f : A → B` exhibits the `S`-algebra
`B` as the base change `S ⊗[R] A` as soon as `B` is a polynomial algebra over `S` with the elements
`f (x i)` as variables. The generators `x` may satisfy relations over `R`. -/
theorem isBaseChange_of_adjoin_range_eq_top {R S A B ι : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [CommSemiring B] [Algebra R S] [Algebra R A] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] {x : ι → A} (hx : Algebra.adjoin R (Set.range x) = ⊤)
    (f : A →ₐ[R] B) (e : MvPolynomial ι S ≃ₐ[S] B) (hf : ∀ i, f (x i) = e (X i)) :
    IsBaseChange S f.toLinearMap := by
  let g : MvPolynomial ι S →ₐ[S] S ⊗[R] A := aeval fun i ↦ 1 ⊗ₜ x i
  let F : S ⊗[R] A →ₐ[S] B := Algebra.TensorProduct.lift (Algebra.ofId _ _) f fun _ _ ↦ .all _ _
  have hFg : F.comp (g.comp e.symm.toAlgHom) = .id _ _ := by
    have h : F.comp g = e.toAlgHom := by ext i; simp [F, g, hf]
    rw [← AlgHom.comp_assoc, h]
    ext
    simp
  have hgF : (g.comp e.symm.toAlgHom).comp F = .id _ _ := by
    refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext_of_adjoin_eq_top hx ?_)
    rintro _ ⟨i, rfl⟩
    simp [F, g, hf]
  refine IsBaseChange.of_equiv (AlgEquiv.ofAlgHom F _ hFg hgF).toLinearEquiv fun a ↦ ?_
  simp [F]

section Pushout

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- If `T` is the base change of an `A[X_σ]`-algebra `E` along `A → k`, then it is also its base
change along `A[X_σ] → k[X_σ]`. -/
theorem isPushout_of_isPushout (A k : Type*) {σ E T : Type*} [CommSemiring A]
    [CommSemiring E] [CommSemiring k] [CommSemiring T] [Algebra A E] [Algebra A k] [Algebra A T]
    [Algebra k T] [Algebra E T]
    [IsScalarTower A k T] [IsScalarTower A E T] [Algebra.IsPushout A k E T]
    [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    [Algebra (MvPolynomial σ A) T] [IsScalarTower (MvPolynomial σ A) E T]
    [IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T] :
    Algebra.IsPushout (MvPolynomial σ A) (MvPolynomial σ k) E T := by
  have hp : Algebra.IsPushout A E k T := .symm inferInstance
  have : IsScalarTower A (MvPolynomial σ k) T := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A k T, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) T,
      ← IsScalarTower.algebraMap_apply A k (MvPolynomial σ k)]
  have h := (Algebra.IsPushout.comp_iff A (MvPolynomial σ A) k (MvPolynomial σ k) (T := E)
    (T' := T)).mp hp
  exact h.symm

/-- Compatible coefficient structures and agreement on the variables give a scalar tower
`A[X_σ] → k[X_σ] → T`. -/
theorem isScalarTower_of_algebraMap_X {A k σ T : Type*} [CommSemiring A] [CommSemiring k]
    [CommSemiring T] [Algebra A k] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
    [Algebra (MvPolynomial σ A) T] [IsScalarTower A (MvPolynomial σ A) T]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    (h : ∀ i, algebraMap (MvPolynomial σ k) T (.X i) = algebraMap (MvPolynomial σ A) T (.X i)) :
    IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T := .of_algebraMap_eq' <| by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, algebraMap_def, map_C, ← MvPolynomial.algebraMap_eq,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply A _ T,
      ← IsScalarTower.algebraMap_apply k _ T, ← IsScalarTower.algebraMap_apply A k T]
  · rw [RingHom.comp_apply, algebraMap_def, map_X, h]

end Pushout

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

section Coeff

variable {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The coefficients of the image of a tensor under `A ⊗[R] R[X_σ] ≃ A[X_σ]` are its coordinates
in the base change of the monomial basis. -/
theorem coeff_algebraTensorAlgEquiv (x : A ⊗[R] MvPolynomial σ R) (m : σ →₀ ℕ) :
    (algebraTensorAlgEquiv R A x).coeff m = ((basisMonomials σ R).baseChange A).repr x m := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    have hrepr : (basisMonomials σ R).repr p m = p.coeff m := rfl
    simp [Module.Basis.baseChange_repr_tmul, hrepr, coeff_map, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp [hx, hy]

end Coeff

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
