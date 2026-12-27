/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Complexifying a complex algebra over the reals

For a complex algebra `A` with a compatible real algebra structure, the real tensor product
`ℂ ⊗[ℝ] A` splits as a product: the real algebra map

`ℂ ⊗[ℝ] A → A × A`, `a ⊗ x ↦ (a • x, conj a • x)`

is an isomorphism (`TauCeti.complexTensorProductEquivProd`). Its components are the
multiplication map and its twist by complex conjugation. For `A = ℂ` this is the splitting of the
étale `ℝ`-algebra `ℂ` over `ℂ` along its two points `id` and `conj`; on points of the Weil
restriction `Res_{ℂ/ℝ} 𝔾ₘ` it gives the splitting of the Deligne torus over `ℂ`. The splitting is
natural in `A` (`TauCeti.complexTensorProductEquivProd_lTensor`), and a conjugate-linear algebra
map exchanges the two components (`TauCeti.complexTensorProductEquivProd_lTensor_of_map_smul`). For
`A = ℂ`, conjugation of the second factor exchanges the two components up to conjugation
(`TauCeti.complexTensorProductEquivProd_lTensor_conjAe`).

The zero divisors need only a real algebra `A` with an element `i` such that `i * i = -1`. If `A`
is nontrivial, `I ⊗ 1 - 1 ⊗ i` and `I ⊗ 1 + 1 ⊗ i` are nonzero with product zero. So extending
real scalars to `ℂ` never yields a domain when the algebra already contains a square root of `-1`,
for instance when it contains `ℂ`, or for the quaternions.
This is distinct from the nonreduced tensor products caused by inseparability.
-/

public section

open TensorProduct

namespace TauCeti

-- Use the given real algebra's module rather than restriction of the complex module.
attribute [local instance high] Algebra.toModule

/-- Complexifying a nontrivial real algebra with a square root `i` of `-1` produces two nonzero
elements whose product is zero. The factors are `I ⊗ 1 - 1 ⊗ i` and `I ⊗ 1 + 1 ⊗ i`. -/
theorem exists_ne_zero_mul_eq_zero_complex_tensorProduct (A : Type*) [Ring A]
    [Nontrivial A] [Algebra ℝ A] {i : A} (hi : i * i = -1) :
    ∃ x y : ℂ ⊗[ℝ] A, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  -- `imaginaryPart`, the coordinate of `I` in `ℂ`, sends both factors to `1`, so neither is zero.
  let a : ℂ ⊗[ℝ] A := Complex.I ⊗ₜ[ℝ] (1 : A)
  let b : ℂ ⊗[ℝ] A := (1 : ℂ) ⊗ₜ[ℝ] i
  have hminus : a - b ≠ 0 := fun h ↦
    one_ne_zero (α := A) (by simpa [a, b] using congrArg (imaginaryPart A) h)
  have hplus : a + b ≠ 0 := fun h ↦
    one_ne_zero (α := A) (by simpa [a, b] using congrArg (imaginaryPart A) h)
  refine ⟨a - b, a + b, hminus, hplus, ?_⟩
  have ha : a * a = -1 := by
    simp [a, Complex.I_mul_I, neg_tmul, ← Algebra.TensorProduct.one_def]
  have hb : b * b = -1 := by
    simp [b, hi, tmul_neg, ← Algebra.TensorProduct.one_def]
  have hab : Commute a b := (Commute.one_right _).tmul (Commute.one_left _)
  calc
    (a - b) * (a + b) = a * a - b * b := hab.mul_self_sub_mul_self_eq'.symm
    _ = 0 := by rw [ha, hb, sub_self]

/-- The tensor product of `ℂ` over `ℝ` with a real algebra containing a square root `i` of `-1`
is not a domain. For the zero algebra the tensor product is zero. -/
theorem not_isDomain_complex_tensorProduct (A : Type*) [Ring A] [Algebra ℝ A] {i : A}
    (hi : i * i = -1) : ¬ IsDomain (ℂ ⊗[ℝ] A) := by
  intro h
  have : Nontrivial A := not_subsingleton_iff_nontrivial.1 fun _ ↦
    not_subsingleton (ℂ ⊗[ℝ] A) inferInstance
  have hmem : i ∉ Set.range (algebraMap ℝ A) := by
    rintro ⟨r, rfl⟩
    have hr : r * r = -1 := (algebraMap ℝ A).injective (by simpa using hi)
    nlinarith [mul_self_nonneg r]
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct (d := (-1 : ℝ)) hmem (by simpa using hi) ℂ
    ⟨Complex.I, by simp⟩

/-! ### The splitting of `ℂ ⊗[ℝ] A` -/

section Splitting

variable (A : Type*) [Ring A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]

/-- The real algebra map `ℂ ⊗[ℝ] A → A × A`, `a ⊗ x ↦ (a • x, conj a • x)`, underlying
`TauCeti.complexTensorProductEquivProd`. -/
private noncomputable def complexTensorProductToProd : ℂ ⊗[ℝ] A →ₐ[ℝ] A × A :=
  (Algebra.TensorProduct.mulLeft.restrictScalars ℝ).prod
    ((Algebra.TensorProduct.mulLeft.restrictScalars ℝ).comp
      (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)))

private theorem complexTensorProductToProd_tmul (a : ℂ) (x : A) :
    complexTensorProductToProd A (a ⊗ₜ x) = (a • x, (starRingEnd ℂ a) • x) := by
  simp [complexTensorProductToProd, Algebra.smul_def, Complex.conjAe_coe]

/-- The inverse of `complexTensorProductToProd`, `(u, v) ↦ 1 ⊗ (u + v) / 2 + I ⊗ (u - v) / 2i`. -/
private noncomputable def prodToComplexTensorProduct (p : A × A) : ℂ ⊗[ℝ] A :=
  1 ⊗ₜ ((1 / 2 : ℂ) • (p.1 + p.2)) + Complex.I ⊗ₜ ((-Complex.I / 2) • (p.1 - p.2))

private theorem prodToComplexTensorProduct_complexTensorProductToProd (t : ℂ ⊗[ℝ] A) :
    prodToComplexTensorProduct A (complexTensorProductToProd A t) = t := by
  obtain ⟨x, y, rfl⟩ := exists_one_tmul_add_I_tmul t
  simp only [map_add, complexTensorProductToProd_tmul, prodToComplexTensorProduct, Prod.fst_add,
    Prod.snd_add, map_one, Complex.conj_I, one_smul]
  congr 2
  · match_scalars <;> ring
  · match_scalars
    · ring
    · linear_combination -Complex.I_sq

private theorem complexTensorProductToProd_prodToComplexTensorProduct (p : A × A) :
    complexTensorProductToProd A (prodToComplexTensorProduct A p) = p := by
  simp only [prodToComplexTensorProduct, map_add, complexTensorProductToProd_tmul, map_one,
    Complex.conj_I, one_smul]
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> match_scalars
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- **The splitting of `ℂ ⊗[ℝ] A`.** For a complex algebra `A`, the real algebra map
`ℂ ⊗[ℝ] A → A × A`, `a ⊗ x ↦ (a • x, conj a • x)`, is an isomorphism. Its two components are the
multiplication map and its twist by complex conjugation; for `A = ℂ` they are the two points
`id, conj : ℂ → ℂ` of the étale `ℝ`-algebra `ℂ`. -/
noncomputable def complexTensorProductEquivProd : ℂ ⊗[ℝ] A ≃ₐ[ℝ] A × A :=
  { complexTensorProductToProd A with
    invFun := prodToComplexTensorProduct A
    left_inv := prodToComplexTensorProduct_complexTensorProductToProd A
    right_inv := complexTensorProductToProd_prodToComplexTensorProduct A }

variable {A}

@[simp]
theorem complexTensorProductEquivProd_tmul (a : ℂ) (x : A) :
    complexTensorProductEquivProd A (a ⊗ₜ x) = (a • x, (starRingEnd ℂ a) • x) :=
  complexTensorProductToProd_tmul A a x

/-- The inverse of the splitting is `(u, v) ↦ 1 ⊗ (u + v) / 2 + I ⊗ (u - v) / 2i`. -/
theorem complexTensorProductEquivProd_symm_apply (p : A × A) :
    (complexTensorProductEquivProd A).symm p =
      1 ⊗ₜ ((1 / 2 : ℂ) • (p.1 + p.2)) + Complex.I ⊗ₜ ((-Complex.I / 2) • (p.1 - p.2)) :=
  (rfl)

/-- **Naturality of the splitting**: for a complex algebra map `h : A → B`, the splitting of
`ℂ ⊗[ℝ] B` after `ℂ ⊗ h` is `h` applied to both components of the splitting of `ℂ ⊗[ℝ] A`. -/
theorem complexTensorProductEquivProd_lTensor {B : Type*} [Ring B] [Algebra ℝ B] [Algebra ℂ B]
    [IsScalarTower ℝ ℂ B] (h : A →ₐ[ℂ] B) (t : ℂ ⊗[ℝ] A) :
    complexTensorProductEquivProd B
        (Algebra.TensorProduct.lTensor (S := ℂ) ℂ (h.restrictScalars ℝ) t) =
      (h (complexTensorProductEquivProd A t).1, h (complexTensorProductEquivProd A t).2) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp
  | add t u ht hu => simp only [map_add, ht, hu, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

/-- **A conjugate-linear map exchanges the two components**: for a real algebra map `h : A → B`
with `h (a • x) = conj a • h x`, the splitting of `ℂ ⊗[ℝ] B` after `ℂ ⊗ h` is `h` applied to the
two components of the splitting of `ℂ ⊗[ℝ] A`, in the opposite order. -/
theorem complexTensorProductEquivProd_lTensor_of_map_smul {B : Type*} [Ring B] [Algebra ℝ B]
    [Algebra ℂ B] [IsScalarTower ℝ ℂ B] (h : A →ₐ[ℝ] B)
    (hh : ∀ (a : ℂ) (x : A), h (a • x) = starRingEnd ℂ a • h x) (t : ℂ ⊗[ℝ] A) :
    complexTensorProductEquivProd B (Algebra.TensorProduct.lTensor (S := ℂ) ℂ h t) =
      (h (complexTensorProductEquivProd A t).2, h (complexTensorProductEquivProd A t).1) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp [hh]
  | add t u ht hu => simp only [map_add, ht, hu, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

/-- **Complex conjugation exchanges the two components**: on `ℂ ⊗[ℝ] ℂ`, conjugating the second
factor turns a pair `(u, v)` into `(conj v, conj u)`. -/
theorem complexTensorProductEquivProd_lTensor_conjAe (t : ℂ ⊗[ℝ] ℂ) :
    complexTensorProductEquivProd ℂ
        (Algebra.TensorProduct.lTensor (S := ℂ) ℂ Complex.conjAe.toAlgHom t) =
      (starRingEnd ℂ (complexTensorProductEquivProd ℂ t).2,
        starRingEnd ℂ (complexTensorProductEquivProd ℂ t).1) :=
  complexTensorProductEquivProd_lTensor_of_map_smul _ (fun a x ↦ by simp [Complex.conjAe_coe]) t

end Splitting

end TauCeti
