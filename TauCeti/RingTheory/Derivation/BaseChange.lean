/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# Scalar extension of derivations

An `R`-derivation of a commutative `R`-algebra `A` extends to an `S`-derivation of `S ⊗[R] A`
by differentiating the second factor. The extension is linear in the derivation and is uniquely
determined by its values on `1 ⊗ a`. This is the scalar-extension step for comparing traces of
differentials after a coefficient extension.

The iterates of the extension are the extensions of the iterates. Hence local nilpotence of a
derivation passes to its scalar extension, and it is reflected whenever `a ↦ 1 ⊗ a` is injective.

Symmetrically, an `R`-derivation `D` of `A` gives the `R`-derivation `Derivation.rTensor B D`, that
is `D ⊗ id`, of `A ⊗[S] B`, for every `S`-algebra `B` over a semiring `S` mapping to `R`.
For an `R`-module `M` the operator `D ⊗ id` of `A ⊗[R] M` satisfies the Leibniz rule for scalars in
`A` (`Derivation.toLinearMap_rTensor_smul`).
-/

public section

open TensorProduct

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  {S : Type*} [CommSemiring S] [Algebra R S]

variable (S) in
/-- Extend a derivation by differentiating the second factor of a tensor product. -/
noncomputable def baseChange (D : Derivation R A A) :
    Derivation S (S ⊗[R] A) (S ⊗[R] A) where
  __ := D.toLinearMap.baseChange S
  map_one_eq_zero' := by
    rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]
    simp only [coeFn_coe, map_one_eq_zero, tmul_zero]
  leibniz' a b := by
    induction a using TensorProduct.inductionOn with
    | add a a' ha ha' =>
      simp only [add_mul, map_add, ha, ha', add_smul, smul_add,
        add_comm, add_left_comm, add_assoc]
    | tmul s a =>
      induction b using TensorProduct.inductionOn with
      | add b b' hb hb' =>
        simp only [mul_add, map_add, hb, hb', smul_add, add_smul,
          add_comm, add_left_comm, add_assoc]
      | tmul s' b =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
        simp only [coeFn_coe, leibniz, smul_eq_mul, tmul_add,
          Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm s s']

/-- The extended derivation differentiates the right tensor factor. -/
@[simp]
theorem baseChange_tmul (D : Derivation R A A) (s : S) (a : A) :
    D.baseChange S (s ⊗ₜ[R] a) = s ⊗ₜ[R] D a := by
  rfl

/-- The underlying linear map is the ordinary scalar extension. -/
@[simp]
theorem baseChange_toLinearMap (D : Derivation R A A) :
    (D.baseChange S).toLinearMap = D.toLinearMap.baseChange S := by
  rfl

/-- The iterates of the extended derivation are the scalar extensions of the iterates of the
derivation. -/
@[simp]
theorem iterate_baseChange_tmul (D : Derivation R A A) (n : ℕ) (s : S) (a : A) :
    (D.baseChange S)^[n] (s ⊗ₜ[R] a) = s ⊗ₜ[R] D^[n] a := by
  induction n generalizing a with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, baseChange_tmul, ih]

/-- Local nilpotence of a derivation passes to its scalar extension. -/
theorem exists_iterate_baseChange_eq_zero {D : Derivation R A A}
    (hD : ∀ a, ∃ n, D^[n] a = 0) (x : S ⊗[R] A) : ∃ n, (D.baseChange S)^[n] x = 0 := by
  refine exists_iterate_eq_zero_of_adjoin_eq_top ((D.baseChange S).restrictScalars R)
    (Algebra.TensorProduct.adjoin_tmul_eq_top R S A) ?_ x
  rintro _ ⟨s, a, rfl⟩
  obtain ⟨n, hn⟩ := hD a
  exact ⟨n, by rw [coe_restrictScalars, iterate_baseChange_tmul, hn, tmul_zero]⟩

/-- **Local nilpotence of a derivation is invariant under scalar extension** along which
`a ↦ 1 ⊗ a` is injective: for instance when `S` is faithfully flat over `R`, or when `A` is flat
over `R` and `R → S` is injective, so along every extension of fields. -/
theorem exists_iterate_baseChange_eq_zero_iff (D : Derivation R A A)
    (hinj : Function.Injective (TensorProduct.mk R S A 1)) :
    (∀ x : S ⊗[R] A, ∃ n, (D.baseChange S)^[n] x = 0) ↔ ∀ a, ∃ n, D^[n] a = 0 := by
  refine ⟨fun hD a ↦ ?_, exists_iterate_baseChange_eq_zero⟩
  obtain ⟨n, hn⟩ := hD (1 ⊗ₜ[R] a)
  rw [iterate_baseChange_tmul] at hn
  exact ⟨n, hinj (by simpa using hn)⟩

/-- A derivation of `A ⊗[S] B` is determined by its values on the two factors. -/
@[ext]
theorem tensorProduct_ext {S R A B M : Type*} [CommSemiring S] [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra S R] [Algebra S A] [Algebra R A] [IsScalarTower S R A] [Algebra S B]
    [AddCommMonoid M] [Module R M] [Module (A ⊗[S] B) M] {D E : Derivation R (A ⊗[S] B) M}
    (hl : ∀ a : A, D (a ⊗ₜ[S] 1) = E (a ⊗ₜ[S] 1))
    (hr : ∀ b : B, D (1 ⊗ₜ[S] b) = E (1 ⊗ₜ[S] b)) : D = E := by
  apply Derivation.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    have h : a ⊗ₜ[S] b = (a ⊗ₜ[S] 1) * (1 ⊗ₜ[S] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, leibniz, leibniz, hl, hr]

/-- An `S`-derivation of `S ⊗[R] A` is determined by its values on the right factor. -/
@[ext]
theorem baseChange_ext {M : Type*} [AddCommMonoid M] [Module S M]
    [Module (S ⊗[R] A) M] {D E : Derivation S (S ⊗[R] A) M}
    (h : ∀ a : A, D (1 ⊗ₜ[R] a) = E (1 ⊗ₜ[R] a)) : D = E := by
  refine tensorProduct_ext (fun s ↦ ?_) h
  have hs : s ⊗ₜ[R] (1 : A) = algebraMap S (S ⊗[R] A) s := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [hs, map_algebraMap, map_algebraMap]

/-- Extending the zero derivation gives zero. -/
@[simp]
theorem baseChange_zero : (0 : Derivation R A A).baseChange S = 0 := by
  apply baseChange_ext
  intro a
  simp

/-- Scalar extension preserves addition of derivations. -/
@[simp]
theorem baseChange_add (D E : Derivation R A A) :
    (D + E).baseChange S = D.baseChange S + E.baseChange S := by
  apply baseChange_ext
  intro a
  simp [tmul_add]

/-- Extending an `A`-multiple of a derivation multiplies the extension by `1 ⊗ a`. -/
@[simp]
theorem baseChange_smul (a : A) (D : Derivation R A A) :
    (a • D).baseChange S = ((1 : S) ⊗ₜ[R] a) • D.baseChange S := by
  apply baseChange_ext
  intro b
  simp [Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul]

/-- Scalar extension preserves finite sums of derivations. -/
@[simp]
theorem baseChange_sum {ι : Type*} (t : Finset ι) (D : ι → Derivation R A A) :
    (∑ i ∈ t, D i).baseChange S = ∑ i ∈ t, (D i).baseChange S := by
  apply baseChange_ext
  intro a
  simp [tmul_sum]

/-- **The Leibniz rule for scalars**: the operator `D ⊗ id` of `A ⊗[R] M` satisfies
`(D ⊗ id) (a • m) = a • (D ⊗ id) m + D a • m`. -/
theorem toLinearMap_rTensor_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (D : Derivation R A A) (a : A) (m : A ⊗[R] M) :
    (D : A →ₗ[R] A).rTensor M (a • m) = a • (D : A →ₗ[R] A).rTensor M m + D a • m := by
  induction m with
  | add m m' h h' => simp only [smul_add, map_add, h, h', add_add_add_comm]
  | tmul b m => simp [smul_tmul', add_tmul, mul_comm]

section RTensor

variable {S R A : Type*} [CommSemiring S] [CommSemiring R] [CommSemiring A] [Algebra S R]
  [Algebra S A] [Algebra R A] [IsScalarTower S R A] (B : Type*) [CommSemiring B] [Algebra S B]

/-- The derivation `D ⊗ id` of `A ⊗[S] B`, which differentiates the first factor of a tensor
product. It is linear over the base ring `R` of `D`, which may be larger than `S`. -/
noncomputable def rTensor (D : Derivation R A A) : Derivation R (A ⊗[S] B) (A ⊗[S] B) :=
  (((D.restrictScalars S).baseChange B).restrictScalars S).conjAlgEquiv
    (Algebra.TensorProduct.comm S B A) |>.ofMapAlgebraMap fun r ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply]

/-- The derivation `D ⊗ id` differentiates the left tensor factor. -/
@[simp]
theorem rTensor_tmul (D : Derivation R A A) (a : A) (b : B) :
    D.rTensor B (a ⊗ₜ[S] b) = D a ⊗ₜ[S] b := by
  simp [rTensor]

/-- The underlying linear map is the ordinary tensor product with the identity. -/
@[simp]
theorem rTensor_toLinearMap (D : Derivation R A A) :
    (D.rTensor B : Derivation R (A ⊗[S] B) (A ⊗[S] B)).toLinearMap =
      AlgebraTensorModule.rTensor S B D.toLinearMap := by
  ext
  simp

/-- Tensoring the zero derivation gives zero. -/
@[simp]
theorem rTensor_zero : (0 : Derivation R A A).rTensor (S := S) B = 0 := by
  apply tensorProduct_ext <;> intro <;> simp

/-- Tensoring with the identity preserves addition of derivations. -/
@[simp]
theorem rTensor_add (D E : Derivation R A A) :
    (D + E).rTensor (S := S) B = D.rTensor B + E.rTensor B := by
  apply tensorProduct_ext <;> intro <;> simp [add_tmul]

/-- Tensoring an `A`-multiple of a derivation multiplies the result by `a ⊗ 1`. -/
@[simp]
theorem rTensor_smul (a : A) (D : Derivation R A A) :
    (a • D).rTensor (S := S) B = (a ⊗ₜ[S] (1 : B)) • D.rTensor B := by
  apply tensorProduct_ext <;> intro <;> simp

/-- Tensoring with the identity preserves finite sums of derivations. -/
@[simp]
theorem rTensor_sum {ι : Type*} (t : Finset ι) (D : ι → Derivation R A A) :
    (∑ i ∈ t, D i).rTensor (S := S) B = ∑ i ∈ t, (D i).rTensor B := by
  apply tensorProduct_ext <;> intro <;> simp [sum_tmul]

section Ring

variable {S R A : Type*} [CommSemiring S] [CommRing R] [CommRing A] [Algebra S R] [Algebra S A]
  [Algebra R A] [IsScalarTower S R A] (B : Type*) [CommSemiring B] [Algebra S B]

/-- Tensoring with the identity preserves negation of derivations. -/
@[simp]
theorem rTensor_neg (D : Derivation R A A) : (-D).rTensor (S := S) B = -D.rTensor B := by
  apply tensorProduct_ext <;> intro <;> simp [neg_tmul]

/-- Tensoring with the identity preserves subtraction of derivations. -/
@[simp]
theorem rTensor_sub (D E : Derivation R A A) :
    (D - E).rTensor (S := S) B = D.rTensor B - E.rTensor B := by
  simp [sub_eq_add_neg]

end Ring

end RTensor

section Ring

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing S] [Algebra R S]

/-- Scalar extension preserves negation of derivations. -/
@[simp]
theorem baseChange_neg (D : Derivation R A A) :
    (-D).baseChange S = -D.baseChange S := by
  apply baseChange_ext
  intro a
  simp [tmul_neg]

/-- Scalar extension preserves subtraction of derivations. -/
@[simp]
theorem baseChange_sub (D E : Derivation R A A) :
    (D - E).baseChange S = D.baseChange S - E.baseChange S := by
  simp [sub_eq_add_neg]

end Ring

end Derivation
