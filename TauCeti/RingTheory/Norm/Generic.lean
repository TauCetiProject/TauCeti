/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Affine
public import TauCeti.RingTheory.Norm.NonZeroDivisors
public import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Norm form in a basis

The determinant of left multiplication by the universal element specializes to the
norm of any element after extending scalars. At the identity its value is one, so
the polynomial is nonzero over a nontrivial base ring.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace Module.Basis

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Basis ι R A)

/-- The determinant of left multiplication by the universal element in the basis `b`. -/
def normForm [Finite ι] : MvPolynomial ι R :=
  Algebra.norm (MvPolynomial ι R) (b.affinePointsEquiv (MvPolynomial ι R) (AlgHom.id _ _))

/-- The universal element has the variables themselves as its coordinates. -/
theorem normForm_def [Fintype ι] :
    b.normForm = Algebra.norm (MvPolynomial ι R) (∑ i, (X i : MvPolynomial ι R) ⊗ₜ[R] b i) := by
  simp [normForm, affinePointsEquiv_apply]

variable [Finite ι] {S : Type*} [CommRing S] [Algebra R S]

/-- Evaluation computes the norm after extension of scalars. -/
theorem map_normForm (f : MvPolynomial ι R →ₐ[R] S) :
    f b.normForm = Algebra.norm S (b.affinePointsEquiv S f) := by
  let := Fintype.ofFinite ι
  rw [b.affinePointsEquiv_apply, b.norm_sum_tmul_eq_aeval, ← b.normForm_def]
  exact DFunLike.congr_fun (aeval_unique f) b.normForm

/-- Evaluation at the identity gives one. -/
@[simp]
theorem affinePointsEquiv_symm_one_normForm :
    (b.affinePointsEquiv R).symm 1 b.normForm = 1 := by
  simp [map_normForm]

/-- The norm form is nonzero over a nontrivial base ring. -/
theorem normForm_ne_zero [Nontrivial R] : b.normForm ≠ 0 := by
  intro h
  have he := b.affinePointsEquiv_symm_one_normForm
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The norm form tests invertibility in the scalar extension. -/
theorem isUnit_map_normForm_iff (f : MvPolynomial ι R →ₐ[R] S) :
    IsUnit (f b.normForm) ↔ IsUnit (b.affinePointsEquiv S f) := by
  let := Module.Free.of_basis (Algebra.TensorProduct.basis S b)
  let := Module.Finite.of_basis (Algebra.TensorProduct.basis S b)
  rw [map_normForm, Algebra.isUnit_norm_iff]

/-- The norm form after extending scalars is obtained by mapping the coefficients. -/
theorem normForm_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (Algebra.TensorProduct.basis S b).normForm = MvPolynomial.map (algebraMap R S) b.normForm := by
  let := Fintype.ofFinite ι
  rw [normForm_def, normForm_def, TauCeti.Algebra.norm_sum_X_tmul_tensorProductBasis]

end Module.Basis
