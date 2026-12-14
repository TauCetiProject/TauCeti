/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Hom

/-!
# Scalar extension of tensor space and its place action

The word bases identify scalar extension of `(Rⁿ)^{⊗d}` with `(Sⁿ)^{⊗d}` for every
commutative-semiring algebra `S` over `R`. This comparison sends a pure tensor to the tensor
obtained by extending every coordinate, and intertwines the place permutations. The induced
comparison of endomorphism algebras extends every word-matrix entry along `R → S`.
These formulas supply the tensor-space comparison for scalar extension of Schur actions;
neither flatness nor an invertible factorial is needed. Empty words and empty alphabets are
included.

The construction uses Mathlib's `Module.Basis.baseChange` and `Module.Basis.equiv`.
The basis-transport pattern follows `TauCeti.Khovanov.circleBaseChange`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (n d : ℕ)

/-- Extension of coefficients on tensor space, preserving each word basis vector. -/
noncomputable def tensorPowerBaseChange :
    S ⊗[R] (⨂[R] _ : Fin d, Fin n → R) ≃ₗ[S] (⨂[S] _ : Fin d, Fin n → S) :=
  ((tensorPowerBasis R n d).baseChange S).equiv (tensorPowerBasis S n d) (Equiv.refl _)

/-- The tensor-space comparison preserves the word basis. -/
@[simp↓]
theorem tensorPowerBaseChange_one_tmul_basis (I : Fin d → Fin n) :
    tensorPowerBaseChange R S n d (1 ⊗ₜ[R] tensorPowerBasis R n d I) =
      tensorPowerBasis S n d I := by
  simpa only [tensorPowerBaseChange, Module.Basis.baseChange_apply, Equiv.refl_apply] using
    ((tensorPowerBasis R n d).baseChange S).equiv_apply I
      (tensorPowerBasis S n d) (Equiv.refl _)

/-- The inverse tensor-space comparison sends a word to its scalar-extended word. -/
@[simp↓]
theorem tensorPowerBaseChange_symm_basis (I : Fin d → Fin n) :
    (tensorPowerBaseChange R S n d).symm (tensorPowerBasis S n d I) =
      1 ⊗ₜ[R] tensorPowerBasis R n d I := by
  rw [LinearEquiv.symm_apply_eq, tensorPowerBaseChange_one_tmul_basis]

/-- Word coordinates extend along the coefficient map. -/
@[simp]
theorem tensorPowerBasis_repr_tensorPowerBaseChange_tmul (s : S)
    (x : ⨂[R] _ : Fin d, Fin n → R) (I : Fin d → Fin n) :
    (tensorPowerBasis S n d).repr (tensorPowerBaseChange R S n d (s ⊗ₜ[R] x)) I =
      algebraMap R S ((tensorPowerBasis R n d).repr x I) * s := by
  simp [tensorPowerBaseChange, Module.Basis.equiv, Algebra.smul_def]

/-- On pure tensors the comparison applies the coefficient map in every factor, retaining
the outside scalar even in tensor degree zero. -/
@[simp]
theorem tensorPowerBaseChange_tmul_tprod (s : S) (v : Fin d → Fin n → R) :
    tensorPowerBaseChange R S n d (s ⊗ₜ[R] PiTensorProduct.tprod R v) =
      s • PiTensorProduct.tprod S (fun i j ↦ algebraMap R S (v i j)) := by
  apply (tensorPowerBasis S n d).ext_elem
  intro I
  rw [tensorPowerBasis_repr_tensorPowerBaseChange_tmul]
  simp [tensorPowerBasis_def, mul_comm]

/-- Scalar extension of tensor space intertwines place permutations. -/
@[simp↓]
theorem tensorPowerBaseChange_permTensorAction (σ : Equiv.Perm (Fin d))
    (x : S ⊗[R] (⨂[R] _ : Fin d, Fin n → R)) :
    tensorPowerBaseChange R S n d ((permTensorAction R n d σ).baseChange S x) =
      permTensorAction S n d σ (tensorPowerBaseChange R S n d x) := by
  have h : (tensorPowerBaseChange R S n d).toLinearMap ∘ₗ
        (permTensorAction R n d σ).baseChange S =
      permTensorAction S n d σ ∘ₗ (tensorPowerBaseChange R S n d).toLinearMap := by
    refine ((tensorPowerBasis R n d).baseChange S).ext fun I ↦ ?_
    simp only [Module.Basis.baseChange_apply, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      permTensorAction_tensorPowerBasis, tensorPowerBaseChange_one_tmul_basis]
  exact LinearMap.congr_fun h x

/-- Scalar extension of the full endomorphism algebra of tensor space, transported to tensor
space over the new ring. -/
noncomputable def tensorPowerEndBaseChange :
    S ⊗[R] Module.End R (⨂[R] _ : Fin d, Fin n → R) ≃ₐ[S]
      Module.End S (⨂[S] _ : Fin d, Fin n → S) := by
  letI := Module.Free.of_basis (tensorPowerBasis R n d)
  letI := Module.Finite.of_basis (tensorPowerBasis R n d)
  exact (Module.End.baseChangeAlgEquiv R S (⨂[R] _ : Fin d, Fin n → R)).trans
    ((tensorPowerBaseChange R S n d).conjAlgEquiv S)

/-- Evaluation of the endomorphism comparison on pure tensors. -/
@[simp]
theorem tensorPowerEndBaseChange_tmul_apply (s : S)
    (f : Module.End R (⨂[R] _ : Fin d, Fin n → R))
    (x : ⨂[S] _ : Fin d, Fin n → S) :
    tensorPowerEndBaseChange R S n d (s ⊗ₜ[R] f) x =
      s • tensorPowerBaseChange R S n d
        (f.baseChange S ((tensorPowerBaseChange R S n d).symm x)) := by
  simp [tensorPowerEndBaseChange, LinearEquiv.conjAlgEquiv_apply]

/-- Scalar extension of an endomorphism maps its word-matrix entries along `R → S`. -/
theorem toMatrix_tensorPowerEndBaseChange_tmul (s : S)
    (f : Module.End R (⨂[R] _ : Fin d, Fin n → R)) :
    LinearMap.toMatrix (tensorPowerBasis S n d) (tensorPowerBasis S n d)
        (tensorPowerEndBaseChange R S n d (s ⊗ₜ[R] f)) =
      s • (LinearMap.toMatrix (tensorPowerBasis R n d) (tensorPowerBasis R n d) f).map
        (algebraMap R S) := by
  ext I J
  simp only [LinearMap.toMatrix_apply, tensorPowerEndBaseChange_tmul_apply,
    tensorPowerBaseChange_symm_basis, LinearMap.baseChange_tmul, map_smul,
    tensorPowerBasis_repr_tensorPowerBaseChange_tmul, mul_one, Finsupp.smul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]

/-- The endomorphism comparison preserves every place permutation. -/
@[simp↓]
theorem tensorPowerEndBaseChange_one_tmul_permTensorAction (σ : Equiv.Perm (Fin d)) :
    tensorPowerEndBaseChange R S n d (1 ⊗ₜ[R] permTensorAction R n d σ) =
      permTensorAction S n d σ := by
  apply LinearMap.ext
  intro x
  rw [tensorPowerEndBaseChange_tmul_apply, one_smul,
    tensorPowerBaseChange_permTensorAction, LinearEquiv.apply_symm_apply]

/-- Extending an element of the symmetric-group algebra extends its coefficients and
preserves its action on tensor space. -/
theorem tensorPowerEndBaseChange_one_tmul_permTensorActionAlgHom
    (a : MonoidAlgebra R (Equiv.Perm (Fin d))) :
    tensorPowerEndBaseChange R S n d (1 ⊗ₜ[R] permTensorActionAlgHom R n d a) =
      permTensorActionAlgHom S n d
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId R S) a) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [permTensorActionAlgHom_of, tensorPowerEndBaseChange_one_tmul_permTensorAction]
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapAlgHom_single, map_one,
      ← MonoidAlgebra.of_apply, permTensorActionAlgHom_of]
  | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
  | smul r a ha =>
    simp only [map_smul, TensorProduct.tmul_smul]
    simp only [← algebraMap_smul S r, map_smul, ha]

end TauCeti
