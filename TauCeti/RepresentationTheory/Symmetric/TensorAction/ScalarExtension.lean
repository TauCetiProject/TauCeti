/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.CoefficientExtension
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.BaseChange
import TauCeti.RepresentationTheory.OfMulAction.Hecke.ScalarExtension

/-!
# Scalar extension of the tensor-place centralizer

Bases with a common alphabet identify the word matrices over two coefficient rings.
For finite word sets, transporting scalar extension of the permutation Hecke algebra
gives an algebra isomorphism on centralizers. Its entry formula shows that this is
ordinary extension of matrix coefficients even when the ring map is non-flat.

For the standard bases, `tensorCentralizerBaseChange_tmul_val` identifies the underlying
endomorphism with scalar extension along `tensorPowerEndBaseChange`. The two naturality
identities for `SchurAlgebra.equivTensorCentralizer` apply to arbitrary tensors.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Theorem 2.6c.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3, equation (2).
-/

public section

open scoped TensorProduct

open TauCeti

open MatrixMonoid SchurAlgebra
open scoped TensorWord

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type*} {n : ℕ}
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
  (b : Module.Basis ι R M) (c : Module.Basis ι S N)

/-- Evaluating an extended functional on a word monomial extends its matrix entry. -/
@[simp]
theorem TauCeti.SchurAlgebra.baseChangeAlgEquiv_tmul_apply_homogeneousWordMonomial
    [Fintype ι] [DecidableEq ι] (s : S) (f : SchurAlgebra R ι n) (I J : Fin n → ι) :
    baseChangeAlgEquiv R S ι n (s ⊗ₜ[R] f) (homogeneousWordMonomial S ι I J) =
      s * algebraMap R S (f (homogeneousWordMonomial R ι I J)) := by
  simp only [homogeneousWordMonomial_eq_basis, baseChangeAlgEquiv_tmul_apply_basis]

namespace Module.Basis

/-- The tensor-place centralizer commutes with arbitrary scalar extension.
The chosen bases identify the letters before and after extension. -/
noncomputable def tensorCentralizerBaseChange (κ : Type*) [Finite κ] [Finite (κ → ι)] :
    S ⊗[R] (Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M κ).asAlgebraHom)) ≃ₐ[S]
    Subalgebra.centralizer S
      (Set.range (PiTensorProduct.reindexRepresentation S N κ).asAlgebraHom) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (wordHeckeEquivTensorCentralizer R κ b).symm).trans
      ((PermutationHecke.baseChangeAlgEquiv _ _ R S).trans (wordHeckeEquivTensorCentralizer S κ c))

/-- The output-input entries of a commuting operator extend coefficientwise. -/
@[simp↓]
theorem repr_tensorCentralizerBaseChange_tmul {κ : Type*} [Finite κ] [Finite (κ → ι)] (s : S)
    (φ : Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M κ).asAlgebraHom))
    (I J : κ → ι) :
    (Basis.piTensorProduct fun _ : κ ↦ c).repr
        ((tensorCentralizerBaseChange b c κ (s ⊗ₜ[R] φ)).val
          ((Basis.piTensorProduct fun _ : κ ↦ c) J)) I =
      s * algebraMap R S ((Basis.piTensorProduct fun _ : κ ↦ b).repr
        (φ.val ((Basis.piTensorProduct fun _ : κ ↦ b) J)) I) := by
  rw [tensorCentralizerBaseChange, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct]
  simp

variable [Fintype ι] [DecidableEq ι]

/-- Recovering a functional from a commuting operator commutes with scalar extension. -/
@[simp]
theorem equivTensorCentralizer_symm_tensorCentralizerBaseChange
    (z : S ⊗[R] (Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M (Fin n)).asAlgebraHom))) :
    (equivTensorCentralizer S n c).symm (tensorCentralizerBaseChange b c (Fin n) z) =
      baseChangeAlgEquiv R S ι n
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (equivTensorCentralizer R n b).symm.toAlgHom z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s φ =>
    apply ext_homogeneousWordMonomial
    intro I J
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extending a Schur action gives the action of the extended functional. -/
@[simp]
theorem tensorCentralizerBaseChange_map_equivTensorCentralizer
    (z : S ⊗[R] SchurAlgebra R ι n) :
    tensorCentralizerBaseChange b c (Fin n)
        (Algebra.TensorProduct.map (AlgHom.id S S) (equivTensorCentralizer R n b).toAlgHom z) =
      equivTensorCentralizer S n c (baseChangeAlgEquiv R S ι n z) := by
  apply (equivTensorCentralizer S n c).symm.injective
  rw [equivTensorCentralizer_symm_tensorCentralizerBaseChange, AlgEquiv.symm_apply_apply]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp]
  simp

/-- Scalar extension of an individual action, in the pure tensor normal form. -/
@[simp]
theorem tensorCentralizerBaseChange_tmul_equivTensorCentralizer
    (s : S) (f : SchurAlgebra R ι n) :
    tensorCentralizerBaseChange b c (Fin n) (s ⊗ₜ[R] equivTensorCentralizer R n b f) =
      equivTensorCentralizer S n c (baseChangeAlgEquiv R S ι n (s ⊗ₜ[R] f)) := by
  simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom] using
    tensorCentralizerBaseChange_map_equivTensorCentralizer b c (s ⊗ₜ[R] f)

/-- An orbit indicator over the target ring descends to the same dual monomial
acting over the source ring. -/
@[simp]
theorem tensorCentralizerBaseChange_symm_equivTensorCentralizer_basis
    (m : {m : ι × ι →₀ ℕ // m.degree = n}) :
    (tensorCentralizerBaseChange b c (Fin n)).symm
        (equivTensorCentralizer S n c (basis S ι n m)) =
      1 ⊗ₜ[R] equivTensorCentralizer R n b (basis R ι n m) := by
  rw [AlgEquiv.symm_apply_eq]
  simp

end Module.Basis

namespace TauCeti

open Module.Basis

/-- In standard coordinates, the comparison restricts scalar extension of endomorphisms
of tensor space to the commutant of place permutations. -/
theorem tensorCentralizerBaseChange_tmul_val {d : ℕ} (s : S)
    (φ : Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R (Fin d → R) (Fin n)).asAlgebraHom)) :
    (tensorCentralizerBaseChange (Pi.basisFun R (Fin d)) (Pi.basisFun S (Fin d)) (Fin n)
        (s ⊗ₜ[R] φ)).val =
      tensorPowerEndBaseChange R S d n (s ⊗ₜ[R] φ.val) := by
  apply (LinearMap.toMatrix (tensorPowerBasis S d n) (tensorPowerBasis S d n)).injective
  rw [toMatrix_tensorPowerEndBaseChange_tmul]
  ext I J
  simp [LinearMap.toMatrix_apply, tensorPowerBasis_def]

end TauCeti
