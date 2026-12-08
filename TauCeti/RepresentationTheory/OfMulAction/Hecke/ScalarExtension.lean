/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Hecke.OrbitBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of permutation Hecke algebras

For a group acting with finitely many orbits and finite stabilizer orbits, the permutation
Hecke algebra commutes with arbitrary extension of the coefficient ring. The comparison sends
`b ⊗ h` to the matrix with entries `b * algebraMap A B (h (x, y))`. In particular, permutation
centralizers on finite free permutation modules commute with non-flat coefficient extensions.

The integral orbit-indicator basis makes the comparison invertible without averaging over the
group. The group and its permutation set may be infinite.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section
noncomputable section

open MulAction TensorProduct

namespace TauCeti.PermutationHecke

variable (G S A B : Type*) [Group G] [MulAction G S] [CommRing A] [CommRing B] [Algebra A B]

private def scalarExtensionLinearEquiv :
    B ⊗[A] permutationHeckeModule G S A ≃ₗ[B] permutationHeckeModule G S B :=
  ((orbitBasis G S A).baseChange B).equiv (orbitBasis G S B) (Equiv.refl _)

private theorem scalarExtensionLinearEquiv_tmul (b : B) (h : permutationHeckeModule G S A) :
    scalarExtensionLinearEquiv G S A B (b ⊗ₜ h) = b • map (algebraMap A B) h := by
  apply (orbitBasis G S B).repr.injective
  ext q
  induction q using Quotient.inductionOn with | h p => ?_
  simp [scalarExtensionLinearEquiv, Module.Basis.equiv, Algebra.smul_def, mul_comm]

variable [FiniteStabilizerOrbits G S] [Finite (orbitRel.Quotient G S)]

/-- Permutation Hecke algebras commute with arbitrary extension of the coefficient ring.
The comparison extends each matrix entry along `A → B`. -/
def scalarExtensionAlgEquiv :
    B ⊗[A] permutationHeckeModule G S A ≃ₐ[B] permutationHeckeModule G S B :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (scalarExtensionLinearEquiv G S A B)
    (fun b c h k ↦ by
      simp only [scalarExtensionLinearEquiv_tmul, map_mul]
      exact (smul_mul_smul_comm b _ c _).symm)
    (by simp [scalarExtensionLinearEquiv_tmul])

variable {G S A B}

/-- On a pure tensor, scalar extension is coefficient change followed by scalar multiplication. -/
@[simp]
theorem scalarExtensionAlgEquiv_tmul (b : B) (h : permutationHeckeModule G S A) :
    scalarExtensionAlgEquiv G S A B (b ⊗ₜ h) = b • map (algebraMap A B) h :=
  scalarExtensionLinearEquiv_tmul G S A B b h

/-- The inverse comparison sends an orbit indicator to its scalar-extended integral indicator. -/
@[simp]
theorem scalarExtensionAlgEquiv_symm_orbitBasis (q : orbitRel.Quotient G (S × S)) :
    (scalarExtensionAlgEquiv G S A B).symm (orbitBasis G S B q) =
      1 ⊗ₜ[A] orbitBasis G S A q := by
  apply (scalarExtensionAlgEquiv G S A B).injective
  simp

variable (G S A B)

/-- The equivariant endomorphism algebra of a permutation module commutes with arbitrary
coefficient extension, whenever the action has finitely many orbits and finite stabilizer orbits.
No flatness assumption on the coefficient extension is needed. -/
def intertwiningScalarExtensionAlgEquiv :
    B ⊗[A] (Representation.ofMulAction A G S).IntertwiningMap
        (Representation.ofMulAction A G S) ≃ₐ[B]
      (Representation.ofMulAction B G S).IntertwiningMap (Representation.ofMulAction B G S) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
    (toIntertwiningMapAlgEquiv G S A).symm).trans
      ((scalarExtensionAlgEquiv G S A B).trans (toIntertwiningMapAlgEquiv G S B))

variable {G S A B}

/-- The equivariant endomorphism comparison extends every matrix coefficient, with the first
index being the output and the second index the input. -/
@[simp]
theorem intertwiningScalarExtensionAlgEquiv_tmul_coeff (b : B)
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S))
    (x y : S) :
    (intertwiningScalarExtensionAlgEquiv G S A B (b ⊗ₜ f)
        (MonoidAlgebra.single y 1)).coeff x =
      b * algebraMap A B ((f (MonoidAlgebra.single y 1)).coeff x) := by
  simp [intertwiningScalarExtensionAlgEquiv, coeff_toIntertwiningMap_apply, toEnd_single]

end TauCeti.PermutationHecke
