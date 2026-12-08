/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Hecke.OrbitBasis
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Scalar extension of permutation Hecke algebras

For a group acting with finitely many orbits and finite stabilizer orbits, the permutation
Hecke algebra commutes with arbitrary extension of the coefficient semiring. The comparison sends
`b ⊗ h` to the matrix with entries `b * algebraMap A B (h (x, y))`. In particular, permutation
centralizers on finite free permutation modules commute with non-flat coefficient extensions.

The integral orbit-indicator basis makes the comparison invertible without averaging over the
group. The group and its permutation set may be infinite.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3, equation (2),
  for the tensor-word centralizer over arbitrary commutative rings.
-/

public section
noncomputable section

open MulAction TensorProduct

namespace TauCeti.PermutationHecke

variable (G S A B : Type*) [Group G] [MulAction G S] [CommSemiring A] [CommSemiring B] [Algebra A B]

private def baseChangeLinearEquiv :
    B ⊗[A] permutationHeckeModule G S A ≃ₗ[B] permutationHeckeModule G S B :=
  ((orbitBasis G S A).baseChange B).equiv (orbitBasis G S B) (Equiv.refl _)

private theorem baseChangeLinearEquiv_tmul (b : B) (h : permutationHeckeModule G S A) :
    baseChangeLinearEquiv G S A B (b ⊗ₜ h) = b • map (algebraMap A B) h := by
  apply (orbitBasis G S B).repr.injective
  ext q
  induction q using Quotient.inductionOn with | h p => ?_
  simp [baseChangeLinearEquiv, Module.Basis.equiv, Algebra.smul_def, mul_comm]

variable [FiniteStabilizerOrbits G S] [Finite (orbitRel.Quotient G S)]

/-- Permutation Hecke algebras commute with arbitrary extension of the coefficient semiring.
The comparison extends each matrix entry along `A → B`. -/
def baseChangeAlgEquiv :
    B ⊗[A] permutationHeckeModule G S A ≃ₐ[B] permutationHeckeModule G S B :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (baseChangeLinearEquiv G S A B)
    (fun b c h k ↦ by
      simp only [baseChangeLinearEquiv_tmul, map_mul]
      exact (smul_mul_smul_comm b _ c _).symm)
    (by simp [baseChangeLinearEquiv_tmul])

variable {G S A B}

/-- On a pure tensor, scalar extension is coefficient change followed by scalar multiplication. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (b : B) (h : permutationHeckeModule G S A) :
    baseChangeAlgEquiv G S A B (b ⊗ₜ h) = b • map (algebraMap A B) h := by
  simpa only [baseChangeAlgEquiv,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply] using
      baseChangeLinearEquiv_tmul G S A B b h

/-- The inverse comparison sends a coefficient-extended kernel to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_map (h : permutationHeckeModule G S A) :
    (baseChangeAlgEquiv G S A B).symm (map (algebraMap A B) h) = 1 ⊗ₜ[A] h := by
  apply (baseChangeAlgEquiv G S A B).injective
  simp

/-- The inverse comparison sends an orbit indicator to its scalar-extended integral indicator. -/
@[simp]
theorem baseChangeAlgEquiv_symm_orbitBasis (q : orbitRel.Quotient G (S × S)) :
    (baseChangeAlgEquiv G S A B).symm (orbitBasis G S B q) =
      1 ⊗ₜ[A] orbitBasis G S A q := by
  apply (baseChangeAlgEquiv G S A B).injective
  simp

variable (G S A B)

/-- The equivariant endomorphism algebra of a permutation module commutes with arbitrary
coefficient extension, whenever the action has finitely many orbits and finite stabilizer orbits.
No flatness assumption on the coefficient extension is needed. -/
def intertwiningMapBaseChangeAlgEquiv :
    B ⊗[A] (Representation.ofMulAction A G S).IntertwiningMap
        (Representation.ofMulAction A G S) ≃ₐ[B]
      (Representation.ofMulAction B G S).IntertwiningMap (Representation.ofMulAction B G S) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
    (toIntertwiningMapAlgEquiv G S A).symm).trans
      ((baseChangeAlgEquiv G S A B).trans (toIntertwiningMapAlgEquiv G S B))

variable {G S A B}

/-- The endomorphism and Hecke scalar-extension comparisons form a commuting square. -/
theorem intertwiningMapBaseChangeAlgEquiv_comp :
    (intertwiningMapBaseChangeAlgEquiv G S A B).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id B B)
          (toIntertwiningMapAlgEquiv G S A).toAlgHom) =
      (toIntertwiningMapAlgEquiv G S B).toAlgHom.comp
        (baseChangeAlgEquiv G S A B).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z with
  | tmul b h =>
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, intertwiningMapBaseChangeAlgEquiv,
      AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
      AlgEquiv.symm_apply_apply]
  | add z w hz hw => simp_all

/-- On pure tensors of Hecke operators, the centralizer comparison extends the kernel entries. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquiv_tmul_toIntertwiningMap (b : B)
    (h : permutationHeckeModule G S A) :
    intertwiningMapBaseChangeAlgEquiv G S A B (b ⊗ₜ toIntertwiningMap G S A h) =
      toIntertwiningMap G S B (b • map (algebraMap A B) h) := by
  simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, toIntertwiningMapAlgEquiv_apply, baseChangeAlgEquiv_tmul] using
    DFunLike.congr_fun (intertwiningMapBaseChangeAlgEquiv_comp (G := G) (S := S)
      (A := A) (B := B)) (b ⊗ₜ[A] h)

/-- The inverse comparison sends a centralizer orbit matrix to its integral pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquiv_symm_orbitBasis
    (q : orbitRel.Quotient G (S × S)) :
    (intertwiningMapBaseChangeAlgEquiv G S A B).symm
        (toIntertwiningMap G S B (orbitBasis G S B q)) =
      1 ⊗ₜ[A] toIntertwiningMap G S A (orbitBasis G S A q) := by
  apply (intertwiningMapBaseChangeAlgEquiv G S A B).injective
  rw [AlgEquiv.apply_symm_apply, intertwiningMapBaseChangeAlgEquiv_tmul_toIntertwiningMap,
    one_smul, map_orbitBasis]

/-- The equivariant endomorphism comparison extends every matrix coefficient, with the first
index being the output and the second index the input. -/
@[simp]
theorem coeff_intertwiningMapBaseChangeAlgEquiv_tmul_apply_single (b : B)
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S))
    (x y : S) :
    (intertwiningMapBaseChangeAlgEquiv G S A B (b ⊗ₜ f)
        (MonoidAlgebra.single y 1)).coeff x =
      b * algebraMap A B ((f (MonoidAlgebra.single y 1)).coeff x) := by
  obtain ⟨h, rfl⟩ := (toIntertwiningMapAlgEquiv G S A).surjective f
  rw [toIntertwiningMapAlgEquiv_apply, intertwiningMapBaseChangeAlgEquiv_tmul_toIntertwiningMap]
  simp

/-- On a pure tensor, the centralizer comparison is ordinary base change conjugated by the
canonical identification of the scalar-extended permutation representation. -/
theorem intertwiningMapBaseChangeAlgEquiv_tmul (b : B)
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S)) :
    intertwiningMapBaseChangeAlgEquiv G S A B (b ⊗ₜ f) =
      b • (baseChangeOfMulActionEquiv A B G S).toIntertwiningMap.comp
        ((f.baseChange B).comp (baseChangeOfMulActionEquiv A B G S).symm.toIntertwiningMap) := by
  apply (toIntertwiningMapAlgEquiv G S B).symm.injective
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  simp [toIntertwiningMapAlgEquiv_symm_apply,
    coeff_intertwiningMapBaseChangeAlgEquiv_tmul_apply_single,
    baseChangeOfMulActionEquiv_symm_single,
    coeff_baseChangeOfMulActionEquiv_one_tmul]

/-- The inverse centralizer comparison sends a conjugated base change to its tensor with one. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquiv_symm_baseChange
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S)) :
    (intertwiningMapBaseChangeAlgEquiv G S A B).symm
        ((baseChangeOfMulActionEquiv A B G S).toIntertwiningMap.comp
          ((f.baseChange B).comp (baseChangeOfMulActionEquiv A B G S).symm.toIntertwiningMap)) =
      1 ⊗ₜ[A] f := by
  apply (intertwiningMapBaseChangeAlgEquiv G S A B).injective
  simp [intertwiningMapBaseChangeAlgEquiv_tmul]

end TauCeti.PermutationHecke
