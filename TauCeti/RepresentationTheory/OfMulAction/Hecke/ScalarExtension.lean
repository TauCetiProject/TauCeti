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
Hecke algebra commutes with arbitrary extension of the coefficient ring. The comparison sends
`b ⊗ h` to the matrix with entries `b * algebraMap A B (h (x, y))`. In particular, permutation
centralizers on finite free permutation modules commute with non-flat coefficient extensions.

The integral orbit-indicator basis makes the comparison invertible without averaging over the
group. The group and its permutation set may be infinite. In particular the algebra over `B` is
spanned over `B` by the image of the algebra over `A`
(`TauCeti.PermutationHecke.span_range_map_eq_top`).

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

variable (G S A B : Type*) [Group G] [MulAction G S] [CommRing A] [CommRing B] [Algebra A B]

private def baseChangeLinearEquiv :
    B ⊗[A] permutationHeckeModule G S A ≃ₗ[B] permutationHeckeModule G S B :=
  ((orbitBasis G S A).baseChange B).equiv (orbitBasis G S B) (Equiv.refl _)

private theorem baseChangeLinearEquiv_tmul (b : B) (h : permutationHeckeModule G S A) :
    baseChangeLinearEquiv G S A B (b ⊗ₜ h) = b • map (algebraMap A B) h := by
  apply (orbitBasis G S B).repr.injective
  ext q
  induction q using Quotient.inductionOn with | h p => ?_
  simp [baseChangeLinearEquiv, Module.Basis.equiv, Algebra.smul_def, mul_comm]

/-- **The coefficient change spans.** Every element of the permutation Hecke algebra over `B` is a
`B`-linear combination of elements coming from `A`. -/
theorem span_range_map_eq_top :
    Submodule.span B (Set.range (map (algebraMap A B) :
      permutationHeckeModule G S A → permutationHeckeModule G S B)) = ⊤ := by
  refine top_le_iff.1 ((orbitBasis G S B).span_eq ▸ Submodule.span_mono ?_)
  rintro _ ⟨q, rfl⟩
  induction q using Quotient.inductionOn with | h p => ?_
  exact ⟨orbitBasis G S A ⟦p⟧, by simp⟩

variable [FiniteStabilizerOrbits G S] [Finite (orbitRel.Quotient G S)]

/-- Permutation Hecke algebras commute with arbitrary extension of the coefficient ring.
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

/-- The endomorphism and Hecke comparisons commute on arbitrary scalar-extended kernels. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquiv_map (z : B ⊗[A] permutationHeckeModule G S A) :
    intertwiningMapBaseChangeAlgEquiv G S A B
        (Algebra.TensorProduct.map (AlgHom.id B B)
          (toIntertwiningMapAlgEquiv G S A).toAlgHom z) =
      toIntertwiningMapAlgEquiv G S B (baseChangeAlgEquiv G S A B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b h =>
    simp only [intertwiningMapBaseChangeAlgEquiv, AlgEquiv.trans_apply,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgHom.id_apply,
      AlgEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inverse comparison sends a centralizer orbit matrix to its integral pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquiv_symm_orbitBasis
    (q : orbitRel.Quotient G (S × S)) :
    (intertwiningMapBaseChangeAlgEquiv G S A B).symm
        (toIntertwiningMap G S B (orbitBasis G S B q)) =
      1 ⊗ₜ[A] toIntertwiningMap G S A (orbitBasis G S A q) := by
  simp only [← toIntertwiningMapAlgEquiv_apply]
  apply (intertwiningMapBaseChangeAlgEquiv G S A B).injective
  simp only [AlgEquiv.apply_symm_apply, intertwiningMapBaseChangeAlgEquiv,
    AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq,
    AlgEquiv.symm_apply_apply, baseChangeAlgEquiv_tmul, map_orbitBasis, one_smul]

/-- The equivariant endomorphism comparison extends every matrix coefficient, with the first
index being the output and the second index the input. -/
@[simp]
theorem coeff_intertwiningMapBaseChangeAlgEquiv_tmul_apply_single (b : B)
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S))
    (x y : S) :
    (intertwiningMapBaseChangeAlgEquiv G S A B (b ⊗ₜ f)
        (MonoidAlgebra.single y 1)).coeff x =
      b * algebraMap A B ((f (MonoidAlgebra.single y 1)).coeff x) := by
  simp [intertwiningMapBaseChangeAlgEquiv, coeff_toIntertwiningMap_apply, toEnd_single]

/-- On a pure tensor, the centralizer comparison is ordinary base change conjugated by the
canonical identification of the scalar-extended permutation representation. -/
theorem intertwiningMapBaseChangeAlgEquiv_tmul (b : B)
    (f : (Representation.ofMulAction A G S).IntertwiningMap (Representation.ofMulAction A G S)) :
    intertwiningMapBaseChangeAlgEquiv G S A B (b ⊗ₜ f) =
      b • (baseChangeOfMulActionEquiv A B G S).toIntertwiningMap.comp
        ((f.baseChange B).comp (baseChangeOfMulActionEquiv A B G S).symm.toIntertwiningMap) := by
  refine Representation.IntertwiningMap.ext <| MonoidAlgebra.lhom_ext' fun y ↦
    LinearMap.ext_ring <| MonoidAlgebra.coeff_injective <| Finsupp.ext fun x ↦ ?_
  simp [coeff_intertwiningMapBaseChangeAlgEquiv_tmul_apply_single,
    baseChangeOfMulActionEquiv_symm_single,
    coeff_baseChangeOfMulActionEquiv_one_tmul]

end TauCeti.PermutationHecke
