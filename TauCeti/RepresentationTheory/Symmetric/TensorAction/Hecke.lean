/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# The tensor-place centralizer as a permutation Hecke algebra

The word basis identifies tensor space with the permutation module on words. Under this
identification the centralizer of place permutations is the permutation Hecke algebra: an
invariant matrix on pairs of words acts with its first word as output and its second as input.
The forward and inverse matrix-entry formulas make this identification usable for transporting
integral orbit matrices and changes of coefficients to tensor space.

Open the scope `TauCeti.TensorWord` to use the inverse-precomposition action on words. The
action is scoped because functions also carry pointwise actions in other contexts. The Hecke
comparison uses the standard `FiniteStabilizerOrbits` algebra instance; on this finite word set
its witness is `⟨fun _ _ ↦ Set.toFinite _⟩`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, for permutation Hecke algebras.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace TensorWord

/-- Place permutations act on words by inverse precomposition. -/
scoped instance mulAction (n d : ℕ) : MulAction (Equiv.Perm (Fin d)) (Fin d → Fin n) where
  smul σ I := I ∘ σ.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The letter at a given place of a permuted word. -/
@[simp]
theorem smul_apply {n d : ℕ} (σ : Equiv.Perm (Fin d)) (I : Fin d → Fin n) (t : Fin d) :
    (σ • I) t = I (σ.symm t) := (rfl)

end TensorWord

open scoped TensorWord

variable (R : Type*) (n d : ℕ)

section Semiring

variable [CommSemiring R]

private noncomputable def wordLinearEquiv :
    MonoidAlgebra R (Fin d → Fin n) ≃ₗ[R] (⨂[R] _ : Fin d, Fin n → R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (tensorPowerBasis R n d).repr.symm

private theorem wordLinearEquiv_single (I : Fin d → Fin n) (r : R) :
    wordLinearEquiv R n d (MonoidAlgebra.single I r) = r • tensorPowerBasis R n d I := by
  simp [wordLinearEquiv]

/-- Tensor space is the permutation representation on its words. -/
noncomputable def tensorPowerPermutationEquiv :
    (Representation.ofMulAction R (Equiv.Perm (Fin d)) (Fin d → Fin n)).Equiv
      (permTensorAction R n d) :=
  .mk (wordLinearEquiv R n d) fun σ ↦ by
    apply MonoidAlgebra.lhom_ext'
    intro I
    apply LinearMap.ext_ring
    simp [wordLinearEquiv_single, Function.comp_def]

/-- A word in the permutation module goes to its tensor basis vector, with its coefficient. -/
@[simp]
theorem tensorPowerPermutationEquiv_single (I : Fin d → Fin n) (r : R) :
    tensorPowerPermutationEquiv R n d (MonoidAlgebra.single I r) =
      r • tensorPowerBasis R n d I :=
  wordLinearEquiv_single R n d I r

/-- The inverse word comparison reads the tensor-basis coordinates. -/
@[simp]
theorem coeff_tensorPowerPermutationEquiv_symm (v : ⨂[R] _ : Fin d, Fin n → R)
    (I : Fin d → Fin n) :
    ((tensorPowerPermutationEquiv R n d).symm v).coeff I =
      (tensorPowerBasis R n d).repr v I := (rfl)

/-- The forward word comparison has precisely the permutation-module coefficients. -/
@[simp]
theorem repr_tensorPowerPermutationEquiv (v : MonoidAlgebra R (Fin d → Fin n))
    (I : Fin d → Fin n) :
    (tensorPowerBasis R n d).repr (tensorPowerPermutationEquiv R n d v) I = v.coeff I := by
  rw [← coeff_tensorPowerPermutationEquiv_symm]
  simp

end Semiring

variable [CommRing R]
  [FiniteStabilizerOrbits (Equiv.Perm (Fin d)) (Fin d → Fin n)]

/-- The permutation Hecke algebra on tensor words is the full place-action centralizer.
The comparison sends an invariant matrix to the operator with exactly those word entries. -/
noncomputable def tensorCentralizerHeckeEquiv :
    permutationHeckeModule (Equiv.Perm (Fin d)) (Fin d → Fin n) R ≃ₐ[R]
      Subalgebra.centralizer R
        ((permTensorActionAlgHom R n d).range : Set (Module.End R
          (⨂[R] _ : Fin d, Fin n → R))) := by
  refine (PermutationHecke.toIntertwiningMapAlgEquiv _ _ _).trans
    ((Representation.intertwiningMapEquivCentralizer _).trans
      ((tensorPowerPermutationEquiv R n d).centralizerAlgEquiv.trans
        (Subalgebra.equivOfEq _ _ ?_)))
  rw [AlgHom.coe_range, permTensorActionAlgHom_def]

-- Keep this as an explicit rewrite: the tensor-basis simp rule expands the input word first.
/-- The Hecke comparison preserves output-input matrix entries in the word basis. -/
theorem tensorCentralizerHeckeEquiv_apply (h :
    permutationHeckeModule (Equiv.Perm (Fin d)) (Fin d → Fin n) R)
    (I J : Fin d → Fin n) :
    (tensorPowerBasis R n d).repr
        ((tensorCentralizerHeckeEquiv R n d h).val (tensorPowerBasis R n d J)) I =
      (h : (Fin d → Fin n) × (Fin d → Fin n) → R) (I, J) := by
  have hj : (tensorPowerPermutationEquiv R n d).toLinearEquiv.symm
      (tensorPowerBasis R n d J) = MonoidAlgebra.single J 1 := by
    apply (tensorPowerPermutationEquiv R n d).toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensorPowerPermutationEquiv_single R n d J 1).trans (one_smul R _)).symm
  simp only [tensorCentralizerHeckeEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    Representation.Equiv.centralizerAlgEquiv_apply,
    Representation.intertwiningMapEquivCentralizer_apply,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hj]
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.Equiv.coe_toIntertwiningMap, repr_tensorPowerPermutationEquiv,
    PermutationHecke.toIntertwiningMapAlgEquiv_apply,
    PermutationHecke.coeff_toIntertwiningMap_apply, MonoidAlgebra.coeff_single,
    PermutationHecke.toEnd_single, one_mul]

/-- The inverse Hecke comparison reads the output-input entries of a commuting operator. -/
@[simp]
theorem tensorCentralizerHeckeEquiv_symm_apply (f :
    Subalgebra.centralizer R
      ((permTensorActionAlgHom R n d).range : Set (Module.End R
        (⨂[R] _ : Fin d, Fin n → R)))) (I J : Fin d → Fin n) :
    ((tensorCentralizerHeckeEquiv R n d).symm f :
        (Fin d → Fin n) × (Fin d → Fin n) → R) (I, J) =
      (tensorPowerBasis R n d).repr (f.val (tensorPowerBasis R n d J)) I := by
  rw [← tensorCentralizerHeckeEquiv_apply, AlgEquiv.apply_symm_apply]

end TauCeti
