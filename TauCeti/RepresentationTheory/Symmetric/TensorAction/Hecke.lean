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
action is scoped because functions also carry pointwise actions in other contexts. The
comparisons accept any finite tensor-factor index `ι` and any module basis indexed by `κ`
with finite word type `ι → κ` (in particular, any finite basis).
`FiniteStabilizerOrbits` is the finiteness typeclass required to define the Hecke algebra.
For the standard word basis, open the scope and supply its witness locally:

```lean
open scoped TauCeti.TensorWord
letI : TauCeti.FiniteStabilizerOrbits (Equiv.Perm (Fin d)) (Fin d → Fin n) :=
  ⟨fun _ _ ↦ Set.toFinite _⟩
```

For a general finite word type `ι → κ`, use the same witness with that word type and
`Equiv.Perm ι`. Specializing the basis to `Pi.basisFun R (Fin n)` recovers the standard
finite-ordinal tensor power.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, for permutation Hecke algebras.
-/

public section

open scoped TensorProduct

namespace TauCeti

open scoped TensorWord

variable (R : Type*) {M κ : Type*} (ι : Type*) [Finite ι] [CommRing R]
  [AddCommMonoid M] [Module R M] (b : Module.Basis κ R M) [Finite (ι → κ)]
  [FiniteStabilizerOrbits (Equiv.Perm ι) (ι → κ)]

/-- The permutation Hecke algebra on basis words is the full place-action centralizer.
The comparison sends an invariant matrix to the operator with exactly those word entries.
Specialize to `ι := Fin d` and `b := Pi.basisFun R (Fin n)` for `permTensorActionAlgHom R n d`. -/
noncomputable def wordHeckeEquivTensorCentralizer :
    permutationHeckeModule (Equiv.Perm ι) (ι → κ) R ≃ₐ[R]
      Subalgebra.centralizer R
        (Set.range (PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom) :=
  (PermutationHecke.toIntertwiningMapAlgEquiv _ _ _).trans
    ((Representation.intertwiningMapEquivCentralizer _).trans
      (wordPermutationEquivTensorPower R ι b).centralizerAlgEquiv)

/-- The Hecke comparison preserves output-input matrix entries in the tensor basis. -/
@[simp↓]
theorem repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct (h :
    permutationHeckeModule (Equiv.Perm ι) (ι → κ) R) (I J : ι → κ) :
    (Basis.piTensorProduct fun _ : ι => b).repr
        ((wordHeckeEquivTensorCentralizer R ι b h).val
          ((Basis.piTensorProduct fun _ : ι => b) J)) I =
      (h : (ι → κ) × (ι → κ) → R) (I, J) := by
  have hj : (wordPermutationEquivTensorPower R ι b).toLinearEquiv.symm
      ((Basis.piTensorProduct fun _ : ι => b) J) = MonoidAlgebra.single J 1 := by
    apply (wordPermutationEquivTensorPower R ι b).toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((wordPermutationEquivTensorPower_single R ι b J 1).trans (one_smul R _)).symm
  calc
    _ = ((PermutationHecke.toIntertwiningMapAlgEquiv _ _ _ h)
        (MonoidAlgebra.single J 1)).coeff I := by
      simp only [wordHeckeEquivTensorCentralizer, AlgEquiv.trans_apply,
        Representation.Equiv.val_centralizerAlgEquiv_apply,
        Representation.val_intertwiningMapEquivCentralizer_apply,
        LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hj]
      exact repr_wordPermutationEquivTensorPower R ι b _ I
    _ = _ := by
      rw [← PermutationHecke.toIntertwiningMapAlgEquiv_symm_apply,
        AlgEquiv.symm_apply_apply]

/-- The inverse Hecke comparison reads the output-input entries of a commuting operator. -/
@[simp]
theorem wordHeckeEquivTensorCentralizer_symm_apply (f :
    Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom)) (I J : ι → κ) :
    ((wordHeckeEquivTensorCentralizer R ι b).symm f : (ι → κ) × (ι → κ) → R) (I, J) =
      (Basis.piTensorProduct fun _ : ι => b).repr
        (f.val ((Basis.piTensorProduct fun _ : ι => b) J)) I := by
  rw [← repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct R ι b,
    AlgEquiv.apply_symm_apply]

end TauCeti
