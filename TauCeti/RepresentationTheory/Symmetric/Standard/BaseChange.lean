/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Scalar extension of the standard representation of the symmetric group

For a commutative algebra `S` over a commutative ring `R` and any type `α`, the scalar extension to
`S` of the standard representation of `Equiv.Perm α` over `R` is the standard representation over
`S`. This is `TauCeti.baseChangeAugmentationEquiv` for the permutation action of `Equiv.Perm α`,
stated for `TauCeti.standardRepresentation`.

## Main definitions

* `TauCeti.baseChangeStandardRepresentationEquiv`: the equivalence, with its values on pure tensors
  in `TauCeti.baseChangeStandardRepresentationEquiv_tmul` and those of its inverse in
  `TauCeti.baseChangeStandardRepresentationEquiv_symm_augmentationScalarMap`.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (α : Type*)

/-- **The scalar extension of the standard representation over `R` is the standard representation
over `S`**, by extending the coefficients of a sum-zero vector. -/
def baseChangeStandardRepresentationEquiv :
    (Representation.baseChange S (standardRepresentation R α)).Equiv
      (standardRepresentation S α) :=
  .mk (baseChangeAugmentationEquiv R S (Equiv.Perm α) α).toLinearEquiv fun g ↦ by
    simpa only [toRepresentation_augmentationSubrepresentation] using
      (baseChangeAugmentationEquiv R S (Equiv.Perm α) α).isIntertwining' g

/-- The equivalence `TauCeti.baseChangeStandardRepresentationEquiv` extends coefficients and
multiplies by the scalar. -/
@[simp]
theorem baseChangeStandardRepresentationEquiv_tmul (a : S)
    (v : (augmentationSubrepresentation R (Equiv.Perm α) α).toSubmodule) :
    baseChangeStandardRepresentationEquiv R S α (a ⊗ₜ[R] v) =
      a • augmentationScalarMap R S (Equiv.Perm α) α v :=
  baseChangeAugmentationEquiv_tmul R S (Equiv.Perm α) α a v

/-- The inverse of `TauCeti.baseChangeStandardRepresentationEquiv` on the vectors with coefficients
extended from `R`, which span its source over `S`. -/
@[simp]
theorem baseChangeStandardRepresentationEquiv_symm_augmentationScalarMap
    (v : (augmentationSubrepresentation R (Equiv.Perm α) α).toSubmodule) :
    (baseChangeStandardRepresentationEquiv R S α).symm
      (augmentationScalarMap R S (Equiv.Perm α) α v) = 1 ⊗ₜ[R] v :=
  baseChangeAugmentationEquiv_symm_augmentationScalarMap R S (Equiv.Perm α) α v

end TauCeti
