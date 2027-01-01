/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.GKModule
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Basic
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Basic

/-!
# Compact weights of the `(𝔤𝔩₂(ℂ), O(2))`-module of a rational representation

A rational representation `ρ` of `GL₂(ℂ)` has compact weight spaces `TauCeti.compactWeightSpace ρ ℓ`,
on which the rotation `r_θ ∈ GL₂(ℂ)` acts by `e^{iℓθ}`, and so has its `(𝔤𝔩₂(ℂ), O(2))`-module
`TauCeti.IsRationalRep.gkModule hρ s`, where `r_θ` is taken in `O(2)`. Since `O(2)` acts on the
latter through `ρ`, the two agree, for every `s`. In the same way the reflection `A = diag(1, -1)`
of `O(2)` is conjugate by the Cayley matrix to the permutation matrix `[[0, 1], [1, 0]]`.

## Main results

* `TauCeti.toUnits_orthogonalComplexMatrix_orthogonalRotation`: the rotation `r_θ ∈ O(2)`, as an
  element of `GL₂(ℂ)`, is `TauCeti.gl2Rotation θ`.
* `TauCeti.toUnits_orthogonalComplexMatrix_orthogonalDiagonalReflection_mul_gl2Cayley`:
  `A C = C [[0, 1], [1, 0]]` for the Cayley matrix `C`.
* `TauCeti.IsRationalRep.compactWeightSpace_gkModule`: the compact weight spaces of `ρ` and of its
  `(𝔤𝔩₂(ℂ), O(2))`-module agree.
-/

public section

open Complex Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- The rotation `r_θ` of `O(2)`, as an element of `GL₂(ℂ)`, is `TauCeti.gl2Rotation θ`. -/
@[simp]
theorem toUnits_orthogonalComplexMatrix_orthogonalRotation (θ : ℝ) :
    Unitary.toUnits (orthogonalComplexMatrix (orthogonalRotation θ)) = gl2Rotation θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_orthogonalRotation]

/-- **The Cayley matrix conjugates the reflection `A = diag(1, -1)` to a permutation matrix**:
`A C = C [[0, 1], [1, 0]]`, since `A` exchanges the columns `(1, i)` and `(1, -i)` of `C`. -/
theorem toUnits_orthogonalComplexMatrix_orthogonalDiagonalReflection_mul_gl2Cayley :
    Unitary.toUnits (orthogonalComplexMatrix (orthogonalDiagonalReflection ℝ (1 : Fin 2))) *
      gl2Cayley = gl2Cayley * permutationGL (Equiv.swap 0 1) := by
  ext i j
  rw [coe_mul_permutationGL_apply, Units.val_mul, Unitary.val_toUnits_apply,
    orthogonalComplexMatrix_orthogonalDiagonalReflection, coe_gl2Cayley,
    compactCartanReflection_def, compactCayley_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL (Fin 2) ℂ) W}

/-- **The compact weight spaces of a rational representation `ρ` of `GL₂(ℂ)` are those of its
`(𝔤𝔩₂(ℂ), O(2))`-module**, for every twist `s`. -/
theorem IsRationalRep.compactWeightSpace_gkModule (hρ : IsRationalRep ρ) (s : ℂ) (ℓ : ℤ) :
    (hρ.gkModule s).compactWeightSpace ℓ =
      (compactWeightSpace ρ ℓ).comap (hρ.gkSpaceEquiv s).toLinearMap := by
  ext v
  rw [GKModule.mem_compactWeightSpace_iff_forall_orthogonalRotation, Submodule.mem_comap,
    mem_compactWeightSpace_iff]
  refine forall_congr' fun θ ↦ ?_
  rw [← (hρ.gkSpaceEquiv s).injective.eq_iff, gkSpaceEquiv_gkModule_ρ_apply, map_smul,
    toUnits_orthogonalComplexMatrix_orthogonalRotation, LinearEquiv.coe_toLinearMap]

end TauCeti
