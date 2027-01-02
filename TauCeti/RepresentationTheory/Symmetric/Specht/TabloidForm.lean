/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

/-!
# The tabloid form on a Specht module

The symmetric group permutes the orthonormal tabloid basis of the Young permutation module
`M^μ`. Restricting `TauCeti.tabloidForm` to `S^μ` gives the symmetric invariant form
`B = TauCeti.spechtModuleForm μ`. Its radical `Nat.Partition.spechtFormRadical` is the kernel
of `v ↦ B(v, ·)`, viewed as a subrepresentation using
`TauCeti.Representation.IsInvariantForm.kerSubrepresentation`. Symmetry lets us apply
`TauCeti.Representation.IsInvariantForm.nondegenerate_iff_kerSubrepresentation_eq_bot`:
this kernel vanishes exactly when the form is nondegenerate. Over an ordered commutative ring
this follows from positive definiteness, without asserting that the form is a perfect pairing.

`Specht.SelfDual` uses this criterion to identify the Specht module with its dual over a field.
`Specht.FormRadical` identifies the radical inside `M^μ` and studies the quotient by it.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
-/

public section

variable {n : ℕ} {R : Type*} [CommRing R]

namespace TauCeti

open _root_.LinearMap (BilinForm)

/-- The **form on the Specht module** `S^μ`: the restriction of the tabloid form of `M^μ` to the
span of the polytabloids. -/
noncomputable def spechtModuleForm (μ : n.Partition) : BilinForm R (spechtModule (R := R) μ) :=
  (tabloidForm (shapePartition (YoungDiagram.ofPartition μ))).restrict
    (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toSubmodule

/-- The form on the Specht module is the tabloid form of the ambient Young permutation module. -/
@[simp]
theorem spechtModuleForm_apply (μ : n.Partition) (v w : spechtModule (R := R) μ) :
    spechtModuleForm μ v w =
      tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition μ))
        (v : MonoidAlgebra R _) (w : MonoidAlgebra R _) := (rfl)

/-- The form on the Specht module is symmetric. -/
theorem isSymm_spechtModuleForm (μ : n.Partition) : (spechtModuleForm (R := R) μ).IsSymm :=
  permutationForm_isSymm.restrict _

/-- **The form on the Specht module is invariant** under the symmetric group, because the
symmetric group permutes the tabloids. -/
theorem isInvariantForm_spechtModuleForm (μ : n.Partition) :
    Representation.IsInvariantForm (spechtModule (R := R) μ).ρ (spechtModuleForm μ) :=
  ((Representation.isInvariantForm_iff.mpr fun σ v w => tabloidForm_invariant _ σ v w).restrict
    _).comp _

/-- **Over an ordered commutative ring the form on the Specht module is nondegenerate**, since the
tabloid form is positive definite. -/
theorem nondegenerate_spechtModuleForm [LinearOrder R] [IsStrictOrderedRing R] (μ : n.Partition) :
    (spechtModuleForm (R := R) μ).Nondegenerate :=
  permutationForm_restrict_nondegenerate _

end TauCeti

namespace Nat.Partition

open TauCeti

/-- **The form radical** of `S^μ`: the subrepresentation of vectors orthogonal to all of `S^μ`. -/
noncomputable def spechtFormRadical (μ : n.Partition) :
    Subrepresentation (spechtModule (R := R) μ).ρ :=
  (isInvariantForm_spechtModuleForm μ).kerSubrepresentation

/-- The form radical is the kernel of the intertwiner given by the restricted tabloid form. -/
theorem spechtFormRadical_def (μ : n.Partition) :
    μ.spechtFormRadical (R := R) =
      (isInvariantForm_spechtModuleForm (R := R) μ).kerSubrepresentation := (rfl)

/-- The form radical carries the kernel of the form on the Specht module. -/
@[simp]
theorem toSubmodule_spechtFormRadical (μ : n.Partition) :
    (μ.spechtFormRadical (R := R)).toSubmodule = LinearMap.ker (spechtModuleForm (R := R) μ) :=
  TauCeti.Representation.IsInvariantForm.toSubmodule_kerSubrepresentation _

/-- A vector of `S^μ` lies in the form radical exactly when it is orthogonal to every vector of
`S^μ`. -/
@[simp]
theorem mem_spechtFormRadical_iff {μ : n.Partition} {v : spechtModule (R := R) μ} :
    v ∈ μ.spechtFormRadical ↔ ∀ w : spechtModule (R := R) μ, spechtModuleForm μ v w = 0 :=
  (TauCeti.Representation.IsInvariantForm.mem_kerSubrepresentation _).trans LinearMap.ext_iff

/-- The form radical is all of `S^μ` exactly when the form on `S^μ` is zero. -/
@[simp]
theorem spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero {μ : n.Partition} :
    μ.spechtFormRadical (R := R) = ⊤ ↔ spechtModuleForm (R := R) μ = 0 := by
  rw [spechtFormRadical_def]
  exact (isInvariantForm_spechtModuleForm μ).kerSubrepresentation_eq_top_iff

/-- The symmetric form on the Specht module is nondegenerate exactly when its radical is zero. -/
theorem nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot (μ : n.Partition) :
    (spechtModuleForm (R := R) μ).Nondegenerate ↔ μ.spechtFormRadical (R := R) = ⊥ := by
  rw [spechtFormRadical_def]
  exact (isInvariantForm_spechtModuleForm μ).nondegenerate_iff_kerSubrepresentation_eq_bot
    (isSymm_spechtModuleForm μ).isRefl

/-- Over a linearly and strictly ordered commutative ring, such as `ℤ` or `ℚ`, the form radical is
zero. -/
@[simp]
theorem spechtFormRadical_eq_bot [LinearOrder R] [IsStrictOrderedRing R] (μ : n.Partition) :
    μ.spechtFormRadical (R := R) = ⊥ :=
  μ.nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot.mp
    (nondegenerate_spechtModuleForm μ)

end Nat.Partition
