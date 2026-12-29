/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Volume
public import TauCeti.RepresentationTheory.SU2.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary

/-!
# Defining representations of subgroups of `SU(2)`

`Subgroup.su2DefiningRepresentation` restricts `TauCeti.stdSLRep` along the inclusion through
`Matrix.specialUnitaryGroup.toSL`. The action is matrix-vector multiplication
(`Subgroup.su2DefiningRepresentation_apply_apply`), is faithful
(`Subgroup.su2DefiningRepresentation_injective`), preserves the determinant form
(`Subgroup.detRowAlternating_compLinearMap_su2DefiningRepresentation`), and has determinant one
(`Subgroup.det_su2DefiningRepresentation`).
-/

public section

namespace Subgroup

open TauCeti TauCeti.SU2
open scoped Matrix

/-- The defining action of a subgroup `H` of `SU(2)` on `Fin 2 → ℂ`, obtained by restricting
`TauCeti.stdSLRep` along `Matrix.specialUnitaryGroup.toSL` and the subgroup inclusion. -/
noncomputable def su2DefiningRepresentation (H : Subgroup SU2) : Representation ℂ H (Fin 2 → ℂ) :=
  (stdSLRep ℂ 2).comp (Matrix.specialUnitaryGroup.toSL.comp H.subtype)

/-- A subgroup element acts in `su2DefiningRepresentation` by multiplying the vector by its
underlying matrix. -/
@[simp]
theorem su2DefiningRepresentation_apply_apply {H : Subgroup SU2} (g : H) (v : Fin 2 → ℂ) :
    H.su2DefiningRepresentation g v = ((g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by
  rw [su2DefiningRepresentation]
  simp only [MonoidHom.comp_apply, stdSLRep_apply_apply,
    Matrix.specialUnitaryGroup.coe_toSL, Subgroup.subtype_apply]

/-- The defining action of a subgroup of `SU(2)` is faithful: distinct subgroup elements
act by distinct linear maps. -/
theorem su2DefiningRepresentation_injective (H : Subgroup SU2) :
    Function.Injective H.su2DefiningRepresentation :=
  (stdSLRep_injective ℂ 2).comp
    (Matrix.specialUnitaryGroup.toSL_injective.comp Subtype.val_injective)

/-- The defining action of a subgroup of `SU(2)` preserves `Matrix.detRowAlternating`, as it
factors through the standard action of `SL₂(ℂ)`. -/
@[simp]
theorem detRowAlternating_compLinearMap_su2DefiningRepresentation {H : Subgroup SU2} (g : H) :
    Matrix.detRowAlternating.compLinearMap (H.su2DefiningRepresentation g) =
      Matrix.detRowAlternating := by
  rw [su2DefiningRepresentation, detRowAlternating_compLinearMap_stdSLRep_comp]

/-- **The defining representation of a subgroup of `SU(2)` has determinant one.** -/
@[simp]
theorem det_su2DefiningRepresentation {H : Subgroup SU2} (g : H) :
    LinearMap.det (H.su2DefiningRepresentation g) = 1 := by
  have h : H.su2DefiningRepresentation g =
      Matrix.mulVecLin ((g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
    LinearMap.ext fun v ↦ by rw [su2DefiningRepresentation_apply_apply, Matrix.mulVecLin_apply]
  rw [h, Matrix.det_mulVecLin]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp (g : SU2).property).2

end Subgroup
