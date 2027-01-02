/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The inclusion of the special linear group as a continuous homomorphism

The inclusion `SL n R → GL n R` over a topological commutative ring, as a continuous homomorphism.
It identifies the topological groups `H ∩ SL n R` and `H` for every subgroup `H` of `GL n R` whose
elements have determinant one, such as a group of unitriangular matrices.

## Main definitions

* `Matrix.SpecialLinearGroup.toGLContinuousMonoidHom`: the inclusion as a continuous homomorphism.
* `Matrix.SpecialLinearGroup.comapToGLEquiv`: a subgroup of `GL n R` whose elements have determinant
  one is isomorphic to its preimage in `SL n R`, as a topological group.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- The inclusion of `SL(n, R)` into the general linear group, as a continuous homomorphism. -/
def toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R :=
  ⟨toGL, continuous_toGL⟩

/-- The continuous inclusion into the general linear group is `SpecialLinearGroup.toGL`. -/
@[simp]
theorem coe_toGLContinuousMonoidHom :
    ⇑(toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R) = toGL :=
  (rfl)

/-- The homomorphism underlying the continuous inclusion into the general linear group is
`SpecialLinearGroup.toGL`. -/
@[simp]
theorem toMonoidHom_toGLContinuousMonoidHom :
    ((toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R) :
      SpecialLinearGroup n R →* GL n R) = toGL :=
  (rfl)

/-- A subgroup of `GL n R` whose elements have determinant one is isomorphic to its preimage in
`SL n R`, as a topological group. -/
noncomputable def comapToGLEquiv (H : Subgroup (GL n R))
    (hH : H ≤ (GeneralLinearGroup.det : GL n R →* Rˣ).ker) : H.comap toGL ≃ₜ* H :=
  have h_bij : Function.Bijective (toGL.subgroupComap H) := by
    refine ⟨fun _ _ h ↦ Subtype.ext <| toGL_injective <| congrArg Subtype.val h, fun u ↦ ?_⟩
    obtain ⟨g, hg⟩ := range_toGL_eq_ker_det.ge (hH u.property)
    exact ⟨⟨g, Subgroup.mem_comap.2 (hg ▸ u.property)⟩, Subtype.ext hg⟩
  have h_ind : Topology.IsInducing (toGL.subgroupComap H) :=
    Topology.IsInducing.subtypeVal.of_comp_iff.1 (isInducing_toGL.comp .subtypeVal)
  { MulEquiv.ofBijective (toGL.subgroupComap H) h_bij with
    continuous_toFun := h_ind.continuous
    continuous_invFun :=
      ((Equiv.ofBijective _ h_bij).toHomeomorphOfIsInducing h_ind).symm.continuous }

variable {H : Subgroup (GL n R)} (hH : H ≤ (GeneralLinearGroup.det : GL n R →* Rˣ).ker)

/-- The isomorphism `comapToGLEquiv` is the inclusion `SL n R → GL n R`. -/
@[simp]
theorem coe_comapToGLEquiv_apply (g : H.comap toGL) :
    (comapToGLEquiv H hH g : GL n R) = toGL g.val :=
  (rfl)

/-- The inverse of `comapToGLEquiv` does not change the matrix. -/
@[simp]
theorem toGL_comapToGLEquiv_symm (u : H) : toGL ((comapToGLEquiv H hH).symm u).val = u := by
  rw [← coe_comapToGLEquiv_apply hH, ContinuousMulEquiv.apply_symm_apply]

end Matrix.SpecialLinearGroup
