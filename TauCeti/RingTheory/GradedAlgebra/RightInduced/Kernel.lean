/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Cover
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Homogeneous kernels of induced covers

Restricting the cover induced from degree `d` to degree `d + t` amounts to acting by
a suffix of degree `t`. The suffix inclusion has a left inverse, so its restriction
identifies the kernel of this action with the corresponding piece of the cover kernel
without any flatness or generation assumption.

Adapted from KoszulInducedKernel,
an unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (N : GradedModuleCat.{max u w} G.opposite.piece) (d t : ℤ)

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "W" => rightPiece G N d

/-- The right action of a homogeneous suffix on the degree-`d` component. -/
def strandAction : BalancedTensorProduct k S₀ W (G.piece t) →ₗ[S₀ᵐᵒᵖ] N where
  toFun z := (cover G N d).hom (inclusion G W t z)
  map_add' x y := by rw [map_add, map_add]
  map_smul' b z := by
    rw [inclusion_op_smul, map_smul, RingHom.id_apply, DegreeZeroRight.rightBaseModule_smul]

/-- The suffix action is the restriction of the cover along the suffix inclusion. -/
theorem strandAction_apply (z : BalancedTensorProduct k S₀ W (G.piece t)) :
    strandAction G N d t z = (cover G N d).hom (inclusion G W t z) := (rfl)

/-- Acting by a suffix of degree `t` lands in degree `d + t`. -/
@[simp↓] theorem strandAction_mem (z : BalancedTensorProduct k S₀ W (G.piece t)) :
    strandAction G N d t z ∈ N.grading.piece (d + t) := by
  rw [strandAction_apply, add_comm]
  exact GradedModuleCat.map_mem (cover G N d) (p := t + d) (by
    rw [term_piece]
    exact ⟨z, rfl⟩)

/-- Acting by a pure suffix is right multiplication. -/
@[simp] theorem strandAction_tmul (w : W) (a : G.piece t) :
    strandAction G N d t (tmul k S₀ w a) = op a.val • w.val := by
  rw [strandAction_apply, inclusion_tmul, cover_tmul]

local notation "K" => kernelObj (cover G N d)

-- The piece equivalence uses suffix degree first, while the action uses generator degree first.
private def kernelStrandEquivGround :
    ((strandAction G N d t).restrictScalars k).ker ≃ₗ[k] (K).grading.piece (d + t) := by
  let e := (pieceEquiv G W d t).trans
    (LinearEquiv.ofEq _ _ (congrArg (term G W d).grading.piece (add_comm t d)))
  let g := ((cover G N d).hom.restrictScalars k).comp
    ((term G W d).grading.piece (d + t)).subtype
  refine (LinearMap.kerEquivOfComp (f := (strandAction G N d t).restrictScalars k) (g := g)
    e (LinearEquiv.refl k N) ?_).trans
    ((term G W d).grading.kerPieceEquivKerRestrict (cover G N d).isHomogeneous (d + t)).symm
  refine LinearMap.ext fun z ↦ ?_
  simp only [e, g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_apply,
    LinearMap.restrictScalars_apply, strandAction_apply, Submodule.subtype_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, pieceEquiv_val]

private theorem kernelStrandEquivGround_val (z : ((strandAction G N d t).restrictScalars k).ker) :
    (kernelStrandEquivGround G N d t z).val.val = inclusion G W t z.val := by
  simp only [kernelStrandEquivGround, LinearEquiv.trans_apply,
    coe_kerPieceEquivKerRestrict_symm_apply, LinearMap.coe_kerEquivOfComp_apply,
    LinearEquiv.coe_ofEq_apply, pieceEquiv_val]

-- View the same carriers with their right degree-zero actions.
private def kernelStrandEquivAdd :
    (strandAction G N d t).ker ≃+ rightPiece G K (d + t) :=
  (kernelStrandEquivGround G N d t).toAddEquiv

private theorem kernelStrandEquivAdd_val (z : (strandAction G N d t).ker) :
    (kernelStrandEquivAdd G N d t z).val.val = inclusion G W t z.val :=
  kernelStrandEquivGround_val G N d t z

/-- The degree-`d + t` piece of the kernel of the cover is the kernel of the action
of suffixes of degree `t`, as a right module over degree zero. -/
def kernelStrandEquiv :
    (strandAction G N d t).ker ≃ₗ[S₀ᵐᵒᵖ] rightPiece G K (d + t) :=
  (kernelStrandEquivAdd G N d t).toLinearEquiv fun b z ↦ by
    apply Subtype.ext
    rw [Submodule.coe_smul, DegreeZeroRight.rightBaseModule_smul]
    apply Subtype.ext
    rw [Submodule.coe_smul, kernelStrandEquivAdd_val, kernelStrandEquivAdd_val,
      Submodule.coe_smul, inclusion_op_smul]

-- Keep the expanded carrier of the graded kernel out of both simp lookup keys.
/-- The kernel comparison includes the homogeneous suffix in the full tensor product. -/
@[simp] theorem kernelStrandEquiv_val (z : (strandAction G N d t).ker) :
    (DFunLike.coe (F := no_index _) (β := no_index _) (kernelStrandEquiv G N d t) z).val.val =
      inclusion G W t z.val :=
  kernelStrandEquivAdd_val G N d t z

/-- Splitting off the homogeneous suffix recovers the original kernel element. -/
@[simp] theorem inclusion_kernelStrandEquiv_symm (y : rightPiece G K (d + t)) :
    inclusion G W t (DFunLike.coe (F := no_index _) (α := no_index _)
      (LinearEquiv.symm (M₂ := no_index _) (kernelStrandEquiv G N d t)) y).val = y.val.val := by
  rw [← kernelStrandEquiv_val, LinearEquiv.apply_symm_apply]

end TauCeti.InternalGrading.RightInduced
