/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Cover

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
    rw [inclusion_op_smul, map_smul]
    rfl

/-- The suffix action is the restriction of the cover along the suffix inclusion. -/
theorem strandAction_apply (z : BalancedTensorProduct k S₀ W (G.piece t)) :
    strandAction G N d t z = (cover G N d).hom (inclusion G W t z) := (rfl)

/-- Acting by a suffix of degree `t` lands in degree `d + t`. -/
theorem strandAction_mem (z : BalancedTensorProduct k S₀ W (G.piece t)) :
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

private def kernelInclusion : (strandAction G N d t).ker →ₗ[S₀ᵐᵒᵖ] rightPiece G K (d + t) where
  toFun z := ⟨⟨inclusion G W t z.val, z.prop⟩, (mem_ker_piece _ _).2 <| by
    rw [add_comm, term_piece]
    exact ⟨z.val, rfl⟩⟩
  map_add' x y := Subtype.ext <| Subtype.ext <| map_add _ _ _
  map_smul' b z := Subtype.ext <| Subtype.ext <| inclusion_op_smul G W b z.val

/-- The degree-`d + t` piece of the kernel of the cover is the kernel of the action
of suffixes of degree `t`, as a right module over degree zero. -/
def kernelStrandEquiv :
    (strandAction G N d t).ker ≃ₗ[S₀ᵐᵒᵖ] rightPiece G K (d + t) := by
  refine LinearEquiv.ofBijective (kernelInclusion G N d t) ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext <| inclusion_injective G W t <|
      congrArg (fun z : rightPiece G K (d + t) => z.val.val) he
  · intro y
    have hy := (mem_ker_piece _ _).1 ((mem_rightPiece G K (d + t) _).1 y.prop)
    have hp := term_piece G W d t
    rw [add_comm t d] at hp
    rw [hp] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨⟨z, LinearMap.mem_ker.mpr ?_⟩, Subtype.ext (Subtype.ext hz)⟩
    rw [strandAction_apply, hz]
    exact y.val.prop

-- Keep the expanded carrier of the graded kernel out of both simp lookup keys.
/-- The kernel comparison includes the homogeneous suffix in the full tensor product. -/
@[simp] theorem kernelStrandEquiv_val (z : (strandAction G N d t).ker) :
    (DFunLike.coe (F := no_index _) (β := no_index _) (kernelStrandEquiv G N d t) z).val.val =
      inclusion G W t z.val := (rfl)

/-- Splitting off the homogeneous suffix recovers the original kernel element. -/
@[simp] theorem inclusion_kernelStrandEquiv_symm (y : rightPiece G K (d + t)) :
    inclusion G W t (DFunLike.coe (F := no_index _) (α := no_index _)
      (LinearEquiv.symm (M₂ := no_index _) (kernelStrandEquiv G N d t)) y).val = y.val.val := by
  rw [← kernelStrandEquiv_val, LinearEquiv.apply_symm_apply]

end TauCeti.InternalGrading.RightInduced
