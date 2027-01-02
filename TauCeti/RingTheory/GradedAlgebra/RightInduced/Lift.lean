/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Kernel
public import TauCeti.Algebra.Homology.ShortComplex.Comparison

/-!
# Lifting a graded map between induced presentations

A graded map into a shift lifts by acting on the homogeneous generator and retaining
the right suffix. Restricting to kernels gives a map of syzygies that can be lifted
again. Neither induced map to the original module needs to be surjective.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory CategoryTheory.Limits MulOpposite GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0

variable {N M : GradedModuleCat.{max u w} G.opposite.piece} (d e p : ℤ) (he : d - p = e)
    (f : N ⟶ M.shiftObj p)

local notation "W" => rightPiece G N d
local notation "V" => rightPiece G M e
local notation "F" => shiftFunctor (𝒜 := G.opposite.piece) p

/-- Restrict a shifted map to the corresponding homogeneous components. -/
def rightPieceMap : W →ₗ[S₀ᵐᵒᵖ] V where
  toFun w := ⟨f.hom w.val, by
    have hw := GradedModuleCat.map_mem f (p := d) w.prop
    exact he ▸ (mem_shiftObj_piece_iff M p d _).1 hw⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' b w := Subtype.ext (f.hom.map_smul (op b.unop.val) w.val)

/-- The restricted map acts by the given map on the underlying module. -/
@[simp] theorem rightPieceMap_val (w : W) :
    (rightPieceMap G d e p he f w).val = f.hom w.val := (rfl)

/-- The induced lift acts on generators and leaves the right suffix unchanged. -/
def liftCover : term G W d ⟶ (term G V e).shiftObj p :=
  extendHom G W d (N := (term G V e).shiftObj p)
    ((atUnit G V e).comp (rightPieceMap G d e p he f)) fun w => by
      rw [mem_shiftObj_piece_iff, he, LinearMap.comp_apply]
      exact atUnit_mem G V e _

-- Evaluate before simplification rewrites the shifted target.
/-- Evaluation of the induced lift on a pure tensor. -/
@[simp↓] theorem liftCover_tmul (w : W) (a : A) :
    (liftCover G d e p he f).hom (tmul k S₀ w a) = tmul k S₀ (rightPieceMap G d e p he f w) a := by
  rw [liftCover, extendHom_tmul]
  exact smul_atUnit G V e a _

/-- The underlying ground-linear map tensors the map on generators with the identity. -/
theorem liftCover_restrictScalars :
    (liftCover G d e p he f).hom.restrictScalars k =
      rTensor k A (rightPieceMap G d e p he f) := by
  refine BalancedTensorProduct.hom_ext fun w a => ?_
  rw [LinearMap.restrictScalars_apply, liftCover_tmul, rTensor_tmul]

/-- On a suffix of weight `i`, the lift tensors the map on generators with the identity. -/
@[simp↓] theorem liftCover_inclusion (i : ℤ)
    (z : BalancedTensorProduct k S₀ (rightPiece G N d) (G.piece i)) :
    (liftCover G d e p he f).hom (inclusion G (rightPiece G N d) i z) =
      inclusion G (rightPiece G M e) i (rTensor k (G.piece i) (rightPieceMap G d e p he f) z) := by
  exact (LinearMap.congr_fun (liftCover_restrictScalars G d e p he f) _).trans
    (rTensor_inclusion G W (U := V) (rightPieceMap G d e p he f) i z)

/-- The lift lies over the original map. -/
@[reassoc] theorem liftCover_comm :
    liftCover G d e p he f ≫ (F).map (cover G M e) = cover G N d ≫ f := by
  apply term_hom_ext G W d
  intro w a
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_shiftFunctor_map]
  rw [liftCover_tmul, cover_tmul, cover_tmul, f.hom.map_smul, rightPieceMap_val]

/-- Restricting the lifted map to kernels gives a comparison of presentations. -/
def liftDiagram : presentation G N d ⟶ (presentation G M e).map F := by
  let hK := KernelFork.mapIsLimit _ (kernelIsLimit (cover G M e)) F
  exact ((presentation G M e).map F).homOfIsLimitKernelFork hK (liftCover G d e p he f) f
    (liftCover_comm G d e p he f)

/-- The middle component is the lift on the induced modules. -/
@[simp] theorem liftDiagram_τ₂ :
    (liftDiagram G d e p he f).τ₂ = liftCover G d e p he f := by
  -- The mapped middle object is the shifted induced module appearing in the lift.
  erw [liftDiagram, ShortComplex.homOfIsLimitKernelFork_τ₂]

/-- The last component is the original graded map. -/
@[simp] theorem liftDiagram_τ₃ : (liftDiagram G d e p he f).τ₃ = f := by
  -- The mapped third object reduces to the shift of M, the codomain of f.
  erw [liftDiagram, ShortComplex.homOfIsLimitKernelFork_τ₃]

/-- The first component acts on syzygies by the same lift on underlying tensors. -/
@[simp↓] theorem liftDiagram_τ₁_hom_val (x : kernelObj (cover G N d)) :
    ((liftDiagram G d e p he f).τ₁.hom x).val = (liftCover G d e p he f).hom x.val := by
  have h := (liftDiagram G d e p he f).comm₁₂
  rw [liftDiagram_τ₂] at h
  -- The shift fixes the underlying linear map of the kernel inclusion.
  exact congrArg (fun t : kernelObj (cover G N d) ⟶ (term G V e).shiftObj p => t.hom x) h

/-- Passing to the kernel of the cover commutes with lifting on every suffix degree. -/
theorem kernelStrandEquiv_symm_liftDiagram (t : ℤ)
    (x : rightPiece G (kernelObj (cover G N d)) (d + t)) :
    ((kernelStrandEquiv G M e t).symm
      (rightPieceMap G (d + t) (e + t) p (by omega) (liftDiagram G d e p he f).τ₁ x)).val =
        rTensor k (G.piece t) (rightPieceMap G d e p he f)
          ((kernelStrandEquiv G N d t).symm x).val := by
  apply inclusion_injective G V t
  rw [inclusion_kernelStrandEquiv_symm, rightPieceMap_val, liftDiagram_τ₁_hom_val,
    ← liftCover_inclusion, inclusion_kernelStrandEquiv_symm]

end TauCeti.InternalGrading.RightInduced
