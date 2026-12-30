/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Module.GradedModule.Bottom

/-!
# Maps from a graded right module to a single weight

Suppose that the algebra is nonnegatively graded and that `N` vanishes below degree `d`.
Graded maps from `N` to a module concentrated in degree `d` correspond to right-linear
maps on the bottom piece of `N` over the degree-zero ring. The inverse extends by zero
on higher degrees. Only the degree-zero part of a scalar acts on the target or
contributes to a product in the bottom degree of the source.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory GradedModuleCat MulOpposite _root_.DirectSum
open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (hn : ∀ i < 0, G.piece i = ⊥)
    {N Y : GradedModuleCat.{w} G.opposite.piece} {d : ℤ}
    (hN : ∀ i < d, N.grading.piece i = ⊥) (hY : ∀ i, i ≠ d → Y.grading.piece i = ⊥)

local notation "S₀" => G.piece 0
local notation "W" => rightPiece G N d
local notation "π" => homogeneousProj N.grading.piece d

private def extendBottom (φ : W →ₗ[S₀ᵐᵒᵖ] Y) : N ⟶ Y := by
  -- The same projection takes values in the piece with its right module structure.
  let proj : N →ₗ[k] W := π
  have hp (a : Aᵐᵒᵖ) (x : N) :
      proj (a • x) = G.opGradeZeroRingEquiv.symm (decompose G.opposite.piece a 0) • proj x := by
    let _ := N.gradedSMul
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, DegreeZeroRight.rightBaseModule_smul,
      G.opGradeZeroRingEquiv_symm_apply, op_unop]
    have he (y : N) : (proj y).val = (decompose N.grading.piece y d).val :=
      congrArg Subtype.val (homogeneousProj_apply N.grading.piece d y)
    simpa only [he, homogeneousComponent_apply] using
      homogeneousComponent_smul_of_bottom G.opposite.piece N.grading
        (G.opposite_piece_eq_bot_of_neg hn) hN a x
  let l : N →ₗ[Aᵐᵒᵖ] Y :=
    { toFun x := φ (proj x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' a x := by
        rw [hp, φ.map_smul, RingHom.id_apply, smul_eq_decompose_zero_smul_of_concentrated hY a]
        rw [DegreeZeroRight.rightBaseModule_smul, G.opGradeZeroRingEquiv_symm_apply, op_unop]
        -- The two degree-zero scalars use the same decomposition of the opposite algebra.
        rfl }
  refine ofHom l (LinearMap.isHomogeneous_def.2 fun i x hx => ?_)
  rw [add_zero]
  by_cases hi : i = d
  · rw [hi, piece_eq_top_of_concentrated hY]
    exact Submodule.mem_top
  · have he : proj x = 0 := homogeneousProj_apply_of_mem_ne _ hx hi
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk, he, map_zero]
    exact Submodule.zero_mem _

/-- Restrict to the bottom component of the source, with inverse given by projection. -/
def homEquivOfConcentrated : (N ⟶ Y) ≃ₗ[k] (W →ₗ[S₀ᵐᵒᵖ] Y) where
  toFun f :=
    { toFun w := f.hom w.val
      map_add' _ _ := map_add _ _ _
      map_smul' b w := f.hom.map_smul (op b.unop.val) w.val }
  invFun := extendBottom G hn hN hY
  left_inv f := by
    apply GradedModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : f.hom x ∈ Y.grading.piece d :=
      (piece_eq_top_of_concentrated hY).symm ▸ Submodule.mem_top
    have he := f.isHomogeneous.map_decompose d x
    rw [add_zero, decompose_of_mem_same Y.grading.piece hx] at he
    -- Read the underlying projection before restricting scalars on its codomain.
    change f.hom (π x).val = f.hom x
    rw [homogeneousProj_apply]
    exact he
  right_inv φ := by
    apply LinearMap.ext
    intro w
    have hw := (mem_rightPiece G N d w.val).mp w.prop
    exact congrArg φ (homogeneousProj_apply_of_mem _ hw)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction evaluates on the underlying homogeneous vector. -/
@[simp] theorem homEquivOfConcentrated_apply (f : N ⟶ Y) (w : W) :
    homEquivOfConcentrated G hn hN hY f w = f.hom w.val := (rfl)

/-- The extension evaluates the original map on the projection to degree `d`. -/
@[simp] theorem homEquivOfConcentrated_symm_apply (φ : W →ₗ[S₀ᵐᵒᵖ] Y) (x : N) :
    ((homEquivOfConcentrated G hn hN hY).symm φ).hom x = φ (π x) := (rfl)

end TauCeti.InternalGrading.RightInduced
