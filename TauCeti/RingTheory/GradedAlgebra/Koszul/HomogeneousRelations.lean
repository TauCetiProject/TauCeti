/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.FirstPresentation
public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover
public import TauCeti.Algebra.DirectSum.Component

/-!
# Homogeneous reduction of the first-letter syzygies

In suffix degree `n + 1`, the multiplication kernel is spanned over the ground ring by
quadratic relations followed by degree-`n` suffixes. Projection onto the suffix degree
splits the inclusion of each balanced strand.

Adapted from the earlier unpublished DGAInfinity §11.2 formalization by
The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat
open scoped Pointwise

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] pieceRightModule pieceLeftModule degreeZeroModule degreeZeroActionsComm
  firstLetterRightModule firstLetterRightTower

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1

/-- Homogeneous projection of the suffix of a balanced first-letter tensor. -/
def firstLetterProjection (p : ℤ) : G.firstLetterModule →ₗ[k] G.firstLetterStrand p :=
  BalancedTensorProduct.map LinearMap.id (homogeneousProj G.piece p) (fun _ _ => rfl)
    (fun s a => by
      let : GradedAlgebra G.piece := G.isInternal.gradedAlgebra
      simp only [homogeneousProj_apply]
      exact Subtype.ext (DirectSum.coe_decompose_mul_of_left_mem_zero G.piece s.prop))

/-- Including a strand and projecting back is the identity. -/
@[simp] theorem firstLetterProjection_inclusion (p : ℤ) (z : G.firstLetterStrand p) :
    G.firstLetterProjection p (G.firstLetterInclusion p z) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht v a =>
    rw [show G.firstLetterInclusion p (BalancedTensorProduct.tmul k S₀ v a) =
      G.firstLetterTensor v a.val from G.firstLetterInclusion_tmul p v a]
    have hp : homogeneousProj G.piece p a.val = a :=
      homogeneousProj_apply_of_mem G.piece a.prop
    rw [firstLetterProjection, G.firstLetterTensor_eq_tmul, BalancedTensorProduct.map_tmul, hp]
    rfl
  | ha x y hx hy => simp only [map_add, hx, hy]

private def appendLetter {p : ℤ} (a : G.piece p) : V₁ →ₗ[k] G.piece (p + 1) :=
  (((LinearMap.mul k A).flip a.val).comp (G.piece 1).subtype).codRestrict _
    (fun x => by
      change x.val * a.val ∈ G.piece (p + 1)
      simpa only [add_comm 1 p] using SetLike.mul_mem_graded x.prop a.prop)

/-- Append the homogeneous suffix on the right of the second letter of a balanced pair. -/
def appendQuadraticSuffix {p : ℤ} (a : G.piece p) :
    G.firstLetterStrand 1 →ₗ[k] G.firstLetterStrand (p + 1) :=
  BalancedTensorProduct.map LinearMap.id (appendLetter G a) (fun _ _ => rfl)
    (fun s x => Subtype.ext (mul_assoc s.val x.val a.val))

/-- A quadratic pair followed by a suffix has that suffix on its second factor. -/
@[simp] theorem appendQuadraticSuffix_tmul {p : ℤ} (a : G.piece p) (v w : V₁) :
    G.appendQuadraticSuffix a (G.firstLetterTmul v w) =
      G.firstLetterTmul v ⟨w.val * a.val, by
        simpa only [add_comm 1 p] using SetLike.mul_mem_graded w.prop a.prop⟩ :=
  BalancedTensorProduct.map_tmul ..

/-- Appending in a strand agrees with the outer right action on the induced module. -/
theorem firstLetterInclusion_append {p : ℤ} (a : G.piece p) (z : G.firstLetterStrand 1) :
    G.firstLetterInclusion (p + 1) (G.appendQuadraticSuffix a z) =
      op a.val • G.firstLetterInclusion 1 z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht v w =>
    change G.firstLetterInclusion _ (G.appendQuadraticSuffix a (G.firstLetterTmul v w)) = _
    rw [G.appendQuadraticSuffix_tmul, G.firstLetterInclusion_tmul, G.firstLetterInclusion_tmul]
    exact (G.smul_firstLetterTensor v a.val w.val).symm
  | ha x y hx hy => simp only [map_add, smul_add, hx, hy]

private theorem inclusion_mem_ker_iff (p : ℤ) (w : G.firstLetterStrand p) :
    G.firstLetterInclusion p w ∈ LinearMap.ker G.firstPresentationMap.hom ↔
      G.firstLetterMul p w = 0 := by
  rw [LinearMap.mem_ker, rightPositiveIdealModule.ext_iff, G.firstPresentationMap_inclusion]
  change (G.firstLetterMul p w).val = (0 : G.piece (p + 1)).val ↔ _
  exact Subtype.val_injective.eq_iff

/-- All homogeneous first-letter syzygies are the ground-linear span of actual degree-two
relations followed by homogeneous suffixes of the required degree. -/
theorem IsRightKoszul.firstLetterKer_eq_span_append
    {G : InternalGrading k A ℤ} [GradedAlgebra G.piece] (h : G.IsRightKoszul) (p : ℤ) :
    LinearMap.ker (G.firstLetterMul (p + 1)) =
      Submodule.span k {z | ∃ (w : G.firstLetterStrand 1) (a : G.piece p),
        w ∈ G.degreeTwoRelations ∧ G.appendQuadraticSuffix a w = z} := by
  let L := kernelObj G.firstPresentationMap
  let _ := L.gradedSMul
  let U := Submodule.span k {z | ∃ (w : G.firstLetterStrand 1) (a : G.piece p),
    w ∈ G.degreeTwoRelations ∧ G.appendQuadraticSuffix a w = z}
  have hL := h.isGeneratedInDegree_two_kernelObj_firstPresentationMap
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · let t : L := ⟨G.firstLetterInclusion _ z, (inclusion_mem_ker_iff G _ z).2 hz⟩
    have ht : t ∈ L.grading.piece (p + 2) := by
      apply (mem_ker_piece _ _).2
      rw [show p + 2 = (p + 1) + 1 by omega, G.firstLetterModule_piece]
      exact ⟨z, rfl⟩
    rw [hL.piece_add_eq_smul G.opposite.piece] at ht
    suffices he : G.firstLetterProjection _ t.val ∈ U by
      change G.firstLetterProjection _ (G.firstLetterInclusion _ z) ∈ U at he
      rwa [G.firstLetterProjection_inclusion] at he
    refine Submodule.smul_induction_on ht (fun b hb l hl => ?_) (fun x y hx hy => ?_)
    · let a : G.piece p := ⟨b.unop, (G.mem_opposite_piece_iff _ _).1 hb⟩
      have hl' := (mem_ker_piece _ _).1 hl
      change l.val ∈ G.firstLetterModule.grading.piece (1 + 1) at hl'
      rw [G.firstLetterModule_piece] at hl'
      obtain ⟨w, hw⟩ := hl'
      have hr : w ∈ G.degreeTwoRelations := (G.mem_degreeTwoRelations_iff w).2
        ((inclusion_mem_ker_iff G 1 w).1 (hw ▸ l.prop))
      change G.firstLetterProjection (p + 1) (op a.val • l.val) ∈ U
      rw [← hw, ← G.firstLetterInclusion_append, G.firstLetterProjection_inclusion]
      exact Submodule.subset_span ⟨w, a, hr, rfl⟩
    · change G.firstLetterProjection _ (x.val + y.val) ∈ U
      rw [map_add]
      exact U.add_mem hx hy
  · rintro _ ⟨w, a, hw, rfl⟩
    apply (inclusion_mem_ker_iff G _ _).1
    rw [G.firstLetterInclusion_append]
    exact Submodule.smul_mem _ _ ((inclusion_mem_ker_iff G 1 w).2
      ((G.mem_degreeTwoRelations_iff w).1 hw))

end TauCeti.InternalGrading
