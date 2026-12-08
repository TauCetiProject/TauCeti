/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from an earlier unpublished formalization by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.FirstPresentation
public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover
public import TauCeti.Algebra.DirectSum.Component

/-!
# Homogeneous reduction of the first-letter syzygies

For a right Koszul grading, the multiplication kernel in suffix degree `p + 1` is spanned
over the ground ring by quadratic relations followed by degree-`p` suffixes. Projection onto
the suffix degree splits the inclusion of each balanced strand.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  J. Amer. Math. Soc. 9 (1996), 473–527, Corollary 2.3.3.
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

-- Omit bundled linear-map types from the simp keys, as for firstLetterInclusion_tmul.
/-- Projection of a pure first-letter tensor projects its suffix. -/
@[simp] theorem firstLetterProjection_tensor (p : ℤ) (v : V₁) (a : A) :
    DFunLike.coe (F := no_index (_)) (G.firstLetterProjection p) (G.firstLetterTensor v a) =
      BalancedTensorProduct.tmul k S₀ v (homogeneousProj G.piece p a) := by
  rw [firstLetterProjection, G.firstLetterTensor_eq_tmul, BalancedTensorProduct.map_tmul,
    LinearMap.id_apply]

-- The bundled intermediate carrier is the projection's domain and the inclusion's codomain.
-- Omit both occurrences from the simp key so it can match across imports.
/-- Including a strand and projecting back is the identity. -/
@[simp] theorem firstLetterProjection_inclusion (p : ℤ) (z : G.firstLetterStrand p) :
    DFunLike.coe (F := no_index (_)) (α := no_index (_)) (G.firstLetterProjection p)
      (DFunLike.coe (F := no_index (_)) (β := no_index (_)) (G.firstLetterInclusion p) z) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht v a =>
    rw [G.firstLetterInclusion_tmul, G.firstLetterProjection_tensor,
      homogeneousProj_apply_of_mem G.piece a.prop]
  | ha x y hx hy => simp only [map_add, hx, hy]

private def appendLetter {p : ℤ} (a : G.piece p) : V₁ →ₗ[k] G.piece (p + 1) :=
  (((LinearMap.mul k A).flip a.val).comp (G.piece 1).subtype).codRestrict _
    (fun x => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', add_comm 1 p] using SetLike.mul_mem_graded x.prop a.prop)

/-- Append the homogeneous suffix on the right of the second letter of a balanced pair. -/
def appendQuadraticSuffix {p : ℤ} (a : G.piece p) :
    G.firstLetterStrand 1 →ₗ[k] G.firstLetterStrand (p + 1) :=
  BalancedTensorProduct.map LinearMap.id (appendLetter G a) (fun _ _ => rfl)
    (fun s x => Subtype.ext (mul_assoc s.val x.val a.val))

/-- A quadratic pair followed by a suffix has that suffix on its second factor. -/
@[simp] theorem appendQuadraticSuffix_tmul {p : ℤ} (a : G.piece p) (v w : V₁) :
    DFunLike.coe (F := no_index (_)) (G.appendQuadraticSuffix a) (G.firstLetterTmul v w) =
      G.firstLetterTmul v ⟨w.val * a.val, by
        simpa only [add_comm 1 p] using SetLike.mul_mem_graded w.prop a.prop⟩ :=
  BalancedTensorProduct.map_tmul ..

/-- Appending in a strand agrees with the outer right action on the induced module. -/
theorem firstLetterInclusion_appendQuadraticSuffix {p : ℤ} (a : G.piece p)
    (z : G.firstLetterStrand 1) :
    G.firstLetterInclusion (p + 1) (G.appendQuadraticSuffix a z) =
      op a.val • G.firstLetterInclusion 1 z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht v w =>
    simp only [G.appendQuadraticSuffix_tmul a v w, G.firstLetterInclusion_tmul,
      G.smul_firstLetterTensor]
  | ha x y hx hy => simp only [map_add, smul_add, hx, hy]

private theorem inclusion_mem_ker_iff (p : ℤ) (w : G.firstLetterStrand p) :
    G.firstLetterInclusion p w ∈ LinearMap.ker G.firstPresentationMap.hom ↔
      G.firstLetterMul p w = 0 := by
  rw [LinearMap.mem_ker, rightPositiveIdealModule.ext_iff, G.firstPresentationMap_inclusion]
  simpa only [Submodule.coe_zero, MulOpposite.unop_zero] using
    (Submodule.coe_eq_zero (x := G.firstLetterMul p w))

/-- All homogeneous first-letter syzygies are the ground-linear span of actual degree-two
relations followed by homogeneous suffixes of the required degree. -/
theorem IsRightKoszul.ker_firstLetterMul_eq_span_appendQuadraticSuffix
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
      rw [← one_add_one_eq_two, ← add_assoc, G.firstLetterModule_piece]
      exact ⟨z, rfl⟩
    rw [hL.piece_add_eq_smul G.opposite.piece] at ht
    suffices he : G.firstLetterProjection _ t.val ∈ U by
      simpa only [t, G.firstLetterProjection_inclusion] using he
    refine Submodule.smul_induction_on ht (fun b hb l hl => ?_) (fun x y hx hy => ?_)
    · let a : G.piece p := ⟨b.unop, (G.mem_opposite_piece_iff _ _).1 hb⟩
      have hl' := (mem_ker_piece _ _).1 hl
      rw [← one_add_one_eq_two, G.firstLetterModule_piece] at hl'
      obtain ⟨w, hw⟩ := hl'
      have hr : w ∈ G.degreeTwoRelations := (G.mem_degreeTwoRelations_iff w).2
        ((inclusion_mem_ker_iff G 1 w).1 (hw ▸ l.prop))
      have ha : op a.val = b := op_unop b
      rw [Submodule.coe_smul, ← ha, ← hw, ← G.firstLetterInclusion_appendQuadraticSuffix,
        G.firstLetterProjection_inclusion]
      exact Submodule.subset_span ⟨w, a, hr, rfl⟩
    · rw [Submodule.coe_add, map_add]
      exact U.add_mem hx hy
  · rintro _ ⟨w, a, hw, rfl⟩
    apply (inclusion_mem_ker_iff G _ _).1
    rw [G.firstLetterInclusion_appendQuadraticSuffix]
    exact Submodule.smul_mem _ _ ((inclusion_mem_ker_iff G 1 w).2
      ((G.mem_degreeTwoRelations_iff w).1 hw))

end TauCeti.InternalGrading
