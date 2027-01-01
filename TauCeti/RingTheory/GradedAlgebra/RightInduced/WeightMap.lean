/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian

/-!
# Restriction of graded right morphisms to homogeneous components

A map into a shift restricts to a right-linear map between the corresponding
components. For an unshifted map, restriction preserves injections and surjections.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory GradedModuleCat MulOpposite
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

section

variable (N : GradedModuleCat.{w} G.opposite.piece) (d : ℤ)

-- The underlying type must agree with the graded piece for its ground-module instance.
/-- The homogeneous component as a right module over the degree-zero algebra. -/
@[expose] def rightPiece : Submodule S₀ᵐᵒᵖ N where
  __ := N.grading.piece d
  smul_mem' b x hx := by
    -- Use membership in the piece instead of its underlying carrier set.
    change b • x ∈ N.grading.piece d
    have hx' : x ∈ N.grading.piece d := hx
    simpa only [vadd_eq_add, zero_add, DegreeZeroRight.rightBaseModule_smul] using
      N.gradedSMul.smul_mem ((G.op_mem_opposite_piece_iff _ _).2 b.unop.prop) hx'

/-- Membership in a right component is membership in the corresponding graded piece. -/
@[simp] theorem mem_rightPiece (x : N) : x ∈ rightPiece G N d ↔ x ∈ N.grading.piece d := Iff.rfl

/-- Ground scalars on a homogeneous right component are its original ground scalars. -/
instance rightPieceGroundModule : Module k (rightPiece G N d) :=
  inferInstanceAs (Module k (N.grading.piece d))

end

section

variable {N M : GradedModuleCat.{w} G.opposite.piece} (d e p : ℤ) (he : d - p = e)
    (f : N ⟶ M.shiftObj p)

local notation "W" => rightPiece G N d
local notation "V" => rightPiece G M e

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

end

variable {X Y Z : GradedModuleCat.{w} G.opposite.piece}

/-- Restrict an unshifted graded morphism to a single weight. -/
def weightMap (f : X ⟶ Y) (j : ℤ) : rightPiece G X j →ₗ[S₀ᵐᵒᵖ] rightPiece G Y j :=
  rightPieceMap G j j 0 (sub_zero _) (f ≫ (shiftFunctorZeroIso G.opposite.piece).inv.app Y)

/-- On underlying elements the restricted map is the original morphism. -/
@[simp] theorem weightMap_val (f : X ⟶ Y) (j : ℤ) (x : rightPiece G X j) :
    (weightMap G f j x).val = f.hom x.val := by
  rw [weightMap, rightPieceMap_val, GradedModuleCat.hom_comp, hom_shiftFunctorZeroIso_inv_app,
    LinearMap.comp_apply, LinearMap.id_apply]

@[simp] theorem weightMap_id (X : GradedModuleCat.{w} G.opposite.piece) (j : ℤ) :
    weightMap G (𝟙 X) j = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [weightMap_val, GradedModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply]

@[simp] theorem weightMap_zero (j : ℤ) : weightMap G (0 : X ⟶ Y) j = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [weightMap_val, GradedModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero]

@[simp] theorem weightMap_add (f g : X ⟶ Y) (j : ℤ) :
    weightMap G (f + g) j = weightMap G f j + weightMap G g j := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [weightMap_val, GradedModuleCat.hom_add, LinearMap.add_apply, Submodule.coe_add]

@[simp] theorem weightMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) :
    weightMap G (f ≫ g) j = (weightMap G g j).comp (weightMap G f j) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [weightMap_val, GradedModuleCat.hom_comp, LinearMap.comp_apply]

/-- A homogeneous vector in the image has a preimage of the same weight. -/
theorem mem_range_weightMap_iff (f : X ⟶ Y) (j : ℤ) (y : rightPiece G Y j) :
    y ∈ Set.range (weightMap G f j) ↔ y.val ∈ Set.range f.hom := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (weightMap_val G f j x).symm⟩
  · intro hy
    have hm : y.val ∈ (X.grading.piece j).map (f.hom.restrictScalars k) := by
      rw [(f.isHomogeneous.restrictScalars k).map_piece_eq_inf_range_of_degree_zero j]
      exact ⟨y.prop, hy⟩
    obtain ⟨x, hx, hxy⟩ := hm
    exact ⟨⟨x, hx⟩, Subtype.ext ((weightMap_val G f j _).trans hxy)⟩

/-- Restriction preserves injectivity. -/
theorem weightMap_injective (f : X ⟶ Y) (j : ℤ) (hf : Function.Injective f.hom) :
    Function.Injective (weightMap G f j) := by
  intro x y he
  apply Subtype.ext
  apply hf
  rw [← weightMap_val G f j x, ← weightMap_val G f j y, he]

/-- Restriction preserves surjectivity. -/
theorem weightMap_surjective (f : X ⟶ Y) (j : ℤ) (hf : Function.Surjective f.hom) :
    Function.Surjective (weightMap G f j) :=
  fun y => (mem_range_weightMap_iff G f j y).mpr (hf y.val)

end TauCeti.InternalGrading.RightInduced
