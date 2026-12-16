/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Induced.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Abelian

/-!
# Extension and projectivity of induced right modules

A right-linear assignment of degree-`d` values to the generators extends uniquely
to a graded morphism from the induced module. A graded epimorphism is surjective on
each degree, so this construction preserves projectivity of the generators.

The scope `DegreeZeroRight` supplies the bimodule structures on homogeneous components
and the restriction of a graded right module to the degree-zero algebra.

This module generalizes the first-letter extension and adapts an unpublished
formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat CategoryTheory BalancedTensorProduct

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

namespace DegreeZeroRight

-- Prefer Mathlib's regular right action in degree zero, as used by the canonical right dual.
attribute [scoped instance 900] pieceRightModule
attribute [scoped instance] pieceLeftModule pieceLeftTower pieceRightTower pieceActionsComm
  gradedAlgebra gradeZeroLeftTower gradeZeroRightTower

/-- Restriction of a graded right module to the opposite of the degree-zero algebra. -/
scoped instance rightBaseModule (N : GradedModuleCat G.opposite.piece) : Module S₀ᵐᵒᵖ N :=
  Module.compHom N (SetLike.GradeZero.subalgebra G.piece).val.toRingHom.op

/-- A restricted scalar acts through its image in the opposite algebra. -/
@[simp] theorem rightBaseModule_smul (N : GradedModuleCat G.opposite.piece)
    (s : S₀ᵐᵒᵖ) (x : N) : s • x = op s.unop.val • x := (rfl)

/-- Restriction to degree zero preserves the ground-scalar tower. -/
scoped instance rightBaseTower (N : GradedModuleCat G.opposite.piece) :
    IsScalarTower k S₀ᵐᵒᵖ N where
  smul_assoc c b x := smul_assoc c (op b.unop.val) x

end DegreeZeroRight

open scoped DegreeZeroRight

namespace RightInduced

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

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

variable (W : Type w) [AddCommGroup W] [Module k W] [Module (G.piece 0)ᵐᵒᵖ W] (d : ℤ)
variable {N : GradedModuleCat.{max u w} G.opposite.piece}

-- Instance search unfolds the shifted tensor carrier before trying the restricted action.
/-- Restriction of the outer action of an induced module to degree zero. -/
instance termRightBaseModule : Module S₀ᵐᵒᵖ (term G W d) :=
  DegreeZeroRight.rightBaseModule G (term G W d)

/-- The restricted action on an induced module extends its ground scalar action. -/
instance termRightBaseTower : IsScalarTower k S₀ᵐᵒᵖ (term G W d) :=
  DegreeZeroRight.rightBaseTower G (term G W d)

/-- The degree-zero action on a suffix is left multiplication. -/
private theorem degreeZero_smul_eq_mul (s : S₀) (a : A) : s • a = s.val * a := (rfl)

/-- Insert a generator with unit suffix, respecting the degree-zero right action. -/
def atUnit : W →ₗ[S₀ᵐᵒᵖ] term G W d where
  toFun w := tmul k S₀ w (1 : A)
  map_add' w x := add_tmul k S₀ w x 1
  map_smul' s w := by
    -- Work with the outer action on the tensor carrier.
    change tmul k S₀ (s • w) (1 : A) = op s.unop.val • tmul k S₀ w (1 : A)
    rw [← op_unop s, balance, unop_op, smul_tmul_right, MulOpposite.smul_eq_mul_unop,
      unop_op, degreeZero_smul_eq_mul G, one_mul, mul_one]

/-- Evaluation of the generator map. -/
@[simp] theorem atUnit_apply (w : W) :
    DFunLike.coe (F := no_index _) (β := no_index _) (atUnit G W d) w =
      tmul k S₀ w (1 : A) := (rfl)

/-- The generator map takes values in the assigned degree. -/
@[simp↓] theorem atUnit_mem (w : W) : atUnit G W d w ∈ (term G W d).grading.piece d := by
  rw [atUnit_apply]
  exact tmul_one_mem G W d w

/-- The right action on a generator supplies its entire suffix. -/
@[simp↓] theorem smul_atUnit (a : A) (w : W) :
    op a • atUnit G W d w = tmul k S₀ w a := by
  rw [atUnit_apply, smul_tmul_right, MulOpposite.smul_eq_mul_unop, unop_op, one_mul]

/-- Evaluate a graded morphism on the generators. -/
def evalAtUnit (g : term G W d ⟶ N) : W →ₗ[S₀ᵐᵒᵖ] N where
  toFun w := g.hom (atUnit G W d w)
  map_add' w x := by rw [map_add, map_add]
  map_smul' s w := by
    rw [RingHom.id_apply, map_smul, DegreeZeroRight.rightBaseModule_smul, g.hom.map_smul,
      DegreeZeroRight.rightBaseModule_smul]

/-- Evaluation applies the morphism to a generator with unit suffix. -/
@[simp] theorem evalAtUnit_apply (g : term G W d ⟶ N) (w : W) :
    evalAtUnit G W d g w = g.hom (atUnit G W d w) := (rfl)

/-- The values of a graded map on generators belong to the generating degree. -/
@[simp↓] theorem evalAtUnit_mem (g : term G W d ⟶ N) (w : W) :
    evalAtUnit G W d g w ∈ N.grading.piece d := by
  rw [evalAtUnit_apply]
  exact GradedModuleCat.map_mem g (atUnit_mem G W d w)

/-- A graded map from an induced module is determined by the values on the generators. -/
theorem evalAtUnit_injective : Function.Injective (evalAtUnit G W d (N := N)) := by
  intro f g h
  apply term_hom_ext G W d
  intro w a
  rw [← smul_atUnit G W d, f.hom.map_smul, g.hom.map_smul]
  exact congrArg (op a • ·) (LinearMap.congr_fun h w)

variable [IsScalarTower k (G.piece 0)ᵐᵒᵖ W]

private def suffixBilinear (f : W →ₗ[S₀ᵐᵒᵖ] N) : W →ₗ[k] A →ₗ[k] N :=
  ((Algebra.lsmul k k N (A := Aᵐᵒᵖ)).toLinearMap.comp
    (opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).toLinearMap).flip.comp (f.restrictScalars k)

private theorem suffixBilinear_apply (f : W →ₗ[S₀ᵐᵒᵖ] N) (v : W) (a : A) :
    suffixBilinear G W f v a = op a • f v := by
  simp only [suffixBilinear, LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    coe_opLinearEquiv_toLinearMap, Algebra.lsmul_apply, LinearMap.restrictScalars_apply]

private theorem suffixBilinear_balanced (f : W →ₗ[S₀ᵐᵒᵖ] N) (s : S₀) (v : W) (a : A) :
    suffixBilinear G W f (op s • v) a = suffixBilinear G W f v (s • a) := by
  rw [suffixBilinear_apply, suffixBilinear_apply, f.map_smul, DegreeZeroRight.rightBaseModule_smul,
    unop_op, degreeZero_smul_eq_mul G, op_mul, mul_smul]

/-- Extend a right-linear assignment on generators over arbitrary suffixes. -/
def extend (f : W →ₗ[S₀ᵐᵒᵖ] N) : term G W d →ₗ[Aᵐᵒᵖ] N where
  toFun := BalancedTensorProduct.lift (suffixBilinear G W f) (suffixBilinear_balanced G W f)
  map_add' := map_add _
  map_smul' s z := BalancedTensorProduct.lift_smul_right Aᵐᵒᵖ
    (suffixBilinear G W f) (suffixBilinear_balanced G W f)
    (fun s v a => by
      rw [suffixBilinear_apply, suffixBilinear_apply, MulOpposite.smul_eq_mul_unop, op_mul,
        op_unop, mul_smul]) s z

-- Keep the bundled domain out of the simplifier lookup key across imports.
/-- The induced map evaluates a tensor by the outer right action on its assigned value. -/
@[simp] theorem extend_tmul (f : W →ₗ[S₀ᵐᵒᵖ] N) (v : W) (a : A) :
    DFunLike.coe (F := no_index _) (α := no_index _) (extend G W d f) (tmul k S₀ v a) =
      op a • f v := by
  -- Expose the existing tensor carrier to apply the balanced universal property's formula.
  simp only [extend, LinearMap.coe_mk, AddHom.coe_mk,
    BalancedTensorProduct.lift_tmul, suffixBilinear_apply]

/-- A degree-`d` assignment induces a graded map from the induced module. -/
def extendHom (f : W →ₗ[S₀ᵐᵒᵖ] N) (hf : ∀ v, f v ∈ N.grading.piece d) :
    term G W d ⟶ N := by
  refine ofHom (extend G W d f) (LinearMap.isHomogeneous_def.2 fun p z hz => ?_)
  rw [add_zero]
  have hz' : z ∈ (term G W d).grading.piece ((p - d) + d) := by simpa using hz
  rw [term_piece G W d] at hz'
  obtain ⟨x, rfl⟩ := hz'
  clear hz
  induction x using BalancedTensorProduct.induction_on with
  | ht v a =>
    rw [inclusion_tmul G W, extend_tmul G W d]
    have := N.gradedSMul.smul_mem ((G.op_mem_opposite_piece_iff _ _).2 a.prop) (hf v)
    simpa only [vadd_eq_add, sub_add_cancel] using this
  | ha x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

/-- Evaluation of the graded extension on a pure tensor. -/
@[simp] theorem extendHom_tmul (f : W →ₗ[S₀ᵐᵒᵖ] N)
    (hf : ∀ v, f v ∈ N.grading.piece d) (v : W) (a : A) :
    DFunLike.coe (F := no_index _) (α := no_index _) (extendHom G W d f hf).hom
      (tmul k S₀ v a) = op a • f v := by
  rw [extendHom, GradedModuleCat.hom_ofHom]
  exact extend_tmul G W d f v a

/-- Evaluation recovers the original degree-`d` assignment from its graded extension. -/
@[simp] theorem evalAtUnit_extendHom (f : W →ₗ[S₀ᵐᵒᵖ] N)
    (hf : ∀ v, f v ∈ N.grading.piece d) :
    evalAtUnit G W d (extendHom G W d f hf) = f := by
  apply LinearMap.ext
  intro v
  rw [evalAtUnit_apply, atUnit_apply, extendHom_tmul G W d,
    op_one, one_smul]

/-- Extending the values of a graded map on the generators recovers the map. -/
@[simp] theorem extendHom_evalAtUnit (g : term G W d ⟶ N) :
    extendHom G W d (evalAtUnit G W d g) (evalAtUnit_mem G W d g) = g :=
  evalAtUnit_injective G W d (evalAtUnit_extendHom G W d _ _)

/-- Graded induction preserves projectivity of the module of generators. -/
theorem projective_term [Module.Projective S₀ᵐᵒᵖ W] : Projective (term G W d) := by
  constructor
  intro M N g E hE
  let e : rightPiece G M d →ₗ[S₀ᵐᵒᵖ] rightPiece G N d :=
    { toFun := fun x => ⟨E.hom x.val, GradedModuleCat.map_mem E x.prop⟩
      map_add' := fun x y => Subtype.ext (map_add E.hom x.val y.val)
      map_smul' := fun b x => Subtype.ext (E.hom.map_smul (op b.unop.val) x.val) }
  have he : Function.Surjective e := by
    intro y
    obtain ⟨x, hx, h⟩ := exists_mem_piece_of_surjective E
      ((GradedModuleCat.epi_iff_surjective E).1 hE) d y.prop
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  obtain ⟨f, hf⟩ := Module.projective_lifting_property e
    ((evalAtUnit G W d g).codRestrict (rightPiece G N d) (evalAtUnit_mem G W d g)) he
  have hf' (w : W) : ((rightPiece G M d).subtype.comp f) w ∈ M.grading.piece d := (f w).prop
  refine ⟨extendHom G W d _ hf', evalAtUnit_injective G W d ?_⟩
  apply LinearMap.ext
  intro w
  rw [evalAtUnit_apply, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    ← evalAtUnit_apply, evalAtUnit_extendHom]
  exact congrArg Subtype.val (LinearMap.congr_fun hf w)

end RightInduced

end TauCeti.InternalGrading
