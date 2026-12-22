/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite.Graded
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.Basic

/-!
# Graded right Yoneda classes of arrows in a path algebra

An arrow from `i` to `j` gives a right extension from the vertex head at `j` to the shifted
head at `i`, by transport along the opposite-quiver equivalence. These heads are simple
over a field. For consecutive arrows the composable shifted product vanishes, with the
class of the later arrow applied first.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian _root_.Quiver

universe t t' u v w

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

local notation "G" => InternalGrading.ofDecomposition (integerGrade k Q)

/-- The right vertex head as a graded left module over the opposite path algebra, indexed
by the vertex in the original quiver. It is the right vertex simple over a field. -/
abbrev gradedRightVertexSimple (i : Q) :
    GradedModuleCat.{max u v w} (InternalGrading.opposite G).piece :=
  (gradedRightPathEquivalence k Q).functor.obj (gradedVertexSimple k Qᵒᵖ (Opposite.op i))

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Qᵒᵖ))]
  [HasExt.{t'} (GradedModuleCat.{max u v w}
    (InternalGrading.piece (InternalGrading.opposite
      (InternalGrading.ofDecomposition (integerGrade k Q)))))]

private def transportRightArrow (i j : Q) :
    Ext.{t} (gradedVertexSimple k Qᵒᵖ (Opposite.op j))
      ((gradedVertexSimple k Qᵒᵖ (Opposite.op i)).shiftObj 1) 1 ≃+
    Ext.{t'} (gradedRightVertexSimple k j) ((gradedRightVertexSimple k i).shiftObj 1) 1 := by
  let F : GradedModuleCat.{max u v w} (integerGrade k Qᵒᵖ) ≌ _ := gradedRightPathEquivalence k Q
  exact (F.extAddEquiv _ _ 1).trans (extAddEquivOfIso (Iso.refl _)
    (gradedRightPathShift k Q (gradedVertexSimple k Qᵒᵖ (Opposite.op i))) 1)

/-- An original arrow induces a class of internal and homological degree one on right modules. -/
def gradedRightArrowExtClass {i j : Q} [Finite ((l : Qᵒᵖ) × (Opposite.op j ⟶ l))]
    (a : i ⟶ j) :
    Ext.{t'} (gradedRightVertexSimple k j) ((gradedRightVertexSimple k i).shiftObj 1) 1 :=
  transportRightArrow k i j (gradedArrowExtClass k a.op)

/-- The right arrow class is the opposite-arrow class transported by the graded equivalence,
then identified with the shifted right vertex head. -/
theorem gradedRightArrowExtClass_eq_extAddEquiv {i j : Q}
    [Finite ((l : Qᵒᵖ) × (Opposite.op j ⟶ l))] (a : i ⟶ j) :
    gradedRightArrowExtClass k a =
      extAddEquivOfIso (Iso.refl _)
        (gradedRightPathShift k Q (gradedVertexSimple k Qᵒᵖ (Opposite.op i))) 1
          ((gradedRightPathEquivalence k Q).extAddEquiv _ _ 1 (gradedArrowExtClass k a.op)) :=
  (rfl)

/-- Each transferred right arrow class is nonzero over a nontrivial coefficient ring. -/
theorem gradedRightArrowExtClass_ne_zero [Nontrivial k] {i j : Q}
    [Finite ((l : Qᵒᵖ) × (Opposite.op j ⟶ l))] (a : i ⟶ j) :
    gradedRightArrowExtClass k a ≠ 0 :=
  fun he => gradedArrowExtClass_ne_zero k a.op ((transportRightArrow k i j).map_eq_zero_iff.1 he)

/-- For the full path algebra, the right class for the later arrow acts first. The shifted
class of the earlier arrow then gives a zero Yoneda product in degree two. -/
theorem gradedRightArrowExtClass_comp_mapExactFunctor_eq_zero {i j l : Q}
    [Finite ((m : Qᵒᵖ) × (Opposite.op j ⟶ m))]
    [Finite ((m : Qᵒᵖ) × (Opposite.op l ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (gradedRightArrowExtClass k b).comp ((gradedRightArrowExtClass k a).mapExactFunctor
      (GradedModuleCat.shift (InternalGrading.opposite G).piece).functor) (show 1 + 1 = 2 by rfl)
      = 0 := by
  let := ((gradedRightPathEquivalence k Q).hasProjectiveDimensionLT_functor_obj_iff
    (gradedVertexSimple k Qᵒᵖ (Opposite.op l)) 2).2
      (hasProjectiveDimensionLT_two_gradedVertexSimple k Qᵒᵖ (Opposite.op l))
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl

end TauCeti.PathAlgebra
