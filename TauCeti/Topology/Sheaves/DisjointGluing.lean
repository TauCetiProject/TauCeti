/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Gluing sections of sheaves on disjoint opens

Sections of a sheaf with values in a concrete category on two disjoint open sets glue to a section
on their union, provided the forgetful functor preserves binary products. There is no compatibility
condition on the intersection: the sections over the empty open form a terminal object, so the
sections over the union form the binary product of those over the two opens, and the forgetful
functor sends this product to the product of the underlying types. The hypothesis holds in
particular for sheaves of commutative rings.

For sheaves of sets the same holds for any family of pairwise disjoint opens
(`TopCat.Presheaf.IsSheaf.exists_isGluing_of_pairwise_disjoint`): a family of sections over them
is automatically compatible, because there is a unique section over the empty open.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe w

namespace TopCat.Sheaf

variable {X : TopCat.{w}}

/-- Sections of a sheaf with values in a concrete category on two disjoint opens glue to a section
on their union, assuming that the forgetful functor preserves binary products. -/
theorem exists_section_sup_of_disjoint {C : Type*} [Category* C] {FC : C → C → Type*}
    {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfShape (Discrete WalkingPair) (CategoryTheory.forget C)]
    (F : X.Sheaf C) {A B : Opens X} (hAB : Disjoint A B) (σ : ToType (F.obj.obj (op A)))
    (ρ : ToType (F.obj.obj (op B))) :
    ∃ τ : ToType (F.obj.obj (op (A ⊔ B))),
      F.obj.map (homOfLE le_sup_left).op τ = σ ∧ F.obj.map (homOfLE le_sup_right).op τ = ρ := by
  have hprod := F.isProductOfDisjoint A B hAB.eq_bot
  have hl := mapIsLimitOfPreservesOfIsLimit (CategoryTheory.forget C) _ _ hprod
  have h₁ := BinaryFan.IsLimit.lift_fst hl (↾fun _ : PUnit => σ) (↾fun _ : PUnit => ρ)
  have h₂ := BinaryFan.IsLimit.lift_snd hl (↾fun _ : PUnit => σ) (↾fun _ : PUnit => ρ)
  exact ⟨BinaryFan.IsLimit.lift hl (↾fun _ : PUnit => σ) (↾fun _ : PUnit => ρ) PUnit.unit,
    ConcreteCategory.congr_hom h₁ PUnit.unit, ConcreteCategory.congr_hom h₂ PUnit.unit⟩

end TopCat.Sheaf

namespace TopCat.Presheaf

variable {X : TopCat.{w}}

/-- Sections of a sheaf of sets on pairwise disjoint opens glue to a section on their union. There
is no compatibility condition, since a sheaf of sets has a unique section over the empty open. -/
theorem IsSheaf.exists_isGluing_of_pairwise_disjoint {H : X.Presheaf (Type*)} (hH : H.IsSheaf)
    {ι : Type*} {W : ι → Opens X} (hW : _root_.Pairwise (Function.onFun Disjoint W))
    (sf : ∀ i, H.obj (op (W i))) :
    ∃ s : H.obj (op (iSup W)), IsGluing H W sf s := by
  refine (hH.isSheafUniqueGluing_types sf fun i j ↦ ?_).exists
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · exact (Types.isTerminalEquivUnique _ (TopCat.Sheaf.isTerminalOfEqEmpty ⟨H, hH⟩
      (disjoint_iff.1 (hW hij)))).instSubsingleton.elim _ _

end TopCat.Presheaf
