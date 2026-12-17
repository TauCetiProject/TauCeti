/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Induced.Projective
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian

/-!
# The presentation induced by a homogeneous component

For a graded right module `N` generated in degree `d`, the action map from the
shifted induced module `N_d ⊗_{A₀} A` is surjective and injective in degree `d`.
These are the maps used to construct successive syzygies of the right augmentation.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite GradedModuleCat CategoryTheory BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower
local notation "S₀" => G.piece 0

variable (N : GradedModuleCat.{max u w} G.opposite.piece) (d : ℤ)

/-- Evaluation of the induced module on the given homogeneous generators. -/
def cover : term G (rightPiece G N d) d ⟶ N :=
  extendHom G _ d (rightPiece G N d).subtype fun w => w.prop

-- Ignore the bundled tensor carrier when indexing this rule across imports.
/-- Evaluation of a pure tensor multiplies its suffix on the right. -/
@[simp] theorem cover_tmul (w : rightPiece G N d) (a : A) :
    DFunLike.coe (F := no_index _) (α := no_index _) (cover G N d).hom (tmul k S₀ w a) =
      op a • w.val :=
  extendHom_tmul G _ d _ _ w a

/-- On the bottom component the cover recovers the element indexing the generator. -/
theorem cover_bottom (w : rightPiece G N d) :
    (cover G N d).hom (bottomEquiv G _ d w).val = w.val := by
  rw [bottomEquiv_val, cover_tmul, op_one, one_smul]

/-- The cover is injective on its generating weight. -/
theorem cover_injOn :
    Set.InjOn (cover G N d).hom ((term G (rightPiece G N d) d).grading.piece d) := by
  intro x hx y hy he
  obtain ⟨a, ha⟩ := (bottomEquiv G (rightPiece G N d) d).surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := (bottomEquiv G (rightPiece G N d) d).surjective ⟨y, hy⟩
  have hab : a = b := Subtype.ext <| by
    rw [← cover_bottom G N d a, ← cover_bottom G N d b, ha, hb]
    exact he
  subst b
  exact congrArg Subtype.val (ha.symm.trans hb)

/-- Generation in weight `d` gives surjectivity on the whole module. -/
theorem epi_cover (hg : N.grading.IsGeneratedInDegree Aᵐᵒᵖ d) : Epi (cover G N d) := by
  apply (GradedModuleCat.epi_iff_surjective _).2
  apply LinearMap.range_eq_top.1
  apply top_unique
  intro x _
  refine (Submodule.span_le.2 ?_) ((isGeneratedInDegree_iff _ _).1 hg x)
  intro y hy
  exact ⟨(bottomEquiv G _ d (⟨y, hy⟩ : rightPiece G N d)).val, cover_bottom G N d _⟩

/-- The kernel inclusion followed by the evaluation map of the induced module. -/
abbrev presentation := ShortComplex.mk (kernelι (cover G N d)) (cover G N d) (kernelι_comp _)

end TauCeti.InternalGrading.RightInduced
