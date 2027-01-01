/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Weight.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
import TauCeti.LinearAlgebra.Exact

/-!
# Exactness on the weights of right modules

The map on weight `j` is right linear over the degree-zero ring. Its image is the weight-`j`
part of the image of the original map. Since kernels and images are homogeneous, all weights
together detect exactness. With projective quotient in a given weight, taking Hom from the
three components into a fixed right module gives a short exact sequence in reverse order.
Its maps are linear over any semiring acting on the target and commuting with the right action.

Adapted from the unpublished `KoszulInducedWeightExact.lean` and `KoszulHomogeneousExact.lean`
by The Tau Ceti contributors. The duality step uses `Function.Exact.lcomp_of_surjective`
and `LinearMap.lcomp_surjective_of_exact_of_projective`.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    {X Y Z : GradedModuleCat.{w} G.opposite.piece}

local notation "S₀" => G.piece 0

/-- Exactness of graded right modules is equivalent to exactness on each weight. -/
theorem exact_iff_weightMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Exact f.hom g.hom ↔ ∀ j, Function.Exact (weightMap G f j) (weightMap G g j) := by
  have he (j : ℤ) (y : rightPiece G Y j) :
      weightMap G g j y = 0 ↔ g.hom y.val = 0 := by
    rw [← Subtype.coe_inj, weightMap_val, Submodule.coe_zero]
  constructor
  · intro h j y
    rw [he, mem_range_weightMap_iff]
    exact h y.val
  · intro h
    apply LinearMap.exact_iff.mpr
    apply _root_.DirectSum.AddSubmonoidClass.IsHomogeneous.ext
      g.isHomogeneous.isHomogeneous_ker f.isHomogeneous.isHomogeneous_range
    intro j y hy
    have hj := h j ⟨y, hy⟩
    rw [he, mem_range_weightMap_iff] at hj
    exact hj

variable (R Q : Type*) [Semiring R] [AddCommMonoid Q] [Module (G.piece 0)ᵐᵒᵖ Q]
    [Module R Q] [SMulCommClass (G.piece 0)ᵐᵒᵖ R Q]

/-- Precomposition on a fixed weight reverses composition. -/
theorem lcomp_weightMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) :
    (weightMap G (f ≫ g) j).lcomp R Q =
      ((weightMap G f j).lcomp R Q).comp ((weightMap G g j).lcomp R Q) := by
  ext φ x
  rw [weightMap_comp, LinearMap.lcomp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.lcomp_apply, LinearMap.lcomp_apply]

/-- The projectivity of the quotient in weight `j` suffices to obtain a short exact
sequence of Hom spaces in that weight. -/
theorem lcomp_weightMap_shortExact
    {S : ShortComplex (GradedModuleCat.{w} G.opposite.piece)} (hS : S.ShortExact)
    (j : ℤ) [Module.Projective S₀ᵐᵒᵖ (rightPiece G S.X₃ j)] :
    Function.Injective ((weightMap G S.g j).lcomp R Q) ∧
      Function.Exact ((weightMap G S.g j).lcomp R Q) ((weightMap G S.f j).lcomp R Q) ∧
      Function.Surjective ((weightMap G S.f j).lcomp R Q) := by
  have hi := weightMap_injective G S.f j ((GradedModuleCat.mono_iff_injective _).mp hS.mono_f)
  have he := (exact_iff_weightMap G S.f S.g).mp (GradedModuleCat.exact_iff.mp hS.exact) j
  have hs := weightMap_surjective G S.g j ((GradedModuleCat.epi_iff_surjective _).mp hS.epi_g)
  refine ⟨LinearMap.lcomp_injective_of_surjective _ hs, ?_, ?_⟩
  · apply Function.Exact.lcomp_of_surjective (R := S₀ᵐᵒᵖ) (T := R)
      (M₁ := rightPiece G S.X₁ j) (M₂ := rightPiece G S.X₂ j) (M₃ := rightPiece G S.X₃ j)
      (f := weightMap G S.f j) (g := weightMap G S.g j) Q
    · exact he
    · exact hs
  apply LinearMap.lcomp_surjective_of_exact_of_projective (R := S₀ᵐᵒᵖ) (T := R)
    (M := rightPiece G S.X₁ j) (N := rightPiece G S.X₂ j) (P := rightPiece G S.X₃ j)
    (f := weightMap G S.f j) (g := weightMap G S.g j) Q
  · exact hi
  · exact he
  · exact hs

end TauCeti.InternalGrading.RightInduced
