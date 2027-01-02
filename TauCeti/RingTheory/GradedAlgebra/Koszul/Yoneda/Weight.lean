/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Weight.Exact
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Tower
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Exactness of the transposed Koszul differentials in each weight

The map from one induced term to its predecessor factors through the intervening
syzygy by a cover followed by a kernel inclusion. Applying Hom to one weight reverses
this factorization. The resulting sequence is exact in every positive position, and
its first map is injective away from weight zero. Taking the regular right module
as target with its commuting left action gives the left-linear dual sequences
used to construct a linear resolution over the quadratic dual.

Adapted from the unpublished `KoszulInducedWeightExact.lean` and
`KoszulDualWeightBoundary.lean` by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory GradedModuleCat
open scoped DegreeZeroRight

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]

local notation "S₀" => G.piece 0
local notation "T" => tower G h

variable (R Q : Type*) [Semiring R] [AddCommMonoid Q] [Module (G.piece 0)ᵐᵒᵖ Q]
    [Module R Q] [SMulCommClass (G.piece 0)ᵐᵒᵖ R Q]

/-- At every stage, applying Hom to one weight of the presentation gives a short exact
sequence with the arrows reversed. -/
theorem lcomp_weightMap_presentation_shortExact (n : ℕ) (j : ℤ) :
    let π := (T n).cover G
    Function.Injective ((weightMap G π j).lcomp R Q) ∧
      Function.Exact ((weightMap G π j).lcomp R Q) ((weightMap G (kernelι π) j).lcomp R Q) ∧
      Function.Surjective ((weightMap G (kernelι π) j).lcomp R Q) := by
  let := Module.projective_of_isSemisimpleRing (R := S₀ᵐᵒᵖ) (M := rightPiece G (T n).obj j)
  exact lcomp_weightMap_shortExact G R Q ((T n).shortExact G) j

/-- Precomposition by the first differential is injective outside the weight
supporting the augmentation module. -/
theorem injective_lcomp_weightMap_cover_kernelι_zero (j : ℤ) (hj : j ≠ 0) :
    Function.Injective
      ((weightMap G ((T 1).cover G ≫ kernelι ((T 0).cover G)) j).lcomp R Q) := by
  -- The middle object (T 1).obj is the kernel of the initial cover only after
  -- unfolding tower and Stage.next, so rw cannot match the composite directly.
  erw [lcomp_weightMap_comp, LinearMap.coe_comp]
  apply (lcomp_weightMap_presentation_shortExact G h R Q 1 j).1.comp
  apply LinearMap.lcomp_injective_of_surjective
  intro x
  apply (mem_range_weightMap_iff G (kernelι ((T 0).cover G)) j x).mpr
  have he := GradedModuleCat.exact_iff.mp ((T 0).shortExact G).exact
  apply (he x.val).mp
  apply (Submodule.eq_bot_iff _).mp (G.rightAugmentationModule_piece_eq_bot
    h.piece_eq_bot_of_neg hj)
  exact GradedModuleCat.map_mem ((T 0).cover G) (p := j) x.prop

/-- In every weight the transposed differentials are exact at every positive position.
The middle term here is Hom from the weight-`j` part of the induced term in degree `n+1`. -/
theorem exact_lcomp_weightMap_cover_kernelι (n : ℕ) (j : ℤ) :
    Function.Exact
      ((weightMap G ((T (n + 1)).cover G ≫ kernelι ((T n).cover G)) j).lcomp R Q)
      ((weightMap G ((T (n + 2)).cover G ≫ kernelι ((T (n + 1)).cover G)) j).lcomp R Q) := by
  have hi := (lcomp_weightMap_presentation_shortExact G h R Q (n + 2) j).1
  have he := (lcomp_weightMap_presentation_shortExact G h R Q (n + 1) j).2.1
  have hs := (lcomp_weightMap_presentation_shortExact G h R Q n j).2.2
  -- At both stages erw unfolds tower and Stage.next to identify the next
  -- syzygy with the kernel object in the domain of the inclusion.
  erw [lcomp_weightMap_comp, lcomp_weightMap_comp]
  exact hi.comp_exact_iff_exact.mpr (hs.comp_exact_iff_exact.mpr he)

end TauCeti.InternalGrading.RightInduced
