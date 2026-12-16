/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Syzygy
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Lifting first-letter maps for the second Yoneda boundary

The lifting property of `firstLetterModule` splits extensions by modules vanishing in
degree one. If the first presentation is surjective, second-syzygy representatives exist
for targets with zero degree-one component. For a nonnegative grading this includes
the augmentation module shifted by two.

This module builds on an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower

local notation "C" => GradedModuleCat G.opposite.piece

/-- Extensions of the first-letter module by a module vanishing in degree one split. -/
theorem firstLetterModule_ext_one_eq_zero [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (Y : C) (hY : Y.grading.piece 1 = ⊥) (e : Ext.{w} G.firstLetterModule Y 1) : e = 0 := by
  let P := Classical.choice (EnoughProjectives.presentation G.firstLetterModule)
  have hP : (ShortComplex.mk (Limits.kernel.ι P.f) P.f (Limits.kernel.condition P.f)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel P.f)
  obtain ⟨E, i, p, hip, hT, rfl⟩ := hP.exists_extClass_eq Y e
  exact hT.extClass_eq_zero_iff_exists_section.2 (G.firstLetterModule_lift hT hY (𝟙 _))

/-- Every two-extension with target vanishing in degree one has a second-syzygy representative. -/
theorem secondBoundary_surjective [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    [Epi G.firstPresentationMap]
    (Y : C) (hY : Y.grading.piece 1 = ⊥) : Function.Surjective (G.secondBoundary Y) := by
  intro e
  obtain ⟨x, rfl⟩ := (G.rightSyzygyExtEquiv Y 0).surjective e
  obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ G.firstSyzygySequence_shortExact Y x
    (G.firstLetterModule_ext_one_eq_zero Y hY _) (n₀ := 0) rfl
  refine ⟨Ext.linearEquiv₀ (R := k) f, ?_⟩
  rw [G.secondBoundary_apply, homBoundary_apply, Ext.mk₀_linearEquiv₀_apply, hf]

end TauCeti.InternalGrading
