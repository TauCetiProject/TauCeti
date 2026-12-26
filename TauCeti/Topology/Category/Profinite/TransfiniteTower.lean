/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Category.Profinite.Basic
public import TauCeti.CategoryTheory.MorphismProperty.SplitTransfinite

/-!
# Transfinite towers of profinite sets split

A *step* is a continuous map of profinite sets which is a pullback of a surjection of finite sets.
A transfinite tower of steps is a map whose opposite is a transfinite composition of opposites of
steps. Every such tower has a continuous section. This is the splitting statement behind the
corrected covering condition for the pro-étale site: a continuous open surjection of profinite sets
need not have a continuous section, but a tower does.

## Main definitions

* `Profinite.finiteSurjPullbacks`: the pullbacks of surjections of finite sets.

## Main results

* `Profinite.exists_section_of_transfiniteTower`: a transfinite tower of steps has a section.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties: Corrigendum*, item (1).
-/

public section

universe w u

open CategoryTheory MorphismProperty

namespace Profinite

/-- The pullbacks of surjections of finite sets, as a class of morphisms of profinite sets. These
are the steps of a transfinite tower. -/
def finiteSurjPullbacks : MorphismProperty Profinite.{u} :=
  MorphismProperty.pullbacks
    fun (X Y : Profinite.{u}) (f : X ⟶ Y) => Finite X ∧ Finite Y ∧ Function.Surjective f

/-- A map is a step if and only if it is a pullback of a surjection of finite sets. -/
theorem finiteSurjPullbacks_eq :
    finiteSurjPullbacks.{u} =
      MorphismProperty.pullbacks
        fun (X Y : Profinite.{u}) (f : X ⟶ Y) => Finite X ∧ Finite Y ∧ Function.Surjective f :=
  (rfl)

/-- A surjection of finite sets is a step. -/
theorem finiteSurjPullbacks_of_surjective {X Y : Profinite.{u}} [Finite X] [Finite Y] (f : X ⟶ Y)
    (hf : Function.Surjective f) : finiteSurjPullbacks f :=
  le_pullbacks _ _ ⟨inferInstance, inferInstance, hf⟩

/-- Pullbacks of steps are steps. -/
instance : finiteSurjPullbacks.{u}.IsStableUnderBaseChange where
  of_isPullback sq := fun ⟨X, Y, p, _, _, hp, sq₀⟩ =>
    ⟨X, Y, p, _, _, hp, sq.paste_horiz sq₀⟩

/-- Every step has a continuous section. -/
theorem finiteSurjPullbacks_le_splitEpimorphisms :
    finiteSurjPullbacks.{u} ≤ splitEpimorphisms Profinite.{u} := by
  intro A B q ⟨X, Y, p, f, g, ⟨_, _, hp⟩, sq⟩
  have : IsSplitEpi p := IsSplitEpi.mk'
    ⟨CompHausLike.ofHom _ ⟨Function.surjInv hp, continuous_of_discreteTopology⟩, by
      ext y
      exact Function.surjInv_eq hp y⟩
  exact IsSplitEpi.mk' ⟨sq.lift (g ≫ section_ p) (𝟙 B) (by simp), sq.lift_snd _ _ _⟩

/-- A transfinite tower of pullbacks of surjections of finite sets has a continuous section. -/
theorem exists_section_of_transfiniteTower {S S' : Profinite.{u}} (f : S ⟶ S')
    (hf : transfiniteCompositions.{w} finiteSurjPullbacks.op f.op) :
    ∃ s : S' ⟶ S, s ≫ f = 𝟙 S' := by
  have := isSplitEpi_of_transfiniteCompositions_op finiteSurjPullbacks_le_splitEpimorphisms hf
  exact ⟨section_ f, IsSplitEpi.id f⟩

end Profinite
