/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.Topology.Category.Profinite.Basic
import TauCeti.CategoryTheory.MorphismProperty.SplitTransfinite
import TauCeti.Topology.Algebra.GroupAction.Orbit.ProfiniteSection

/-!
# Towers of profinite `G`-sets split over free ones

Let `G` be a profinite group. A profinite `G`-set is an object of Mathlib's
`ContAction Profinite G`. A *step* is a `G`-map which is a pullback of a surjection of finite
`G`-sets, and a tower is a map whose opposite is a transfinite composition of opposites of steps.
This module shows that maps from a free profinite `G`-set lift along towers. So a tower over a free
profinite `G`-set has a `G`-equivariant continuous section. This is used to show that sections over
a free profinite `G`-set are an exact functor of the abelian sheaf.

## Main definitions

* `ProfiniteGSet.surjPullbacks`: the pullbacks of surjections of finite `G`-sets.

## Main results

* `ProfiniteGSet.exists_lift_of_transfiniteTower`: for a profinite group `G`, every `G`-map from a
  free profinite `G`-set to the base of a tower lifts to the top.
* `ProfiniteGSet.exists_section_of_transfiniteTower`: for a profinite group `G`, a tower over a free
  profinite `G`-set has a section in the category of profinite `G`-sets.

For the trivial group, the second result is `Profinite.exists_section_of_transfiniteTower`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 3.7(ii).
* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties: Corrigendum*, item (1).
-/

public section

universe w u v

open CategoryTheory MorphismProperty

namespace ProfiniteGSet

variable (G : Type v) [Group G] [TopologicalSpace G]

-- An abbreviation, as `Profinite.finiteSurjPullbacks`, so that the lemmas and instances about
-- `MorphismProperty.pullbacks` apply to it.
/-- The pullbacks of surjections of finite `G`-sets, as a class of morphisms of profinite `G`-sets.
These are the steps of a transfinite tower. -/
abbrev surjPullbacks : MorphismProperty (ContAction Profinite.{u} G) :=
  MorphismProperty.pullbacks fun (X Y : ContAction Profinite.{u} G) (f : X ⟶ Y) =>
    Finite X.obj.V ∧ Finite Y.obj.V ∧ Function.Surjective f.hom.hom

variable {G}

/-- A surjection of finite `G`-sets is a step. -/
theorem surjPullbacks_of_surjective {X Y : ContAction Profinite.{u} G} [Finite X.obj.V]
    [Finite Y.obj.V] (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom) : surjPullbacks G f :=
  le_pullbacks _ _ ⟨inferInstance, inferInstance, hf⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {P : ContAction Profinite.{u} G} [IsCancelSMul G ((forget₂ _ TopCat).obj P.obj)]

/-- A `G`-map from a free profinite `G`-set to a finite `G`-set lifts along surjections of finite
`G`-sets. -/
private theorem exists_lift_of_surjective {X Y : ContAction Profinite.{u} G} [Finite Y.obj.V]
    (p : X ⟶ Y) (hp : Function.Surjective p.hom.hom) (g : P ⟶ Y) : ∃ l : P ⟶ X, l ≫ p = g := by
  have : ContinuousSMul G ((forget₂ _ TopCat).obj P.obj) := P.property
  have : ContinuousSMul G ((forget₂ _ TopCat).obj X.obj) := X.property
  have : CompactSpace ((forget₂ _ TopCat).obj P.obj) := inferInstanceAs (CompactSpace P.obj.V)
  have : T2Space ((forget₂ _ TopCat).obj P.obj) := inferInstanceAs (T2Space P.obj.V)
  have : TotallyDisconnectedSpace ((forget₂ _ TopCat).obj P.obj) :=
    inferInstanceAs (TotallyDisconnectedSpace P.obj.V)
  have : DiscreteTopology ((forget₂ _ TopCat).obj Y.obj) :=
    inferInstanceAs (DiscreteTopology Y.obj.V)
  let toHom {A B : ContAction Profinite.{u} G} (f : A ⟶ B) :
      MulActionHom (id : G → G) ((forget₂ _ TopCat).obj A.obj) ((forget₂ _ TopCat).obj B.obj) :=
    ⟨f.hom.hom, fun a x => ConcreteCategory.congr_hom (f.hom.comm a) x⟩
  obtain ⟨l, hl, hlp⟩ := (toHom p).exists_continuous_comp_eq hp (toHom g)
    g.hom.hom.hom.hom.continuous
  refine ⟨ObjectProperty.homMk ⟨CompHausLike.ofHom _ ⟨l, hl⟩, fun a => ?_⟩, ?_⟩
  · ext x
    exact l.map_smul a x
  · ext x
    exact DFunLike.congr_fun hlp x

/-- **Free profinite `G`-sets lift along towers.** Let `G` be a profinite group, and let `f` be a
transfinite tower of pullbacks of surjections of finite `G`-sets. Then every map from a free
profinite `G`-set to the target of `f` lifts to the source of `f`. -/
theorem exists_lift_of_transfiniteTower {S S' : ContAction Profinite.{u} G} (f : S ⟶ S')
    (hf : transfiniteCompositions.{w} (surjPullbacks G).op f.op) (g : P ⟶ S') :
    ∃ l : P ⟶ S, l ≫ f = g := by
  refine exists_lift_of_transfiniteCompositions_op (fun A B q hq h => ?_) hf g
  obtain ⟨X, Y, p, a, b, ⟨_, _, hp⟩, sq⟩ := hq
  obtain ⟨l, hl⟩ := exists_lift_of_surjective p hp (h ≫ b)
  exact ⟨sq.lift l h hl, sq.lift_snd _ _ _⟩

/-- **Towers over free profinite `G`-sets split.** Let `G` be a profinite group. A transfinite tower
of pullbacks of surjections of finite `G`-sets over a free profinite `G`-set has a continuous
`G`-equivariant section. -/
theorem exists_section_of_transfiniteTower {S : ContAction Profinite.{u} G} (f : S ⟶ P)
    (hf : transfiniteCompositions.{w} (surjPullbacks G).op f.op) : ∃ s : P ⟶ S, s ≫ f = 𝟙 P :=
  exists_lift_of_transfiniteTower f hf (𝟙 P)

end ProfiniteGSet
