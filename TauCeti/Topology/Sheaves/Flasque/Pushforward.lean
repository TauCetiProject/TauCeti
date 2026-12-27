/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.Topology.Sheaves.ClosedEmbedding
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Flasque.Locality
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Cohomology.DirectImage
import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
# Acyclic sheaves for direct images

Let `f : X ⟶ Y` be a continuous map and let `B` be a basis of `Y`. A sheaf of abelian groups on `X`
without higher cohomology on the preimages of the members of `B` is right acyclic for the direct
image functor `f_*`. Indeed these sheaves form a class adapted to `f_*`: it contains the injective
sheaves, it is closed under cokernels of monomorphisms, and `f_*` keeps a short exact sequence with
first term in the class exact.

Flasque sheaves have this property for every `f`. Hence bounded below complexes of flasque sheaves
compute the bounded below right derived functor of `f_*`. No hypothesis is made on the spaces or on
`f`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.map_pushforward_of_isFlasque`: the direct image of a short
  exact sequence with flasque first term is short exact.
* `TauCeti.Topology.isRightAcyclic_pushforward_of_isBasis`: a sheaf without higher cohomology on the
  preimages of a basis of `Y` is right acyclic for `f_*`.
* `TauCeti.Topology.isIso_rightDerivedFunctorPlusUnit_app_pushforward_of_isFlasque`: for a bounded
  below complex `K` of flasque sheaves, `f_* K ⟶ Rf_* K` is an isomorphism.
* `TauCeti.Topology.isRightAcyclic_pushforward_of_isFlasque`: flasque sheaves are right acyclic for
  `f_*`.

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.5 (tag 09T0), and Derived Categories,
  Lemma 13.16.7 (tag 015E).
-/

public section

open CategoryTheory CategoryTheory.Sheaf TopologicalSpace

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The direct image of a short exact sequence of abelian sheaves with flasque first term is short
exact. -/
theorem CategoryTheory.ShortComplex.ShortExact.map_pushforward_of_isFlasque
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact)
    [TopCat.Presheaf.IsFlasque S.X₁.obj] :
    (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)).ShortExact :=
  have hB : Opens.IsBasis (Set.univ : Set (Opens Y)) :=
    Opens.isBasis_iff_cover.2 fun U ↦ ⟨{U}, Set.subset_univ _, sSup_singleton.symm⟩
  TauCeti.Topology.shortExact_map_pushforward f hB hS fun _ _ ↦ inferInstance

namespace TauCeti.Topology

variable [HasDerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)]
  [HasDerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} Y)]

/-- **Sheaves without higher cohomology on the preimages of a basis are acyclic for direct images.**
Let `F` be a sheaf of abelian groups on `X` whose cohomology in positive degrees vanishes on the
preimages under `f` of the members of a basis of `Y`. Then `F` is right acyclic for `f_*`. -/
theorem isRightAcyclic_pushforward_of_isBasis {B : Set (Opens Y)} (hB : Opens.IsBasis B)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hF : ∀ V ∈ B, ∀ j, Subsingleton (Sheaf.H'.{u} F (j + 1) ((Opens.map f).obj V))) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAcyclic F := by
  let P : ObjectProperty (TopCat.Sheaf AddCommGrpCat.{u} X) := fun G ↦
    ∀ V ∈ B, ∀ j, Subsingleton (Sheaf.H'.{u} G (j + 1) ((Opens.map f).obj V))
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h V hV j ↦
    have := h V hV j
    ((((cohomologyPresheafFunctor (Opens.grothendieckTopology X) (j + 1)).mapIso e).app
      (Opposite.op ((Opens.map f).obj V))).addCommGroupIsoToAddEquiv).symm.toEquiv.subsingleton⟩
  exact Functor.isRightAcyclic_of_prop _ P
    (fun S hS h₁ h₂ V hV j ↦ H'.subsingleton_X₃ hS _ _ (h₂ V hV j) (h₁ V hV (j + 1)))
    (fun S hS h₁ _ ↦ shortExact_map_pushforward f hB hS fun V hV ↦ h₁ V hV 0)
    (fun G _ V _ j ↦
      have := isFlasque_of_injective G
      inferInstance) hF

/-- A flasque sheaf of abelian groups is right acyclic for the direct image functor. -/
theorem isRightAcyclic_pushforward_of_isFlasque (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    [TopCat.Presheaf.IsFlasque F.obj] :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAcyclic F :=
  isRightAcyclic_pushforward_of_isBasis f (B := Set.univ)
    (Opens.isBasis_iff_cover.2 fun U ↦ ⟨{U}, Set.subset_univ _, sSup_singleton.symm⟩) F
    fun _ _ _ ↦ inferInstance

/-- **Bounded below flasque complexes compute derived direct images.** For a bounded below complex
`K` of flasque sheaves of abelian groups on `X`, the natural map `f_* K ⟶ Rf_* K` is an isomorphism
in the bounded below derived category of sheaves on `Y`. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_pushforward_of_isFlasque
    (K : CochainComplex.Plus (TopCat.Sheaf AddCommGrpCat.{u} X))
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj) :
    IsIso ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).rightDerivedFunctorPlusUnit.app K) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic _ K fun n ↦
    have := hK n
    isRightAcyclic_pushforward_of_isFlasque f (K.obj.X n)

end TauCeti.Topology
