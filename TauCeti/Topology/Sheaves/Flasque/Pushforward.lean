/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.Topology.Sheaves.ClosedEmbedding
public import TauCeti.Topology.Sheaves.Flasque.Locality
import TauCeti.Topology.Sheaves.Cohomology.DirectImage
import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
# Flasque sheaves are acyclic for direct images

Let `f : X ⟶ Y` be a continuous map. Flasque sheaves of abelian groups on `X` form a class adapted
to the direct image functor `f_*`: injective sheaves are flasque, the cokernel of a monomorphism
between flasque sheaves is flasque, and `f_*` keeps a short exact sequence with flasque first term
exact. Hence bounded below complexes of flasque sheaves compute the bounded below right derived
functor of `f_*`. No hypothesis is made on the spaces or on `f`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.map_pushforward_of_isFlasque`: the direct image of a short
  exact sequence with flasque first term is short exact.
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

/-- **Bounded below flasque complexes compute derived direct images.** For a bounded below complex
`K` of flasque sheaves of abelian groups on `X`, the natural map `f_* K ⟶ Rf_* K` is an isomorphism
in the bounded below derived category of sheaves on `Y`. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_pushforward_of_isFlasque
    (K : CochainComplex.Plus (TopCat.Sheaf AddCommGrpCat.{u} X))
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj) :
    IsIso ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).rightDerivedFunctorPlusUnit.app K) := by
  refine Functor.isIso_rightDerivedFunctorPlusUnit_app _ (isFlasque X _)
    (fun S hS h₁ h₂ ↦ ?_) (fun S hS h₁ _ ↦ ?_) (fun A _ ↦ isFlasque_iff.mpr inferInstance) K
    fun n ↦ isFlasque_iff.mpr (hK n)
  · have : TopCat.Sheaf.IsFlasque S.X₁ := isFlasque_iff.mp h₁
    have : TopCat.Sheaf.IsFlasque S.X₂ := isFlasque_iff.mp h₂
    exact isFlasque_iff.mpr (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS)
  · have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
    exact hS.map_pushforward_of_isFlasque f

/-- A flasque sheaf of abelian groups is right acyclic for the direct image functor. -/
theorem isRightAcyclic_pushforward_of_isFlasque (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    [TopCat.Presheaf.IsFlasque F.obj] :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAcyclic F := by
  refine (Functor.isRightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app_single _ F).2
    (isIso_rightDerivedFunctorPlusUnit_app_pushforward_of_isFlasque f _ fun n ↦ ?_)
  -- the terms of `F` placed in degree `0` are `F` and zero sheaves, which are injective
  by_cases hn : n = 0
  · subst hn
    exact isFlasque_iff.1 (ObjectProperty.prop_of_iso _
      (HomologicalComplex.singleObjXSelf _ 0 F).symm (isFlasque_iff.2 ‹_›))
  · have := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 F n hn).injective
    exact isFlasque_of_injective _

end TauCeti.Topology
