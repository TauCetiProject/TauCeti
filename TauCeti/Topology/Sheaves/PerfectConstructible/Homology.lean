/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Constructible.Basic
public import TauCeti.Topology.Sheaves.PerfectConstructible.Basic
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Topology.Sheaves.Functors

/-!
# Cohomology sheaves of perfect-constructible complexes

Let `Λ` be a left noetherian ring and `X` a topological space in the same universe.

* `DerivedCategory.IsPerfectConstant.isFiniteConstant_homology`: the cohomology sheaves
  of a perfect-constant complex of sheaves of `Λ`-modules on `X` are finite constant.
* `DerivedCategory.IsPerfectConstantOn.isFiniteConstantOn_homology`: on any subset where
  the complex is perfect-constant, each cohomology sheaf is finite constant. Thus every
  stratum of a given witnessing stratification works in all degrees.
* `DerivedCategory.IsPerfectConstructible.isConstructible_homology`: the cohomology sheaves
  of a perfect-constructible complex are constructible.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Proposition 20.12,
  (i) ⇒ (ii), for the corresponding assertion about cohomology sheaves on small v-stacks.
-/

public section

open CategoryTheory TopologicalSpace TopCat TopCat.Sheaf

universe w w' w'' u

namespace DerivedCategory

variable {Λ : Type u} [Ring Λ] {X : TopCat.{u}} [HasDerivedCategory.{w'} (ModuleCat.{u} Λ)]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} Λ))]
  {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}

/-- Over a left noetherian ring, each cohomology sheaf of a perfect-constant complex
is constant with finitely generated value. -/
theorem IsPerfectConstant.isFiniteConstant_homology [IsNoetherianRing Λ]
    (hK : IsPerfectConstant K) (n : ℤ) :
    ((homologyFunctor _ n).obj K).IsFiniteConstant := by
  obtain ⟨P, hP, ⟨e⟩⟩ := isPerfectConstant_iff.mp hK
  apply isFiniteConstant_iff.mpr
  exact ⟨_, hP.moduleFinite_homology n, ⟨(homologyFunctor _ n).mapIso e.symm ≪≫
    ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso n).app P⟩⟩

/-- Over a left noetherian ring, if a complex is perfect-constant on a subset `Z`,
each of its cohomology sheaves is finite constant on `Z`. -/
theorem IsPerfectConstantOn.isFiniteConstantOn_homology [IsNoetherianRing Λ] {Z : Set X}
    [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstantOn K Z) (n : ℤ) :
    ((homologyFunctor _ n).obj K).IsFiniteConstantOn Z := by
  apply isFiniteConstantOn_iff.mpr
  apply isFiniteConstant_iff.mp
  let j : TopCat.of Z ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal Z)
  let F := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) j
  let : F.Additive := TopCat.Sheaf.pullback_additive (ModuleCat.{u} Λ) j
  let : Limits.PreservesFiniteLimits F :=
    TopCat.Sheaf.preservesFiniteLimits_pullback (ModuleCat.{u} Λ) j
  let : F.IsLeftAdjoint := (pullbackPushforwardAdjunction (ModuleCat.{u} Λ) j).isLeftAdjoint
  have e := (F.mapDerivedCategoryCompHomologyFunctorIso.{w, w''} n).app K
  exact ((isPerfectConstantOn_iff.mp hK).isFiniteConstant_homology n).of_iso e

/-- Over a left noetherian ring, each cohomology sheaf of a perfect-constructible complex
is constructible. For a prescribed stratum, see
`IsPerfectConstantOn.isFiniteConstantOn_homology`. -/
theorem IsPerfectConstructible.isConstructible_homology [IsNoetherianRing Λ]
    [∀ s : Set X, HasDerivedCategory.{w''} ((TopCat.of s).Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstructible K) (n : ℤ) :
    ((homologyFunctor _ n).obj K).IsConstructible :=
  TopCat.Sheaf.isConstructible_def.mpr <|
    (isPerfectConstructible_def.mp hK).mono fun _ h ↦ h.isFiniteConstantOn_homology n

end DerivedCategory
