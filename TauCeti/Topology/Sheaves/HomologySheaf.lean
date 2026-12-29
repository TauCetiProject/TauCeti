/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Constructible
public import TauCeti.Topology.Sheaves.PerfectConstructible
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Topology.Sheaves.Functors

/-!
# Cohomology sheaves of perfect-constructible complexes

Let `Λ` be a left noetherian ring and `X` a topological space in the same universe.

* `DerivedCategory.IsPerfectConstant.isFiniteConstant_homology`: the cohomology sheaves
  of a perfect-constant complex of sheaves of `Λ`-modules on `X` are finite constant.
* `DerivedCategory.IsPerfectConstructible.isConstructible_homology`: the cohomology sheaves
  of a perfect-constructible complex are constructible on the same stratification.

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

/-- Over a left noetherian ring, each cohomology sheaf of a perfect-constructible complex
is constructible, witnessed by the same stratification. -/
theorem IsPerfectConstructible.isConstructible_homology [IsNoetherianRing Λ]
    [∀ s : Set X, HasDerivedCategory.{w''} ((TopCat.of s).Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstructible K) (n : ℤ) :
    ((homologyFunctor _ n).obj K).IsConstructible := by
  apply TopCat.Sheaf.isConstructible_def.mpr
  refine (isPerfectConstructible_def.mp hK).mono fun s hs ↦ ?_
  apply isFiniteConstantOn_iff.mpr
  apply isFiniteConstant_iff.mp
  let j : TopCat.of s ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal s)
  let F := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) j
  let : F.Additive := TopCat.Sheaf.pullback_additive (ModuleCat.{u} Λ) j
  let : Limits.PreservesFiniteLimits F :=
    TopCat.Sheaf.preservesFiniteLimits_pullback (ModuleCat.{u} Λ) j
  let : F.IsLeftAdjoint := (pullbackPushforwardAdjunction (ModuleCat.{u} Λ) j).isLeftAdjoint
  have e := (F.mapDerivedCategoryCompHomologyFunctorIso.{w, w''} n).app K
  exact ((isPerfectConstantOn_iff.mp hs).isFiniteConstant_homology n).of_iso e

end DerivedCategory
