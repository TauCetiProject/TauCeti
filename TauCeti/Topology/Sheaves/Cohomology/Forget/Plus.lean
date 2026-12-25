/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Exact
public import TauCeti.Topology.Sheaves.Flasque.Resolution

/-!
# Bounded below derived global sections of module sheaves and of their underlying abelian sheaves

Let `R` be a ring and `X` a topological space. Write `U` for the functor forgetting the module
structure of a sheaf of `R`-modules on `X`, and `V` for the functor forgetting the module structure
of an `R`-module, both exact. A bounded below complex `K` of sheaves of `R`-modules has two
derived global sections: the bounded below right derived functor `RΓ_R(K)` of global sections of
sheaves of `R`-modules, an object of the bounded below derived category of `R`-modules, and the
bounded below right derived functor `RΓ(U K)` of global sections of sheaves of abelian groups,
applied to the underlying complex of abelian sheaves. This file constructs a natural isomorphism
`V(RΓ_R(K)) ≅ RΓ(U K)` in the bounded below derived category of abelian groups
(`TauCeti.Topology.moduleRightDerivedΓPlusForgetComparison`), and its form on cohomology:
the abelian group underlying `Hⁿ(RΓ_R(K))` is naturally `Hⁿ(RΓ(U K))`
(`TauCeti.Topology.moduleRightDerivedΓPlusHomologyForgetComparison`).

The functor `U` need not send injective sheaves of modules to injective abelian sheaves (the
`ℤ/2`-module `ℤ/2` is injective, but not as an abelian group), so the comparison does not come
from a comparison of injective resolutions. It is induced instead by the identification of the
sections of `U F` over `X` with the abelian group underlying the global sections of `F`
(`CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ`). That the induced map is an isomorphism rests on
flasqueness: injective sheaves of `R`-modules are flasque, so `U` sends them to flasque abelian
sheaves, which are right acyclic for global sections
(`CategoryTheory.Sheaf.isRightAcyclic_Γ_addCommGrpCat_of_isFlasque`). Hence `RΓ ∘ U` is the
bounded below right derived functor of `Γ ∘ U`, as is `V ∘ RΓ_R`. No hypothesis is made on `X`.

The comparison is characterized by its compatibility with the units of the two derived functors
(`TauCeti.Topology.moduleRightDerivedΓPlusForgetComparison_fac_app`).

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.3 (tag 09SY), and Derived Categories,
  Lemma 13.16.7 (tag 015E).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]
  [HasDerivedCategory (ModuleCat.{u} R)]
  [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasDerivedCategory AddCommGrpCat.{u}]

omit [HasDerivedCategory (ModuleCat.{u} R)] in
/-- Forgetting the module structures of a bounded below complex of sheaves of `R`-modules and
then taking bounded below derived global sections of abelian sheaves is the bounded below right
derived functor of the global sections of the underlying abelian sheaves. -/
instance : ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapDerivedCategoryPlus ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedFunctorPlus
      ).IsRightDerivedFunctor
      (Functor.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith
        (sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
      (HomotopyCategory.Plus.quasiIso _) :=
  Functor.isRightDerivedFunctor_mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_of_isRightAcyclic
    _ _ fun I _ ↦ by
      have : TopCat.Presheaf.IsFlasque I.obj := Sheaf.isFlasque_of_injective_moduleCat I
      -- the presheaf of the underlying abelian sheaf of `I` is `I.obj ⋙ forget₂ _ _`
      have : TopCat.Presheaf.IsFlasque ((sheafCompose (Opens.grothendieckTopology X)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj I).obj :=
        TopCat.Presheaf.isFlasque_comp I.obj (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      exact Sheaf.isRightAcyclic_Γ_addCommGrpCat_of_isFlasque _

/-- **Bounded below derived global sections forget to the underlying abelian sheaves.** For a
bounded below complex `K` of sheaves of `R`-modules on any topological space, the complex of
abelian groups underlying its derived global sections `RΓ_R(K)` is naturally isomorphic, in the
bounded below derived category of abelian groups, to the derived global sections `RΓ(U K)` of the
underlying complex `U K` of abelian sheaves. -/
def moduleRightDerivedΓPlusForgetComparison :
    (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategoryPlus ≅
      (sheafCompose (Opens.grothendieckTopology X)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapDerivedCategoryPlus ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedFunctorPlus :=
  Functor.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso _ _ _ _
    (Sheaf.ΓCompIsoSheafComposeCompΓ _ _ isTerminalTop)

/-- The comparison is compatible with the units of the derived functors: after the unit
`V(Γ_R(K)) ⟶ V(RΓ_R(K))`, it is the identification of `V(Γ_R(K))` with the sections `Γ(U K)` of
the underlying abelian sheaves, followed by the unit `Γ(U K) ⟶ RΓ(U K)`. These equations
determine the comparison, by the universal property of the derived functor `V ∘ RΓ_R`. -/
@[reassoc]
lemma moduleRightDerivedΓPlusForgetComparison_fac_app
    (K : HomotopyCategory.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :
    ((Sheaf.Γ (Opens.grothendieckTopology X)
        (ModuleCat.{u} R)).rightDerivedFunctorPlusMapDerivedCategoryPlusUnith
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).app K ≫
        moduleRightDerivedΓPlusForgetComparison.hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Sheaf.ΓCompIsoSheafComposeCompΓ _
              (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) isTerminalTop)).hom.app K ≫
            (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv.app K) ≫
        ((sheafCompose (Opens.grothendieckTopology X)
          (forget₂ (ModuleCat.{u} R)
            AddCommGrpCat.{u})).mapDerivedCategoryPlusRightDerivedFunctorPlusUnith
              (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).app K := by
  rw [moduleRightDerivedΓPlusForgetComparison,
    Functor.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso_hom,
    Functor.comp_natTransOfIsRightDerivedFunctorComp_app,
    Functor.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_app]
  simp

/-- **Hypercohomology of module sheaves forgets to the underlying abelian sheaves.** For a bounded
below complex `K` of sheaves of `R`-modules on any topological space and every `n : ℤ`, the
abelian group underlying the degree `n` cohomology `Hⁿ(RΓ_R(K))` of its derived global sections is
naturally isomorphic to the degree `n` cohomology `Hⁿ(RΓ(U K))` of the derived global sections of
the underlying complex of abelian sheaves. -/
def moduleRightDerivedΓPlusHomologyForgetComparison (n : ℤ) :
    (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) n ⋙
          forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (sheafCompose (Opens.grothendieckTopology X)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapDerivedCategoryPlus ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n :=
  Functor.isoWhiskerLeft _
      ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategoryPlusCompHomologyFunctorIso
        n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight moduleRightDerivedΓPlusForgetComparison _ ≪≫ Functor.associator _ _ _

/-- The cohomology comparison is the degree `n` cohomology of the comparison of derived global
sections, after identifying the cohomology of the underlying complex of abelian groups with the
abelian group underlying the cohomology. -/
@[simp]
lemma moduleRightDerivedΓPlusHomologyForgetComparison_hom_app (n : ℤ)
    (K : DerivedCategory.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :
    (moduleRightDerivedΓPlusHomologyForgetComparison n).hom.app K =
      ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategoryCompHomologyFunctorIso
          n).inv.app (DerivedCategory.Plus.ι.obj ((Sheaf.Γ (Opens.grothendieckTopology X)
            (ModuleCat.{u} R)).rightDerivedFunctorPlus.obj K)) ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).map
          (moduleRightDerivedΓPlusForgetComparison.hom.app K) := by
  simp only [moduleRightDerivedΓPlusHomologyForgetComparison, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.mapDerivedCategoryPlusCompHomologyFunctorIso_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp]
  -- the two sides print identically; they differ only in implicit arguments of the
  -- composition, which agree after unfolding functor composites
  rfl

end TauCeti.Topology
