/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Homology.ShortComplex.Limit
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Group cohomology commutes with products

The inhomogeneous cochains of a limit of representations are the limit of the cochains, because
they are functions on powers of the group. Cohomology of complexes of modules commutes with limits
of every exact shape. So `Hⁿ(G, -)` preserves limits of every shape whose limits of modules are
exact. Products of modules are exact, which gives `Hⁿ(G, ∏ᵢ Aᵢ) ≃ ∏ᵢ Hⁿ(G, Aᵢ)` for a family of
representations of any size, in every degree.

## Main results

* `TauCeti.groupCohomology.cochainsFunctor_preservesLimits`: inhomogeneous cochains preserve limits
  of representations.
* `TauCeti.groupCohomology.functor_preservesLimitsOfShape`: `Hⁿ(G, -)` preserves limits of every
  exact shape.
* `CategoryTheory.Limits.IsLimit.groupCohomologyPiEquiv`: the cohomology of a product of
  representations is the product of the cohomologies, by the maps that the projections induce.

## References

* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable (k G : Type u) [CommRing k] [Group G]

/-- The underlying set of the degree `n` inhomogeneous cochains is the set of functions from `Gⁿ`
to the representation, naturally in the representation. -/
private def cochainsFunctorCompEvalCompForgetIso (n : ℕ) :
    (cochainsFunctor k G ⋙ HomologicalComplex.eval _ _ n) ⋙ forget (ModuleCat k) ≅
      (forget₂ (Rep k G) (ModuleCat k) ⋙ forget (ModuleCat k)) ⋙ coyoneda.obj (op (Fin n → G)) :=
  NatIso.ofComponents (fun A ↦ (TypeCat.homEquiv (X := Fin n → G) (Y := A)).symm.toIso)
    -- The degree `n` cochains of `A` are the module `(Fin n → G) → A` by definition. A morphism `f`
    -- acts on them by postcomposition, which is `groupCohomology.cochainsMap_id_f_hom_eq_compLeft`
    -- and also holds by definition.
    fun _ ↦ rfl

/-- Inhomogeneous cochains preserve limits of representations. -/
instance cochainsFunctor_preservesLimits : PreservesLimits (cochainsFunctor k G) where
  preservesLimitsOfShape {J} _ := HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    have : PreservesLimitsOfShape J
        ((cochainsFunctor k G ⋙ HomologicalComplex.eval _ _ n) ⋙ forget (ModuleCat k)) :=
      preservesLimitsOfShape_of_natIso (cochainsFunctorCompEvalCompForgetIso k G n).symm
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat k))

/-- `Hⁿ(G, -)` is the functor of inhomogeneous cochains followed by the homology in degree `n`. -/
private def functorIsoCochainsFunctorComp (n : ℕ) :
    functor k G n ≅
      cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ n :=
  -- `groupCohomology A n` is the homology of the cochain complex of `A`, and `groupCohomology.map`
  -- is the map on homology of the cochain map, both by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- `Hⁿ(G, -)` preserves limits of every shape whose limits of modules are exact. In particular, it
preserves products. -/
instance functor_preservesLimitsOfShape (n : ℕ) (J : Type u) [SmallCategory J]
    [HasExactLimitsOfShape J (ModuleCat.{u} k)] : PreservesLimitsOfShape J (functor k G n) :=
  preservesLimitsOfShape_of_natIso (functorIsoCochainsFunctorComp k G n).symm

end TauCeti.groupCohomology

namespace CategoryTheory.Limits.IsLimit

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]
  {ι : Type u} {A : ι → Rep k G} {P : Rep k G} {p : ∀ i, P ⟶ A i}

/-- **Group cohomology commutes with products.** If `P` is the product of the representations `A i`
with projections `p i`, then `Hⁿ(G, P)` is the product of the modules `Hⁿ(G, A i)`, by the maps that
the projections induce. The index type can be infinite. -/
def groupCohomologyPiEquiv (hP : IsLimit (Fan.mk P p)) (n : ℕ) :
    groupCohomology P n ≃ₗ[k] ∀ i, groupCohomology (A i) n :=
  ((isLimitFanMkObjOfIsLimit (functor k G n) _ p hP).conePointUniqueUpToIso
    (ModuleCat.productConeIsLimit.{u, u, u} fun i ↦ groupCohomology (A i) n)).toLinearEquiv

/-- The component of `CategoryTheory.Limits.IsLimit.groupCohomologyPiEquiv` at `i` is the map that
the projection `p i` induces. -/
@[simp]
theorem groupCohomologyPiEquiv_apply (hP : IsLimit (Fan.mk P p)) (n : ℕ)
    (x : groupCohomology P n) (i : ι) :
    hP.groupCohomologyPiEquiv n x i = groupCohomology.map (MonoidHom.id G) (p i) n x :=
  ConcreteCategory.congr_hom ((isLimitFanMkObjOfIsLimit (functor k G n) _ p hP
    ).conePointUniqueUpToIso_hom_comp (ModuleCat.productConeIsLimit.{u, u, u} _) ⟨i⟩) x

/-- A family of classes in `Hⁿ(G, A i)` is the image of its preimage under
`CategoryTheory.Limits.IsLimit.groupCohomologyPiEquiv`, component by component. -/
@[simp]
theorem map_groupCohomologyPiEquiv_symm (hP : IsLimit (Fan.mk P p)) (n : ℕ)
    (x : ∀ i, groupCohomology (A i) n) (i : ι) :
    groupCohomology.map (MonoidHom.id G) (p i) n ((hP.groupCohomologyPiEquiv n).symm x) = x i := by
  rw [← groupCohomologyPiEquiv_apply hP, LinearEquiv.apply_symm_apply]

/-- `CategoryTheory.Limits.IsLimit.groupCohomologyPiEquiv` is natural: if a morphism `F` of products
has the components `f i`, then the map that `F` induces on cohomology has the components that the
`f i` induce. -/
theorem groupCohomologyPiEquiv_map {B : ι → Rep k G} {Q : Rep k G} {q : ∀ i, Q ⟶ B i}
    (hP : IsLimit (Fan.mk P p)) (hQ : IsLimit (Fan.mk Q q)) {F : P ⟶ Q} {f : ∀ i, A i ⟶ B i}
    (h : ∀ i, F ≫ q i = p i ≫ f i) (n : ℕ) (x : groupCohomology P n) (i : ι) :
    hQ.groupCohomologyPiEquiv n (groupCohomology.map (MonoidHom.id G) F n x) i =
      groupCohomology.map (MonoidHom.id G) (f i) n (hP.groupCohomologyPiEquiv n x i) := by
  rw [groupCohomologyPiEquiv_apply, groupCohomologyPiEquiv_apply, ← ModuleCat.comp_apply,
    ← map_id_comp, h, map_id_comp, ModuleCat.comp_apply]

end CategoryTheory.Limits.IsLimit
