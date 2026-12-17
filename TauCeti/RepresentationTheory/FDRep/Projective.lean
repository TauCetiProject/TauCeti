/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.FDRep.Equivalence
public import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.Rep.Projective

import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Finite-dimensional representations attached to projective modules

For a commutative ring `k`, a monoid `G`, and a finitely generated projective
`k[G]`-module `P`, this module bundles `P` as a finite-dimensional representation
`P.projObjToFDRep` of `G`, compares it in `Rep k G` with the representation attached
to the module `P.obj`, and records the diagonal tensor product of a
finite-dimensional representation with `P`. It also exposes the functorial forms of
these constructions: `TauCeti.projToFDRepFunctor` and the diagonal tensor functors
`TauCeti.fdRepTensorLeftProjFunctor` and `TauCeti.fdRepTensorRightProjFunctor`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section ProjObjToFDRep

variable {k G : Type u} [CommRing k] [Monoid G] [Finite G]

/-- Underlying finite-dimensional `G`-representation of a finitely generated projective
`k[G]`-module `P`. -/
noncomputable def _root_.CategoryTheory.ObjectProperty.FullSubcategory.projObjToFDRep
    (P : (finiteProjectiveModules k[G]).FullSubcategory) : FDRep k G :=
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  FDRep.of (_root_.Representation.ofModule' (k := k) (G := G) P.obj)

/-- The `k[G]`-module underlying `P.projObjToFDRep` is `P.obj` itself. The action reduction
is explicit: unfolding `projObjToFDRep` locally and applying `FDRep.of_ρ'` identifies
`P.projObjToFDRep.ρ` with `Representation.ofModule' P.obj`, and the comparison is then
`TauCeti.Representation.ofModule'AsModuleEquiv`. -/
noncomputable def _root_.CategoryTheory.ObjectProperty.FullSubcategory.projObjToFDRepAsModuleEquiv
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    _root_.Representation.asModule P.projObjToFDRep.ρ ≃ₗ[k[G]] P.obj := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  have hρ : P.projObjToFDRep.ρ =
      _root_.Representation.ofModule' (k := k) (G := G) P.obj := by
    change (FDRep.of (_root_.Representation.ofModule' (k := k) (G := G) P.obj)).ρ =
      _root_.Representation.ofModule' (k := k) (G := G) P.obj
    rw [FDRep.of_ρ']
  have key : _root_.Representation.asModule
      (_root_.Representation.ofModule' (k := k) (G := G) P.obj) ≃ₗ[k[G]] P.obj :=
    TauCeti.Representation.ofModule'AsModuleEquiv P.obj
  exact hρ ▸ key

/-- The forgotten representation of `P.projObjToFDRep` is the representation attached to
the `k[G]`-module `P.obj`: the unit of the `Rep`/`ModuleCat` equivalence, followed by the
functor applied to `P.projObjToFDRepAsModuleEquiv`. -/
noncomputable def _root_.CategoryTheory.ObjectProperty.FullSubcategory.projObjToFDRepIso
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (forget₂ (FDRep k G) (Rep k G)).obj P.projObjToFDRep ≅
      Rep.ofModuleMonoidAlgebra.obj P.obj :=
  (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).unitIso.app
      ((forget₂ (FDRep k G) (Rep k G)).obj P.projObjToFDRep) ≪≫
    Rep.ofModuleMonoidAlgebra.mapIso P.projObjToFDRepAsModuleEquiv.toModuleIso

end ProjObjToFDRep

section TensorProjObj

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- Diagonal tensor product `V ⊗[k] P` of `V : FDRep k G` with a finitely generated projective
`k[G]`-module `P`, bundled in `(finiteProjectiveModules k[G]).FullSubcategory`. -/
noncomputable def _root_.FDRep.tensorProjObj (V : FDRep k G) [Module.Projective k V]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (finiteProjectiveModules k[G]).FullSubcategory := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let ρP := P.projObjToFDRep.ρ
  let ρV : _root_.Representation k G V := V.ρ
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  have hfin : Module.Finite k[G] (ρV.tprod ρP).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have : Projective (Rep.of ρP) := (Rep.projective_iff_moduleProjective (Rep.of ρP)).mpr
    (Module.Projective.of_equiv P.projObjToFDRepAsModuleEquiv.symm)
  have hproj : Module.Projective k[G] (ρV.tprod ρP).asModule := by
    have h := (Rep.projective_iff_moduleProjective (Rep.of ρV ⊗ Rep.of ρP)).mp inferInstance
    rwa [Rep.tensor_ρ] at h
  exact ⟨ModuleCat.of k[G] (ρV.tprod ρP).asModule,
    finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩

/-- Underlying `k[G]`-module of `V.tensorProjObj P`. -/
@[simp, grind =]
theorem _root_.FDRep.tensorProjObj_obj (V : FDRep k G) [Module.Projective k V]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (V.tensorProjObj P).obj =
      (let : Module k P.obj := Module.restrictScalars k k[G] P.obj
      have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
      ModuleCat.of k[G]
        (_root_.Representation.tprod V.ρ P.projObjToFDRep.ρ).asModule) := (rfl)

end TensorProjObj

section ProjToFDRepFunctor

variable {k G : Type u} [CommRing k] [Monoid G] [Finite G]

/-- The object isomorphism comparing the equivalence composite with `projObjToFDRep`:
through the fully faithful forward equivalence it is the counit of `TauCeti.fdRepEquivalence`
followed by the module comparison `projObjToFDRepAsModuleEquiv`; its `Rep`-level form is
`projObjToFDRepIso`. -/
noncomputable def projToFDRepObjIso (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules k[G])) ⋙
      (fdRepEquivalence k G).inverse).obj P ≅ P.projObjToFDRep :=
by
  have hFG : (ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules k[G])).obj P ≅
      (fdRepEquivalence k G).functor.obj P.projObjToFDRep := by
    refine ObjectProperty.isoMk _ ?_
    rw [fdRepEquivalence_functor_obj_obj]
    exact P.projObjToFDRepAsModuleEquiv.symm.toModuleIso
  exact ((fdRepEquivalence k G).inverse.mapIso hFG).trans
    ((fdRepEquivalence k G).unitIso.app _).symm

/-- The additive conversion functor from finitely generated projective `k[G]`-modules to
finite-dimensional representations: it is the composite of the inclusion
`finiteProjectiveModules k[G] ⥤ FGModuleCat k[G]` with the inverse of
`TauCeti.fdRepEquivalence`, copied onto the chosen objects `P.projObjToFDRep` along
`TauCeti.projToFDRepObjIso`. Its object rule is `P.projObjToFDRep` and its morphism rule
is transport along those isomorphisms. -/
noncomputable def projToFDRepFunctor :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤ FDRep k G :=
  ((ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules k[G])) ⋙
    (fdRepEquivalence k G).inverse).copyObj
    (fun P : (finiteProjectiveModules k[G]).FullSubcategory ↦ P.projObjToFDRep)
    (projToFDRepObjIso (k := k) (G := G))

/-- The natural comparison between the equivalence composite and
`TauCeti.projToFDRepFunctor`, extending `projObjToFDRepIso` to functors. -/
noncomputable def projToFDRepFunctorIso :
    (ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules k[G]) ⋙
      (fdRepEquivalence k G).inverse) ≅ projToFDRepFunctor :=
  Functor.isoCopyObj
    ((ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules k[G])) ⋙
      (fdRepEquivalence k G).inverse)
    (fun P : (finiteProjectiveModules k[G]).FullSubcategory ↦ P.projObjToFDRep)
    (projToFDRepObjIso (k := k) (G := G))

instance instAdditiveProjToFDRepFunctor : (projToFDRepFunctor (k := k) (G := G)).Additive :=
  Functor.additive_of_iso projToFDRepFunctorIso

end ProjToFDRepFunctor

section TensorComparison

variable {k G : Type u} [CommRing k] [Monoid G]

/-- The `k[G]`-module obtained from a tensor product of finite-dimensional representations
by forgetting to `Rep` and passing to group-algebra modules is the module of the diagonal
tensor representation: `FDRep.forget₂_obj_tensor` identifies the forgotten tensor product
with the tensor product of the forgotten representations, and `FDRep.forget₂_obj` then
reads the result as the module of `Representation.tprod`. This is the shared module
comparison behind both projective tensor functors. -/
theorem fdRepTensor_toModuleMonoidAlgebra_obj (V W : FDRep k G) :
    (Rep.toModuleMonoidAlgebra.{u, u, u}.obj
      ((forget₂ (FDRep k G) (Rep.{u} k G)).obj (V ⊗ W))) =
      ModuleCat.of k[G] (Representation.tprod V.ρ W.ρ).asModule := by
  rw [FDRep.forget₂_obj_tensor, FDRep.forget₂_obj, FDRep.forget₂_obj]
  rfl

end TensorComparison

section TensorProjFunctors

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The module underlying the composite tensor functor at `V` is the module named by
`FDRep.tensorProjObj_obj`: by `TauCeti.fdRepTensor_toModuleMonoidAlgebra_obj` the
composite computes the module of the diagonal tensor representation, and
`FDRep.tensorProjObj_obj` identifies that module with the module of `V.tensorProjObj P`. -/
theorem fdRepTensorRightProjFunctor_obj_eq
    (P : (finiteProjectiveModules k[G]).FullSubcategory) (V : FDRep k G)
    [Module.Projective k V] :
    ((tensorRight P.projObjToFDRep ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙
        Rep.toModuleMonoidAlgebra.{u, u, u}).obj V) = (V.tensorProjObj P).obj :=
  (fdRepTensor_toModuleMonoidAlgebra_obj V P.projObjToFDRep).trans
    (FDRep.tensorProjObj_obj V P).symm

/-- The module underlying the composite tensor functor at `P` is the module named by
`FDRep.tensorProjObj_obj`: by `TauCeti.fdRepTensor_toModuleMonoidAlgebra_obj` the
composite computes the module of the diagonal tensor representation, and
`FDRep.tensorProjObj_obj` identifies that module with the module of `V.tensorProjObj P`. -/
theorem fdRepTensorLeftProjFunctor_obj_eq (V : FDRep k G) [Module.Projective k V]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((projToFDRepFunctor ⋙ tensorLeft V ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙
        Rep.toModuleMonoidAlgebra.{u, u, u}).obj P) = (V.tensorProjObj P).obj :=
  (fdRepTensor_toModuleMonoidAlgebra_obj V P.projObjToFDRep).trans
    (FDRep.tensorProjObj_obj V P).symm

/-- Diagonal tensor product with a fixed finite-dimensional representation `V`, as a
functor from finitely generated projective `k[G]`-modules to themselves. -/
noncomputable def fdRepTensorLeftProjFunctor (V : FDRep k G) [Module.Projective k V] :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤
      (finiteProjectiveModules k[G]).FullSubcategory :=
  (finiteProjectiveModules k[G]).lift
    (projToFDRepFunctor ⋙ tensorLeft V ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u})
    fun P ↦ (fdRepTensorLeftProjFunctor_obj_eq V P).symm ▸ (V.tensorProjObj P).property

instance instAdditiveFdRepTensorLeftProjFunctor (V : FDRep k G) [Module.Projective k V] :
    (fdRepTensorLeftProjFunctor V).Additive := by
  have : (fdRepTensorLeftProjFunctor V ⋙ (finiteProjectiveModules k[G]).ι).Additive :=
    inferInstanceAs (projToFDRepFunctor ⋙ tensorLeft V ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u}).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules k[G]).ι

/-- Composing `TauCeti.fdRepTensorLeftProjFunctor V` with the inclusion of finitely
generated projective modules into all finitely generated modules recovers the composite
of the conversion functor, diagonal tensoring on the left, forgetting to `Rep`, and
passing to group-algebra modules, since the functor is defined as the lift of that
composite. -/
noncomputable def fdRepTensorLeftProjFunctorCompιIso (V : FDRep k G) [Module.Projective k V] :
    fdRepTensorLeftProjFunctor V ⋙ (finiteProjectiveModules k[G]).ι ≅
      projToFDRepFunctor ⋙ tensorLeft V ⋙
        forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u} :=
  ObjectProperty.liftCompιIso _ _ _

/-- The object of `TauCeti.fdRepTensorLeftProjFunctor V` at `P` is `V.tensorProjObj P`: the
two are built from the same tensor product of representations, and
`FDRep.tensorProjObj_obj` names the underlying module. -/
noncomputable def fdRepTensorLeftProjFunctorObjIso (V : FDRep k G) [Module.Projective k V]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (fdRepTensorLeftProjFunctor V).obj P ≅ V.tensorProjObj P :=
  ObjectProperty.isoMk _ (eqToIso
    (fdRepTensorLeftProjFunctor_obj_eq V P :
      ((fdRepTensorLeftProjFunctor V).obj P).obj = (V.tensorProjObj P).obj))

end TensorProjFunctors

section TensorProjFunctorsField

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Diagonal tensor product with a fixed finitely generated projective `k[G]`-module `P`,
as a functor from finite-dimensional representations to finitely generated projective
`k[G]`-modules. -/
noncomputable def fdRepTensorRightProjFunctor
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    FDRep k G ⥤ (finiteProjectiveModules k[G]).FullSubcategory :=
  (finiteProjectiveModules k[G]).lift
    (tensorRight P.projObjToFDRep ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u})
    fun V ↦ (fdRepTensorRightProjFunctor_obj_eq P V).symm ▸ (V.tensorProjObj P).property

instance instAdditiveFdRepTensorRightProjFunctor
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (fdRepTensorRightProjFunctor P).Additive := by
  have : (fdRepTensorRightProjFunctor P ⋙ (finiteProjectiveModules k[G]).ι).Additive :=
    inferInstanceAs (tensorRight P.projObjToFDRep ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u}).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules k[G]).ι

/-- Composing `TauCeti.fdRepTensorRightProjFunctor P` with the inclusion of finitely
generated projective modules into all finitely generated modules recovers the composite
of diagonal tensoring, forgetting to `Rep`, and passing to group-algebra modules, since
the functor is defined as the lift of that composite. -/
noncomputable def fdRepTensorRightProjFunctorCompιIso
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    fdRepTensorRightProjFunctor P ⋙ (finiteProjectiveModules k[G]).ι ≅
      tensorRight P.projObjToFDRep ⋙
        forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u} :=
  ObjectProperty.liftCompιIso _ _ _

/-- The object of `TauCeti.fdRepTensorRightProjFunctor P` at `V` is `V.tensorProjObj P`: the
two are built from the same tensor product of representations, and
`FDRep.tensorProjObj_obj` names the underlying module. -/
noncomputable def fdRepTensorRightProjFunctorObjIso
    (P : (finiteProjectiveModules k[G]).FullSubcategory) (V : FDRep k G) :
    (fdRepTensorRightProjFunctor P).obj V ≅ V.tensorProjObj P :=
  ObjectProperty.isoMk _ (eqToIso
    (fdRepTensorRightProjFunctor_obj_eq P V :
      ((fdRepTensorRightProjFunctor P).obj V).obj = (V.tensorProjObj P).obj))

end TensorProjFunctorsField



end TauCeti
