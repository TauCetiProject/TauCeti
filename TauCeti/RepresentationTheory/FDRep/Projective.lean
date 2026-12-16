/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.Rep.Projective

import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Finite-dimensional representations attached to projective modules

For a commutative ring `k`, a monoid `G`, and a finitely generated projective
`k[G]`-module `P`, this module bundles `P` as a finite-dimensional representation
`P.projObjToFDRep` of `G`, compares it in `Rep k G` with the representation attached
to the module `P.obj`, and records the diagonal tensor product of a
finite-dimensional representation with `P`.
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

/-- The `k[G]`-module underlying `P.projObjToFDRep` is `P.obj` itself. -/
noncomputable def _root_.CategoryTheory.ObjectProperty.FullSubcategory.projObjToFDRepAsModuleEquiv
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    _root_.Representation.asModule P.projObjToFDRep.ρ ≃ₗ[k[G]] P.obj := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  have : Module.Finite k[G] ρP.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
  let eAs : ρP.asModule ≃ₗ[k[G]] P.obj := TauCeti.Representation.ofModule'AsModuleEquiv P.obj
  exact eAs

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
  have hproj : Module.Projective k[G] (ρV.tprod ρP).asModule :=
    (Rep.projective_iff_moduleProjective (Rep.of ρV ⊗ Rep.of ρP)).mp inferInstance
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

end TauCeti
