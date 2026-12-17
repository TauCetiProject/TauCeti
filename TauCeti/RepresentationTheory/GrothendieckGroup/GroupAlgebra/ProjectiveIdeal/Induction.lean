/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Finite
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.KZeroRestrictScalars
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.Induction.AsModule

/-!
# Subgroup restriction and induction on `K₀(proj k[G])`

For a commutative ring `k`, a group `G`, and a subgroup `H ≤ G`, this module constructs the
subgroup restriction functor `TauCeti.projResFunctor` and homomorphism
`TauCeti.projResK0 : K₀(proj k[G]) →+ K₀(proj k[H])` (for finite `G`), and the subgroup induction
homomorphism `TauCeti.projIndK0 : K₀(proj k[H]) →+ K₀(proj k[G])` given by the balanced scalar
extension `k[G] ⊗_{k[H]} -`. The canonical `k[G]`-linear equivalence
`TauCeti.balancedExtensionEquivIndAsModule` (from `TauCeti.RepresentationTheory.Induction.AsModule`)
identifies balanced extension with induction of
representations `(Representation.ofModule' M).ind H.subtype`. With it, both `projResK0` and
`projIndK0` commute with the Cartan homomorphism `TauCeti.cartanMap`
(`TauCeti.cartanMap_projResK0`, `TauCeti.cartanMap_projIndK0`).

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Induction.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

- `TauCeti.projResFunctor`, `TauCeti.instAdditiveProjResFunctor`,
  `TauCeti.isConflationExact_projResFunctor`, `TauCeti.projResK0`, `TauCeti.projResFunctorObjIso`,
  `TauCeti.cartanMap_projResK0`
- `TauCeti.projIndK0`, `TauCeti.cartanMap_projIndK0`
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section SubgroupRestrictionAndInduction

variable (k : Type u) [Ring k] {G : Type u} [Group G]

private theorem projRes_moduleFinite (H : Subgroup G) [H.FiniteIndex] :
    letI := (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
    Module.Finite k[H] k[G] :=
  letI := (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
  have : Finite (G ⧸ H.subtype.range) := by
    rw [Subgroup.subtype_range]; infer_instance
  MonoidAlgebra.moduleFinite_mapDomainRingHom k H.subtype

private theorem projRes_moduleProjective (H : Subgroup G) :
    letI := (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
    Module.Projective k[H] k[G] :=
  letI := (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
  MonoidAlgebra.moduleProjective_mapDomainRingHom k H.subtype H.subtype_injective

/-- Restriction of finitely generated projective `k[G]`-modules to a subgroup `H ≤ G` of finite
index: the scalar-restriction functor `RingHom.finiteProjectiveModulesRestrictScalars` along
`k[H] ↪ k[G]`. -/
noncomputable def projResFunctor (H : Subgroup G) [H.FiniteIndex] :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤
      (finiteProjectiveModules k[H]).FullSubcategory :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesRestrictScalars
    (projRes_moduleFinite k H) (projRes_moduleProjective k H)

/-- Subgroup restriction on finitely generated projective `k[G]`-modules is an additive functor. -/
instance instAdditiveProjResFunctor (H : Subgroup G) [H.FiniteIndex] :
    (projResFunctor k H).Additive :=
  inferInstanceAs ((MonoidAlgebra.mapDomainRingHom k H.subtype
    ).finiteProjectiveModulesRestrictScalars (projRes_moduleFinite k H)
      (projRes_moduleProjective k H)).Additive

/-- Subgroup restriction on finitely generated projective modules is conflation-exact. -/
theorem isConflationExact_projResFunctor (H : Subgroup G) [H.FiniteIndex] :
    (finiteProjectiveModulesExactStructure k[G]).IsConflationExact
      (finiteProjectiveModulesExactStructure k[H]) (projResFunctor k H) := by
  rw [finiteProjectiveModulesExactStructure_eq_split,
    finiteProjectiveModulesExactStructure_eq_split]
  exact ExactStructure.isConflationExact_split _

/-- **Subgroup restriction on `K₀(proj k[G])`** along `k[H] ↪ k[G]`. -/
noncomputable def projResK0 (H : Subgroup G) [H.FiniteIndex] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[H]) :=
  ExactK0.map.{u, u} (projResFunctor k H) (isConflationExact_projResFunctor k H)

/-- Definitional unfolding of `TauCeti.projResK0` via `TauCeti.ExactK0.map`. -/
theorem projResK0_def (H : Subgroup G) [H.FiniteIndex] :
    projResK0 k H =
      ExactK0.map.{u, u} (projResFunctor k H) (isConflationExact_projResFunctor k H) := (rfl)

/-- Action of `TauCeti.projResK0` on the class of a finitely generated projective `k[G]`-module. -/
@[simp, grind =]
theorem projResK0_of (H : Subgroup G) [H.FiniteIndex]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    projResK0 k H (ExactK0.of.{u} P) = ExactK0.of.{u} ((projResFunctor k H).obj P) :=
  ExactK0.map_of.{u, u} _ _ P

/-- Underlying `k[H]`-module of `(projResFunctor k H).obj P`. -/
@[simp, grind =]
theorem projResFunctor_obj_obj (H : Subgroup G) [H.FiniteIndex]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((projResFunctor k H).obj P).obj =
      (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P.obj :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesRestrictScalars_obj_obj
    (projRes_moduleFinite k H) (projRes_moduleProjective k H) P

/-- A morphism restricted along `projResFunctor k H` is the scalar restriction of the underlying
module morphism, transported along `TauCeti.projResFunctor_obj_obj`. -/
@[simp]
theorem projResFunctor_map_hom (H : Subgroup G) [H.FiniteIndex]
    {P Q : (finiteProjectiveModules k[G]).FullSubcategory} (f : P ⟶ Q) :
    ((projResFunctor k H).map f).hom =
      eqToHom (projResFunctor_obj_obj k H P) ≫
        (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).map f.hom ≫
          eqToHom (projResFunctor_obj_obj k H Q).symm :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesRestrictScalars_map_hom
    (projRes_moduleFinite k H) (projRes_moduleProjective k H) f

/-- Canonical isomorphism identifying `((projResFunctor k H).obj P).obj` with scalar restriction
along `k[H] ↪ k[G]`. -/
noncomputable def projResFunctorObjIso (H : Subgroup G) [H.FiniteIndex]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((projResFunctor k H).obj P).obj ≅
      (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P.obj :=
  ((MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesRestrictScalarsCompιIso
    (projRes_moduleFinite k H) (projRes_moduleProjective k H)).app P

/-- The hom of `TauCeti.projResFunctorObjIso` is the transport along
`TauCeti.projResFunctor_obj_obj`. -/
@[simp]
theorem projResFunctorObjIso_hom (H : Subgroup G) [H.FiniteIndex]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (projResFunctorObjIso k H P).hom = eqToHom (projResFunctor_obj_obj k H P) :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype
    ).finiteProjectiveModulesRestrictScalarsCompιIso_hom_app
      (projRes_moduleFinite k H) (projRes_moduleProjective k H) P

/-- The inv of `TauCeti.projResFunctorObjIso` is the transport along the symmetric equality of
`TauCeti.projResFunctor_obj_obj`. -/
@[simp]
theorem projResFunctorObjIso_inv (H : Subgroup G) [H.FiniteIndex]
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (projResFunctorObjIso k H P).inv = eqToHom (projResFunctor_obj_obj k H P).symm :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype
    ).finiteProjectiveModulesRestrictScalarsCompιIso_inv_app
      (projRes_moduleFinite k H) (projRes_moduleProjective k H) P

/-- **Subgroup restriction commutes with the Cartan map.** -/
@[simp, grind =]
theorem cartanMap_projResK0 [Finite G] (H : Subgroup G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[H] (projResK0 k H u) = resK0 k H.subtype (cartanMap k[G] u) := by
  obtain ⟨x, rfl⟩ :=
    ExactK0.fromSplit_surjective (E := finiteProjectiveModulesExactStructure k[G]) u
  have h := DFunLike.congr_fun (ExactK0.map_comp_fromSplit.{u, u} (projResFunctor k H)
    (isConflationExact_projResFunctor k H)) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
  rw [projResK0, h]
  have hc := (MonoidAlgebra.mapDomainRingHom k H.subtype
    ).cartanMap_fromSplit_finiteProjectiveModulesK0Restrict (projRes_moduleFinite k H)
      (projRes_moduleProjective k H) x
  have hmap : (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesK0Restrict
      (projRes_moduleFinite k H) (projRes_moduleProjective k H) =
        SplitK0.map.{u, u} (projResFunctor k H) :=
    SplitK0.hom_ext fun M ↦ by
      rw [RingHom.finiteProjectiveModulesK0Restrict_of, SplitK0.map_of, projResFunctor]
  rw [hmap] at hc
  have hres : resK0 k H.subtype = (MonoidAlgebra.mapDomainRingHom k H.subtype
      ).finiteModulesK0Restrict (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite H.subtype) :=
    ExactK0.hom_ext fun M ↦ by rw [resK0_of, RingHom.finiteModulesK0Restrict_of]
  rw [hres]
  exact hc

/-- **Subgroup induction on `K₀(proj k[H])`** via balanced extension `k[G] ⊗_{k[H]} -`. -/
noncomputable def projIndK0 (H : Subgroup G) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[H]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesK0Extend

/-- Definitional unfolding of `TauCeti.projIndK0`. -/
theorem projIndK0_def (H : Subgroup G) :
    projIndK0 k H =
      (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesK0Extend := (rfl)

/-- Action of `TauCeti.projIndK0` on the class of a finitely generated projective `k[H]`-module. -/
@[simp, grind =]
theorem projIndK0_of (H : Subgroup G)
    (Q : (finiteProjectiveModules k[H]).FullSubcategory) :
    projIndK0 k H (ExactK0.of.{u} Q) =
      ExactK0.of.{u}
        ((MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesExtendScalars.obj Q) :=
  (MonoidAlgebra.mapDomainRingHom k H.subtype).finiteProjectiveModulesK0Extend_of Q

end SubgroupRestrictionAndInduction

section RepresentationInduction

variable (k : Type u) [CommRing k] {G : Type u} [Group G]

/-- **Subgroup induction commutes with the Cartan map.** -/
@[simp, grind =]
theorem cartanMap_projIndK0 [Finite G] (H : Subgroup G)
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H])) :
    cartanMap k[G] (projIndK0 k H w) = indK0 k H (cartanMap k[H] w) := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (cartanMap k[G]).comp (projIndK0 k H))
    (g := (indK0 k H).comp (cartanMap k[H])) fun Q ↦ ?_) w
  simp only [AddMonoidHom.comp_apply, projIndK0_of, cartanMap_of]
  let : Module k Q.obj := Module.restrictScalars k k[H] Q.obj
  have : IsScalarTower k k[H] Q.obj := IsScalarTower.restrictScalars k k[H] Q.obj
  have : Module.Finite k Q.obj := Module.Finite.trans k[H] Q.obj
  let ρQ := _root_.Representation.ofModule' (k := k) (G := H) Q.obj
  have : Module.Finite k[H] ρQ.asModule := Module.Finite.of_restrictScalars_finite k k[H] _
  have hQ : (ExactK0.of
      ⟨Q.obj, (ModuleCat.isFG_iff Q.obj).mpr (finiteProjectiveModules_iff.mp Q.property).1⟩ :
        ExactK0.{u} (finiteModulesExactStructure k[H])) =
      ExactK0.of (FGModuleCat.of k[H] ρQ.asModule) :=
    ExactK0.of_congr (TauCeti.Representation.ofModule'AsModuleEquiv Q.obj).symm.toFGModuleCatIso
  rw [hQ, indK0_of_asModule_of_equiv k H ρQ (ρQ.ind H.subtype) (.refl _)]
  exact ExactK0.of_congr (ObjectProperty.isoMk _
    (eqToIso ((MonoidAlgebra.mapDomainRingHom k H.subtype
      ).finiteProjectiveModulesExtendScalars_obj_obj Q) ≪≫
      (balancedExtensionEquivIndAsModule k H.subtype Q.obj).toModuleIso))

end RepresentationInduction

end TauCeti
