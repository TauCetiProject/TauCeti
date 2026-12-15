/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.KZeroRestrictScalars
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction

/-!
# Subgroup restriction and induction on `K₀(proj k[G])`

For a commutative ring `k`, a group `G`, and a subgroup `H ≤ G`, this module constructs the
subgroup restriction functor `TauCeti.projResFunctor` and homomorphism
`TauCeti.projResK0 : K₀(proj k[G]) →+ K₀(proj k[H])` (for finite `G`), and the subgroup induction
homomorphism `TauCeti.projIndK0 : K₀(proj k[H]) →+ K₀(proj k[G])` given by the balanced scalar
extension `k[G] ⊗_{k[H]} -`. The canonical `k[G]`-linear equivalence
`TauCeti.balancedExtensionEquivIndAsModule` identifies balanced extension with induction of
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
- `TauCeti.projIndK0`, `TauCeti.balancedExtensionEquivIndAsModule`, `TauCeti.cartanMap_projIndK0`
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
  MonoidAlgebra.moduleFinite_mapDomainRingHom k H.subtype H.subtype_injective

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
      rw [RingHom.finiteProjectiveModulesK0Restrict_of, SplitK0.map_of]; rfl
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

/-- The map `m ↦ [1 ⊗ m]` from `M` to the `k[G]`-module of
`(Representation.ofModule' M).ind H.subtype`, semilinear along `k[H] → k[G]`. -/
private noncomputable def indMkOne {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] :
    M →ₛₗ[MonoidAlgebra.mapDomainRingHom k H.subtype]
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModule := by
  let f := MonoidAlgebra.mapDomainRingHom k H.subtype
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let g0Lin : M →ₗ[k] (ρM.ind H.subtype).asModule :=
    (ρM.ind H.subtype).asModuleEquiv.symm.toLinearMap ∘ₗ
      _root_.Representation.IndV.mk H.subtype ρM 1
  exact
    { toFun := g0Lin
      map_add' := map_add g0Lin
      map_smul' := fun r m ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
        | add r₁ r₂ hr₁ hr₂ => rw [add_smul, map_add, hr₁, hr₂, map_add, add_smul]
        | single h c =>
          apply (ρM.ind H.subtype).asModuleEquiv.injective
          have hs : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : k) := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have hsmul : MonoidAlgebra.single h c • m = c • ρM h m := by
            rw [hs, smul_assoc, TauCeti.Representation.ofModule'_apply]
          rw [hsmul]
          -- `g0Lin` is defeq to the composite `asModuleEquiv.symm ∘ IndV.mk H.subtype ρM 1`;
          -- `change` exposes it, identifying the carrier `(ρM.ind H.subtype).asModule` with the
          -- induced space on which `asModuleEquiv` is the identity.
          change (ρM.ind H.subtype).asModuleEquiv
              ((ρM.ind H.subtype).asModuleEquiv.symm
                (_root_.Representation.IndV.mk H.subtype ρM 1 (c • ρM h m))) =
            (ρM.ind H.subtype).asModuleEquiv
              (f (MonoidAlgebra.single h c) •
                (ρM.ind H.subtype).asModuleEquiv.symm
                  (_root_.Representation.IndV.mk H.subtype ρM 1 m))
          rw [LinearEquiv.apply_symm_apply, _root_.Representation.asModuleEquiv_map_smul,
            LinearEquiv.apply_symm_apply, MonoidAlgebra.mapDomainRingHom_apply,
            MonoidAlgebra.mapDomain_single, _root_.Representation.asAlgebraHom_single,
            LinearMap.smul_apply, map_smul, _root_.Representation.ind_apply_map_mk_one] }

/-- Evaluation of `indMkOne`: it sends `m` to the class of `1 ⊗ m`. -/
private theorem indMkOne_apply {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] (m : M) :
    indMkOne k M m =
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModuleEquiv.symm
        (_root_.Representation.IndV.mk H.subtype
          (_root_.Representation.ofModule' (k := k) (G := H) M) 1 m) := (rfl)

/-- The inclusion `m ↦ 1 ⊗ m` of `M` into `k[G] ⊗_{k[H]} M` as an `H`-intertwining map, for a
`k`-module structure on the balanced extension compatible with its `k[G]`-module structure. -/
private noncomputable def includeRightIntertwining {H : Subgroup G} (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)] :
    (_root_.Representation.ofModule' (k := k) (G := H) M).IntertwiningMap
      ((_root_.Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)).comp H.subtype) where
  toFun := BalancedExtension.includeRight (MonoidAlgebra.mapDomainRingHom k H.subtype) M
  map_add' := map_add _
  map_smul' c m := by
    rw [RingHom.id_apply, ← algebraMap_smul k[H] c m, ← algebraMap_smul k[G] c,
      BalancedExtension.includeRight_apply, BalancedExtension.includeRight_apply,
      BalancedExtension.tmul_smul, one_mul, BalancedExtension.smul_tmul, mul_one]
    congr 1; ext g; simp
  isIntertwining' h := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply,
      TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
    -- Residual definitional step, documented: `includeRightIntertwining` is defined with
    -- `toFun := BalancedExtension.includeRight _ M`, so the structure application on both
    -- sides is `BalancedExtension.includeRight` applied to the point; the `change` makes
    -- that definition explicit so `BalancedExtension.includeRight_apply` can rewrite it.
    -- The composition and restriction evaluations above are the named lemmas
    -- `LinearMap.comp_apply`, `MonoidHom.comp_apply` and
    -- `TauCeti.Representation.ofModule'_apply`.
    change BalancedExtension.includeRight _ M (MonoidAlgebra.single h 1 • m) =
      MonoidAlgebra.single (H.subtype h) 1 • BalancedExtension.includeRight _ M m
    rw [BalancedExtension.includeRight_apply, BalancedExtension.includeRight_apply,
      BalancedExtension.tmul_smul, one_mul, BalancedExtension.smul_tmul, mul_one]
    congr 1
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- The `k[G]`-linear map from induction to `k[G] ⊗_{k[H]} M` adjoint, under Frobenius
reciprocity, to `includeRightIntertwining`. -/
private noncomputable def indToBalancedExtension {H : Subgroup G} (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)] :
    ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModule →ₗ[k[G]]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M :=
  (TauCeti.Representation.ofModule'AsModuleEquiv _).toLinearMap ∘ₗ
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
      ((Rep.indResHomEquiv.{u, u, u, u} H.subtype
        (Rep.of (_root_.Representation.ofModule' (k := k) (G := H) M))
        (Rep.of (_root_.Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)))).symm
        (Rep.ofHom (includeRightIntertwining k M))).hom

/-- `indToBalancedExtension` sends the class of `1 ⊗ m` to `1 ⊗ m`. -/
private theorem indToBalancedExtension_indMkOne {H : Subgroup G} (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M)]
    (m : M) :
    indToBalancedExtension k M (indMkOne k M m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k H.subtype) 1 m := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let Bmod := BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M
  let ρB := _root_.Representation.ofModule' (k := k) (G := G) Bmod
  let A : Rep.{u} k H := Rep.of ρM
  let B : Rep.{u} k G := Rep.of ρB
  let η : A ⟶ Rep.res H.subtype B := Rep.ofHom (includeRightIntertwining k M)
  let ψRep : Rep.ind H.subtype A ⟶ B := (Rep.indResHomEquiv.{u, u, u, u} H.subtype A B).symm η
  have hψ0 := congrArg (fun u : A ⟶ Rep.res H.subtype B ↦ u.hom m)
    ((Rep.indResHomEquiv.{u, u, u, u} H.subtype A B).apply_symm_apply η)
  have hψ := (Rep.indResHomEquiv_hom_apply.{u, u, u, u} H.subtype A B ψRep m).symm.trans
    (hψ0.trans (BalancedExtension.includeRight_apply m))
  let z := (ρM.ind H.subtype).asModuleEquiv.symm (_root_.Representation.IndV.mk H.subtype ρM 1 m)
  have h2 : (_root_.Representation.IntertwiningMap.equivLinearMapAsModule
      (ρM.ind H.subtype) ρB ψRep.hom) z =
      ρB.asModuleEquiv.symm (ψRep.hom ((ρM.ind H.subtype).asModuleEquiv z)) :=
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply _ z
  refine (congrArg (TauCeti.Representation.ofModule'AsModuleEquiv Bmod) h2).trans ?_
  rw [LinearEquiv.apply_symm_apply, hψ, TauCeti.Representation.ofModule'AsModuleEquiv_apply,
    _root_.Representation.asModuleEquiv_symm_apply]

/-- Canonical `k[G]`-linear equivalence between tensor induction `k[G] ⊗_{k[H]} M`
(`TauCeti.BalancedExtension`) and `(Representation.ofModule' M).ind H.subtype`. -/
noncomputable def balancedExtensionEquivIndAsModule
    {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M] [Module k[H] M]
    [IsScalarTower k k[H] M] :
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M ≃ₗ[k[G]]
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModule := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let Bmod := BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) M
  let : Module k Bmod := Module.restrictScalars k k[G] Bmod
  have : IsScalarTower k k[G] Bmod := IsScalarTower.restrictScalars k k[G] Bmod
  let A : Rep.{u} k H := Rep.of ρM
  let Φ := BalancedExtension.lift (indMkOne (H := H) k M)
  let Ψ := indToBalancedExtension (H := H) k M
  refine LinearEquiv.ofLinearMap Φ Ψ ?_ ?_
  · let θL : Rep.ind H.subtype A ⟶ Rep.ind H.subtype A :=
      Rep.ofHom ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm (Φ ∘ₗ Ψ))
    have hθ : θL = 𝟙 (Rep.ind H.subtype A) := by
      apply (Rep.indResHomEquiv.{u, u, u, u} H.subtype A (Rep.ind H.subtype A)).injective
      refine Rep.hom_ext (_root_.Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
      have h1 := Rep.indResHomEquiv_hom_apply H.subtype A (Rep.ind H.subtype A) θL m
      have h2 := Rep.indResHomEquiv_hom_apply H.subtype A (Rep.ind H.subtype A)
        (𝟙 (Rep.ind H.subtype A)) m
      refine (h1.trans ?_).trans h2.symm
      rw [Rep.hom_ofHom, Rep.hom_id,
        _root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply,
        LinearMap.comp_apply, ← indMkOne_apply]
      rw [indToBalancedExtension_indMkOne, BalancedExtension.lift_tmul, one_smul, indMkOne_apply]
      exact (ρM.ind H.subtype).asModuleEquiv.apply_symm_apply _
    ext z
    exact (ρM.ind H.subtype).asModuleEquiv.injective
      (congrArg (fun u : Rep.ind H.subtype A ⟶ Rep.ind H.subtype A ↦
        u.hom ((ρM.ind H.subtype).asModuleEquiv z)) hθ)
  · refine BalancedExtension.hom_ext fun m ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, BalancedExtension.lift_tmul, one_smul]
    exact indToBalancedExtension_indMkOne (H := H) k M m

/-- Forward evaluation of `TauCeti.balancedExtensionEquivIndAsModule` on a pure tensor
`s ⊗ m`. -/
@[simp, grind =]
theorem balancedExtensionEquivIndAsModule_tmul
    {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M] [Module k[H] M]
    [IsScalarTower k k[H] M] (s : k[G]) (m : M) :
    balancedExtensionEquivIndAsModule k M
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k H.subtype) s m) =
      s • (((_root_.Representation.ofModule' (k := k) (G := H) M).ind
        H.subtype).asModuleEquiv.symm
          (_root_.Representation.IndV.mk H.subtype
            (_root_.Representation.ofModule' (k := k) (G := H) M) 1 m)) := by
  simp only [balancedExtensionEquivIndAsModule, LinearEquiv.coe_ofLinearMap,
    BalancedExtension.lift_tmul, indMkOne_apply]

/-- Inverse action of `TauCeti.balancedExtensionEquivIndAsModule` on `IndV.mk H.subtype _ 1 m`. -/
@[grind =]
theorem balancedExtensionEquivIndAsModule_symm_mk_one
    {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M] [Module k[H] M]
    [IsScalarTower k k[H] M] (m : M) :
    (balancedExtensionEquivIndAsModule k M).symm
        (((_root_.Representation.ofModule' (k := k) (G := H) M).ind
          H.subtype).asModuleEquiv.symm
            (_root_.Representation.IndV.mk H.subtype
              (_root_.Representation.ofModule' (k := k) (G := H) M) 1 m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k H.subtype) 1 m := by
  apply (balancedExtensionEquivIndAsModule k M).injective
  rw [LinearEquiv.apply_symm_apply, balancedExtensionEquivIndAsModule_tmul, one_smul]

/-- Inverse action of `TauCeti.balancedExtensionEquivIndAsModule` on a coinvariant generator
`Coinvariants.mk (single 1 1 ⊗ₜ m)`. The `show` in the statement is the one remaining
definitional identification in this section: `Representation.ind` is built from coinvariants of
the tensor product, and `Coinvariants.mk (single 1 1 ⊗ₜ m)` is, by that definition, the
`IndV.mk` generator evaluated by `TauCeti.balancedExtensionEquivIndAsModule_symm_mk_one`; no
named evaluation lemma identifies the two carriers, so the proof is that lemma after the
`show`. -/
@[simp, grind =]
theorem balancedExtensionEquivIndAsModule_symm_coinvariants_mk
    {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M] [Module k[H] M]
    [IsScalarTower k k[H] M] (m : M) :
    (balancedExtensionEquivIndAsModule k M).symm
        (show ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModule from
          _root_.Representation.Coinvariants.mk
            (_root_.Representation.tprod
              ((_root_.Representation.leftRegular k G).comp H.subtype)
              (_root_.Representation.ofModule' (k := k) (G := H) M))
            (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k H.subtype) 1 m :=
  balancedExtensionEquivIndAsModule_symm_mk_one k M m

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
      (balancedExtensionEquivIndAsModule k Q.obj).toModuleIso))

end RepresentationInduction

end TauCeti
