/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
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

variable (k : Type u) [CommRing k] {G : Type u} [Group G]

private theorem projRes_prop [Finite G] (H : Subgroup G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    finiteProjectiveModules k[H]
      (((finiteProjectiveModules k[G]).ι ⋙
        ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P) :=
  ((MonoidAlgebra.mapDomainRingHom k H.subtype
    ).finiteProjectiveModules_le_inverseImage_restrictScalars_iff.mpr
      (let _ := (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
      ⟨MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite H.subtype,
        .of_basis (MonoidAlgebra.basisCosets k H.subtype H.subtype_injective)⟩)) P.obj P.property

/-- Restriction of finitely generated projective `k[G]`-modules to a subgroup `H ≤ G`. -/
noncomputable def projResFunctor [Finite G] (H : Subgroup G) :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤
      (finiteProjectiveModules k[H]).FullSubcategory :=
  (finiteProjectiveModules k[H]).lift
    ((finiteProjectiveModules k[G]).ι ⋙
      ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype))
    (projRes_prop k H)

/-- Subgroup restriction on finitely generated projective `k[G]`-modules is an additive functor. -/
instance instAdditiveProjResFunctor [Finite G] (H : Subgroup G) :
    (projResFunctor k H).Additive := by
  have : (projResFunctor k H ⋙ (finiteProjectiveModules k[H]).ι).Additive :=
    inferInstanceAs ((finiteProjectiveModules k[G]).ι ⋙
      ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules k[H]).ι

/-- Subgroup restriction on finitely generated projective modules is conflation-exact. -/
theorem isConflationExact_projResFunctor [Finite G] (H : Subgroup G) :
    (finiteProjectiveModulesExactStructure k[G]).IsConflationExact
      (finiteProjectiveModulesExactStructure k[H]) (projResFunctor k H) := by
  rw [finiteProjectiveModulesExactStructure_eq_split,
    finiteProjectiveModulesExactStructure_eq_split]
  exact ExactStructure.isConflationExact_split _

/-- **Subgroup restriction on `K₀(proj k[G])`** along `k[H] ↪ k[G]`. -/
noncomputable def projResK0 [Finite G] (H : Subgroup G) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[H]) :=
  ExactK0.map.{u, u} (projResFunctor k H) (isConflationExact_projResFunctor k H)

/-- Definitional unfolding of `TauCeti.projResK0` via `TauCeti.ExactK0.map`. -/
theorem projResK0_def [Finite G] (H : Subgroup G) :
    projResK0 k H =
      ExactK0.map.{u, u} (projResFunctor k H) (isConflationExact_projResFunctor k H) := (rfl)

/-- Action of `TauCeti.projResK0` on the class of a finitely generated projective `k[G]`-module. -/
@[simp, grind =]
theorem projResK0_of [Finite G] (H : Subgroup G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    projResK0 k H (ExactK0.of.{u} P) = ExactK0.of.{u} ((projResFunctor k H).obj P) :=
  ExactK0.map_of.{u, u} _ _ P

/-- Underlying `k[H]`-module of `(projResFunctor k H).obj P`. -/
@[simp, grind =]
theorem projResFunctor_obj_obj [Finite G] (H : Subgroup G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((projResFunctor k H).obj P).obj =
      (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P.obj := (rfl)

/-- Canonical isomorphism identifying `((projResFunctor k H).obj P).obj` with scalar restriction
along `k[H] ↪ k[G]`. -/
noncomputable def projResFunctorObjIso [Finite G] (H : Subgroup G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    ((projResFunctor k H).obj P).obj ≅
      (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P.obj :=
  eqToIso (projResFunctor_obj_obj k H P)

/-- **Subgroup restriction commutes with the Cartan map.** -/
@[simp, grind =]
theorem cartanMap_projResK0 [Finite G] (H : Subgroup G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[H] (projResK0 k H u) = resK0 k H.subtype (cartanMap k[G] u) := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (cartanMap k[H]).comp (projResK0 k H))
    (g := (resK0 k H.subtype).comp (cartanMap k[G])) fun P ↦ ?_) u
  simp only [AddMonoidHom.comp_apply, projResK0_of, cartanMap_of, resK0_of]
  let M_P : FGModuleCat.{u} k[G] :=
    ⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr (finiteProjectiveModules_iff.mp P.property).1⟩
  exact ExactK0.of_congr ((ModuleCat.isFG k[H]).isoMk
    (projResFunctorObjIso k H P ≪≫
      eqToIso ((MonoidAlgebra.mapDomainRingHom k H.subtype).finiteModulesRestrictScalars_obj_obj
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite H.subtype) M_P).symm))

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
          have hsmul : MonoidAlgebra.single h c • m = c • ρM h m := by rw [hs, smul_assoc]; rfl
          rw [hsmul]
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
            LinearMap.smul_apply, map_smul, _root_.Representation.ind_mk, one_mul, ← map_inv]
          congr 1
          simpa [_root_.Representation.IndV.mk, MonoidAlgebra.of_apply, Subgroup.smul_def] using
            (_root_.Representation.Coinvariants.mk_inv_tmul
              (ρ := (_root_.Representation.leftRegular k G).comp H.subtype) (τ := ρM)
              (MonoidAlgebra.single (1 : G) (1 : k)) m h).symm }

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
    change BalancedExtension.includeRight _ M (_root_.Representation.ofModule' M h m) =
      _root_.Representation.ofModule' _ (H.subtype h) (BalancedExtension.includeRight _ M m)
    rw [TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply,
      BalancedExtension.includeRight_apply, BalancedExtension.includeRight_apply,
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
  have hLHS : ((Rep.indResHomEquiv.{u, u, u, u} H.subtype A B) ψRep).hom m =
      ψRep.hom (_root_.Representation.IndV.mk H.subtype ρM 1 m) := rfl
  have hψ := hLHS.symm.trans (hψ0.trans (BalancedExtension.includeRight_apply m))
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
      change ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm (Φ ∘ₗ Ψ))
          (_root_.Representation.IndV.mk H.subtype ρM 1 m) =
        _root_.Representation.IndV.mk H.subtype ρM 1 m
      rw [_root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply,
        LinearMap.comp_apply]
      change (ρM.ind H.subtype).asModuleEquiv (Φ (Ψ (indMkOne (H := H) k M m))) = _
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
    BalancedExtension.lift_tmul]
  rfl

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
`Coinvariants.mk (single 1 1 ⊗ₜ m)`. -/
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

end SubgroupRestrictionAndInduction

end TauCeti
