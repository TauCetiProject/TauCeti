/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Induced
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.OfModule

/-!
# Induction of representations as a balanced extension of modules

For a subgroup `H ≤ G` and a `k[H]`-module `M` with compatible `k`-module structure, the
induced representation `(Representation.ofModule' M).ind H.subtype`, viewed as a `k[G]`-module,
is canonically isomorphic to the balanced scalar extension `k[G] ⊗_{k[H]} M` along
`k[H] → k[G]`.

## Main declarations

* `TauCeti.indMkOne`: the semilinear map `m ↦ [1 ⊗ m]` from `M` to the induced module.
* `TauCeti.balancedExtensionEquivIndAsModule`: the canonical `k[G]`-linear equivalence
  `k[G] ⊗_{k[H]} M ≃ₗ[k[G]] ((Representation.ofModule' M).ind H.subtype).asModule`.
-/

public section

open scoped MonoidAlgebra TensorProduct
open CategoryTheory

namespace TauCeti

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Group G]

/-- The map `m ↦ [1 ⊗ m]` from `M` to the `k[G]`-module of
`(Representation.ofModule' M).ind H.subtype`, semilinear along `k[H] → k[G]`. -/
noncomputable def indMkOne {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] :
    M →ₛₗ[MonoidAlgebra.mapDomainRingHom k H.subtype]
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind H.subtype).asModule := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let g0Lin : M →ₗ[k] (ρM.ind H.subtype).asModule :=
    (ρM.ind H.subtype).asModuleEquiv.symm.toLinearMap ∘ₗ
      _root_.Representation.IndV.mk H.subtype ρM 1
  exact
    { toFun := g0Lin
      map_add' := map_add g0Lin
      map_smul' := fun r m ↦ by
        have h := _root_.Representation.IntertwiningMap.apply_asAlgebraHom
          ((Rep.indResAdjunction.{u} k H.subtype).unit.app (Rep.of ρM)).hom r m
        simp only [TauCeti.Rep.indResAdjunction_unit_app_hom_apply] at h
        have hL : (((CategoryTheory.Functor.id (Rep k ↥H)).obj (Rep.of ρM)).ρ.asAlgebraHom
            r) m = r • m :=
          TauCeti.Representation.asAlgebraHom_ofModule'_apply M r m
        rw [hL] at h
        have hg : ∀ x : M, (ρM.ind H.subtype).asModuleEquiv (g0Lin x) =
            _root_.Representation.IndV.mk H.subtype ρM 1 x :=
          fun x ↦ (ρM.ind H.subtype).asModuleEquiv.apply_symm_apply _
        apply (ρM.ind H.subtype).asModuleEquiv.injective
        rw [hg, _root_.Representation.asModuleEquiv_map_smul, hg,
          MonoidAlgebra.mapDomainRingHom_apply,
          _root_.Representation.asAlgebraHom_mapDomain]
        exact h }

/-- Evaluation of `indMkOne`: it sends `m` to the class of `1 ⊗ m`. -/
theorem indMkOne_apply {H : Subgroup G} (M : Type u) [AddCommGroup M] [Module k M]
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
    rw [RingHom.id_apply]
    exact LinearMap.map_smul_of_tower_of_map_algebraMap
      (BalancedExtension.includeRight (MonoidAlgebra.mapDomainRingHom k H.subtype) M)
      (fun a ↦ by
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_algebraMap]) c m
  isIntertwining' h := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply,
      TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
    -- The goal mentions the application of the structure literal
    -- includeRightIntertwining itself; change unfolds its toFun to
    -- BalancedExtension.includeRight, without which the semilinearity step
    -- below does not apply to the goal as displayed.
    change BalancedExtension.includeRight _ M (MonoidAlgebra.single h 1 • m) =
      MonoidAlgebra.single (H.subtype h) 1 • BalancedExtension.includeRight _ M m
    exact (map_smulₛₗ (BalancedExtension.includeRight
      (MonoidAlgebra.mapDomainRingHom k H.subtype) M) (MonoidAlgebra.single h 1) m).trans (by
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single])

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
    have hcongr := congrArg (fun u : Rep.ind H.subtype A ⟶ Rep.ind H.subtype A ↦
      u.hom ((ρM.ind H.subtype).asModuleEquiv z)) hθ
    simp only [θL] at hcongr
    rw [Rep.hom_ofHom, Rep.hom_id,
      _root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply,
      LinearEquiv.symm_apply_apply] at hcongr
    exact (ρM.ind H.subtype).asModuleEquiv.injective hcongr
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

end TauCeti
