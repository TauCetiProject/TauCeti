/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.OfModule

/-!
# Induction of representations as a balanced extension of modules

For a group homomorphism `φ : H →* G` and a `k[H]`-module `M` with compatible `k`-module
structure, the induced representation `(Representation.ofModule' M).ind φ`, viewed as a
`k[G]`-module, is canonically isomorphic to the balanced scalar extension `k[G] ⊗_{k[H]} M`
along `k[H] → k[G]`.

## Main declarations

* `TauCeti.indMkOne`: the semilinear map `m ↦ [1 ⊗ m]` from `M` to the induced module.
* `TauCeti.balancedExtensionEquivIndAsModule`: the canonical `k[G]`-linear equivalence
  `k[G] ⊗_{k[H]} M ≃ₗ[k[G]] ((Representation.ofModule' M).ind φ).asModule`.
-/

public section

open scoped MonoidAlgebra TensorProduct
open CategoryTheory

namespace TauCeti

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Group G]

/-- The map `m ↦ [1 ⊗ m]` from `M` to the `k[G]`-module of
`(Representation.ofModule' M).ind φ`, semilinear along `k[H] → k[G]`. -/
noncomputable def indMkOne {H : Type u} [Group H] (φ : H →* G) (M : Type u)
    [AddCommGroup M] [Module k M] [Module k[H] M] [IsScalarTower k k[H] M] :
    M →ₛₗ[MonoidAlgebra.mapDomainRingHom k φ]
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModule := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let g0Lin : M →ₗ[k] (ρM.ind φ).asModule :=
    (ρM.ind φ).asModuleEquiv.symm.toLinearMap ∘ₗ
      _root_.Representation.IndV.mk φ ρM 1
  exact
    { toFun := g0Lin
      map_add' := map_add g0Lin
      map_smul' := fun r m ↦ by
        have h := _root_.Representation.IntertwiningMap.apply_asAlgebraHom
          ((Rep.indResAdjunction.{u} k φ).unit.app (Rep.of ρM)).hom r m
        simp only [TauCeti.Rep.indResAdjunction_unit_app_hom_apply] at h
        have hL : (((CategoryTheory.Functor.id (Rep k H)).obj (Rep.of ρM)).ρ.asAlgebraHom
            r) m = r • m :=
          TauCeti.Representation.asAlgebraHom_ofModule'_apply M r m
        rw [hL] at h
        have hg : ∀ x : M, (ρM.ind φ).asModuleEquiv (g0Lin x) =
            _root_.Representation.IndV.mk φ ρM 1 x :=
          fun x ↦ (ρM.ind φ).asModuleEquiv.apply_symm_apply _
        apply (ρM.ind φ).asModuleEquiv.injective
        rw [hg, _root_.Representation.asModuleEquiv_map_smul, hg,
          MonoidAlgebra.mapDomainRingHom_apply,
          _root_.Representation.asAlgebraHom_mapDomain]
        exact h }

/-- Evaluation of `indMkOne`: it sends `m` to the class of `1 ⊗ m`. -/
theorem indMkOne_apply {H : Type u} [Group H] (φ : H →* G) (M : Type u)
    [AddCommGroup M] [Module k M] [Module k[H] M] [IsScalarTower k k[H] M] (m : M) :
    indMkOne k φ M m =
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModuleEquiv.symm
        (_root_.Representation.IndV.mk φ
          (_root_.Representation.ofModule' (k := k) (G := H) M) 1 m) := (rfl)

/-- The inclusion `m ↦ 1 ⊗ m` of `M` into `k[G] ⊗_{k[H]} M` as an `H`-intertwining map, for a
`k`-module structure on the balanced extension compatible with its `k[G]`-module structure. -/
private noncomputable def includeRightIntertwining {H : Type u} [Group H] (φ : H →* G)
    (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)] :
    (_root_.Representation.ofModule' (k := k) (G := H) M).IntertwiningMap
      ((_root_.Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)).comp φ) where
  toFun := BalancedExtension.includeRight (MonoidAlgebra.mapDomainRingHom k φ) M
  map_add' := map_add _
  map_smul' c m := by
    rw [RingHom.id_apply]
    exact LinearMap.map_smul_of_tower_of_map_algebraMap
      (BalancedExtension.includeRight (MonoidAlgebra.mapDomainRingHom k φ) M)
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
      MonoidAlgebra.single (φ h) 1 • BalancedExtension.includeRight _ M m
    exact (map_smulₛₗ (BalancedExtension.includeRight
      (MonoidAlgebra.mapDomainRingHom k φ) M) (MonoidAlgebra.single h 1) m).trans (by
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single])

/-- The `k[G]`-linear map from induction to `k[G] ⊗_{k[H]} M` adjoint, under Frobenius
reciprocity, to `includeRightIntertwining`. -/
private noncomputable def indToBalancedExtension {H : Type u} [Group H] (φ : H →* G)
    (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)] :
    ((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModule →ₗ[k[G]]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M :=
  (TauCeti.Representation.ofModule'AsModuleEquiv _).toLinearMap ∘ₗ
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
      ((Rep.indResHomEquiv.{u, u, u, u} φ
        (Rep.of (_root_.Representation.ofModule' (k := k) (G := H) M))
        (Rep.of (_root_.Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)))).symm
        (Rep.ofHom (includeRightIntertwining k φ M))).hom

/-- `indToBalancedExtension` sends the class of `1 ⊗ m` to `1 ⊗ m`. -/
private theorem indToBalancedExtension_indMkOne {H : Type u} [Group H] (φ : H →* G)
    (M : Type u) [AddCommGroup M]
    [Module k M] [Module k[H] M] [IsScalarTower k k[H] M]
    [Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)]
    [IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M)]
    (m : M) :
    indToBalancedExtension k φ M (indMkOne k φ M m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) 1 m := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let Bmod := BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M
  let ρB := _root_.Representation.ofModule' (k := k) (G := G) Bmod
  let A : Rep.{u} k H := Rep.of ρM
  let B : Rep.{u} k G := Rep.of ρB
  let η : A ⟶ Rep.res φ B := Rep.ofHom (includeRightIntertwining k φ M)
  let ψRep : Rep.ind φ A ⟶ B := (Rep.indResHomEquiv.{u, u, u, u} φ A B).symm η
  have hψ0 := congrArg (fun u : A ⟶ Rep.res φ B ↦ u.hom m)
    ((Rep.indResHomEquiv.{u, u, u, u} φ A B).apply_symm_apply η)
  have hψ := (Rep.indResHomEquiv_hom_apply.{u, u, u, u} φ A B ψRep m).symm.trans
    (hψ0.trans (BalancedExtension.includeRight_apply m))
  let z := (ρM.ind φ).asModuleEquiv.symm (_root_.Representation.IndV.mk φ ρM 1 m)
  have h2 : (_root_.Representation.IntertwiningMap.equivLinearMapAsModule
      (ρM.ind φ) ρB ψRep.hom) z =
      ρB.asModuleEquiv.symm (ψRep.hom ((ρM.ind φ).asModuleEquiv z)) :=
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply _ z
  refine (congrArg (TauCeti.Representation.ofModule'AsModuleEquiv Bmod) h2).trans ?_
  rw [LinearEquiv.apply_symm_apply, hψ, TauCeti.Representation.ofModule'AsModuleEquiv_apply,
    _root_.Representation.asModuleEquiv_symm_apply]

/-- Canonical `k[G]`-linear equivalence between tensor induction `k[G] ⊗_{k[H]} M`
(`TauCeti.BalancedExtension`) and `(Representation.ofModule' M).ind φ`. -/
noncomputable def balancedExtensionEquivIndAsModule
    {H : Type u} [Group H] (φ : H →* G) (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] :
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M ≃ₗ[k[G]]
      ((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModule := by
  let ρM := _root_.Representation.ofModule' (k := k) (G := H) M
  let Bmod := BalancedExtension (MonoidAlgebra.mapDomainRingHom k φ) M
  let : Module k Bmod := Module.restrictScalars k k[G] Bmod
  have : IsScalarTower k k[G] Bmod := IsScalarTower.restrictScalars k k[G] Bmod
  let Φ := BalancedExtension.lift (indMkOne k φ M)
  let Ψ := indToBalancedExtension k φ M
  refine LinearEquiv.ofLinearMap Φ Ψ ?_ ?_
  · -- First inverse law. Transport `Φ ∘ₗ Ψ` and `LinearMap.id` to intertwiners of the
    -- induced representation via `IntertwiningMap.equivLinearMapAsModule.symm`; their
    -- underlying linear maps agree by `IndV.hom_ext_of_comp_mk_one` (the intertwining
    -- laws are the intertwiners' own, and on the generator `IndV.mk φ ρM 1 m` the
    -- composite is the identity by `indToBalancedExtension_indMkOne` and `lift_tmul`).
    let E := _root_.Representation.IntertwiningMap.equivLinearMapAsModule
      (ρM.ind φ) (ρM.ind φ)
    have hθ : (E.symm (Φ ∘ₗ Ψ)).toLinearMap = (E.symm (LinearMap.id)).toLinearMap := by
      apply _root_.Representation.IndV.hom_ext_of_comp_mk_one
      · intro h
        exact (E.symm (Φ ∘ₗ Ψ)).isIntertwining' h
      · intro h
        exact (E.symm (LinearMap.id)).isIntertwining' h
      · apply LinearMap.ext fun m ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        have h2 : (E.symm (Φ ∘ₗ Ψ)) (_root_.Representation.IndV.mk φ ρM 1 m) =
            _root_.Representation.IndV.mk φ ρM 1 m := by
          rw [_root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply,
            LinearMap.comp_apply, ← indMkOne_apply, indToBalancedExtension_indMkOne,
            BalancedExtension.lift_tmul, one_smul, indMkOne_apply,
            LinearEquiv.apply_symm_apply]
        have h3 : (E.symm (LinearMap.id)) (_root_.Representation.IndV.mk φ ρM 1 m) =
            _root_.Representation.IndV.mk φ ρM 1 m := by
          rw [_root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply,
            LinearMap.id_apply, LinearEquiv.apply_symm_apply]
        exact h2.trans h3.symm
    have hθθ : E.symm (Φ ∘ₗ Ψ) = E.symm (LinearMap.id) :=
      _root_.Representation.IntertwiningMap.ext hθ
    have hfin := congrArg E hθθ
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hfin
  · refine BalancedExtension.hom_ext fun m ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, BalancedExtension.lift_tmul, one_smul]
    exact indToBalancedExtension_indMkOne k φ M m

/-- Forward evaluation of `TauCeti.balancedExtensionEquivIndAsModule` on a pure tensor
`s ⊗ m`: it is `s` times the generator `indMkOne k φ M m`. -/
@[simp, grind =]
theorem balancedExtensionEquivIndAsModule_tmul
    {H : Type u} [Group H] (φ : H →* G) (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] (s : k[G]) (m : M) :
    balancedExtensionEquivIndAsModule k φ M
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) s m) =
      s • indMkOne k φ M m := by
  simp only [balancedExtensionEquivIndAsModule, LinearEquiv.coe_ofLinearMap,
    BalancedExtension.lift_tmul, indMkOne_apply]

/-- Inverse action of `TauCeti.balancedExtensionEquivIndAsModule` on the generator
`indMkOne k φ M m`. -/
@[simp, grind =]
theorem balancedExtensionEquivIndAsModule_symm_mk_one
    {H : Type u} [Group H] (φ : H →* G) (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] (m : M) :
    (balancedExtensionEquivIndAsModule k φ M).symm (indMkOne k φ M m) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ) 1 m := by
  apply (balancedExtensionEquivIndAsModule k φ M).injective
  rw [LinearEquiv.apply_symm_apply, balancedExtensionEquivIndAsModule_tmul, one_smul]

/-- The computation of the inverse of `TauCeti.balancedExtensionEquivIndAsModule` on a
general generator of the induced representation, stated on the module form of the generator:
the named module comparison `(Representation.ind φ).asModuleEquiv` transports
`Representation.IndV.mk φ ρ g m` to the induced module. The proof applies the equivalence
and reduces, via `balancedExtensionEquivIndAsModule_tmul` and `indMkOne_apply`, to the action
of `g⁻¹` on the identity generator, which `Representation.ind_mk` evaluates; every step goes
through the named comparisons `Representation.asModuleEquiv` and
`Representation.asAlgebraHom_single_one`, with no definitional unfolding of the generator. -/
private theorem balancedExtensionEquivIndAsModule_symm_asModuleEquiv_indMk
    {H : Type u} [Group H] (φ : H →* G) (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] (g : G) (m : M) :
    (balancedExtensionEquivIndAsModule k φ M).symm
        (((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModuleEquiv.symm
          (_root_.Representation.IndV.mk φ
            (_root_.Representation.ofModule' (k := k) (G := H) M) g m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single g⁻¹ 1) m := by
  apply (balancedExtensionEquivIndAsModule k φ M).injective
  rw [LinearEquiv.apply_symm_apply, balancedExtensionEquivIndAsModule_tmul, indMkOne_apply]
  apply (((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModuleEquiv).injective
  rw [_root_.Representation.asModuleEquiv_map_smul,
    _root_.Representation.asAlgebraHom_single_one]
  simp only [LinearEquiv.apply_symm_apply, _root_.Representation.ind_mk, one_mul,
    inv_inv]

/-- Inverse action of `TauCeti.balancedExtensionEquivIndAsModule` on a general generator
of the induced representation: the generator `Representation.IndV.mk φ ρ g m`, transported
to the induced module by the named comparison
`(Representation.ind φ).asModuleEquiv.symm`, goes to the balanced tensor of `m` with the
monomial `single g⁻¹ 1`. The rule is `@[simp↓]` so that it fires on the generator before
post-order simplification can unfold `Representation.IndV.mk` to its coinvariants
presentation. -/
@[simp↓, grind =]
theorem balancedExtensionEquivIndAsModule_symm_indMk
    {H : Type u} [Group H] (φ : H →* G) (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[H] M] [IsScalarTower k k[H] M] (g : G) (m : M) :
    (balancedExtensionEquivIndAsModule k φ M).symm
        (((_root_.Representation.ofModule' (k := k) (G := H) M).ind φ).asModuleEquiv.symm
          (_root_.Representation.IndV.mk φ
            (_root_.Representation.ofModule' (k := k) (G := H) M) g m)) =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k φ)
        (MonoidAlgebra.single g⁻¹ 1) m :=
  balancedExtensionEquivIndAsModule_symm_asModuleEquiv_indMk k φ M g m

end TauCeti
