/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
import TauCeti.RepresentationTheory.Invariants

/-!
# Additive representations from multiplicative distributive actions

Given a multiplicative distributive action of a monoid `G` on a commutative group `M`, Mathlib's
`Rep.ofMulDistribMulAction G M` views `Additive M` as a `ℤ`-linear representation of `G`. This file
supplies evaluation, kernel, and coefficient-transport lemmas for `Rep.ofMulDistribMulAction`:

* `Rep.toAdditive_ofMulDistribMulAction_ρ_apply`: pointwise action in `Rep.toAdditive`
  coordinates;
* `Rep.ofMulDistribMulAction_ρ_eq_neg_of_smul_eq_inv`: an element acting by inversion on `M` acts
  by negation on `Rep.ofMulDistribMulAction G M`;
* `Rep.mem_ker_applyAsHom_sub_of_smul_eq_self`: fixed points of `g : G` in `M` lie in the kernel
  of `ρ(g) - 𝟙`;
* `MulEquiv.ofMulDistribMulActionLinearEquiv`, `MulEquiv.ofMulDistribMulActionResHom`, and
  `MulEquiv.ofMulDistribMulActionResHom_hom_toLinearMap`: the `ℤ`-linear equivalence, intertwining
  morphism, and underlying linear map induced by action-intertwining equivalences `eM : M' ≃* M`
  and `eG : G ≃* G'`.
-/

public section

open CategoryTheory

namespace Rep

section NormAndAction

variable {G M : Type*}

/-- Evaluating the action on `Rep.ofMulDistribMulAction G M` in `Rep.toAdditive` coordinates. -/
theorem toAdditive_ofMulDistribMulAction_ρ_apply [Monoid G] [CommGroup M]
    [MulDistribMulAction G M] (g : G) (x : Rep.ofMulDistribMulAction G M) :
    Rep.toAdditive (M := G) (G := M) ((Rep.ofMulDistribMulAction G M).ρ g x) =
      Additive.ofMul (g • Additive.toMul (Rep.toAdditive (M := G) (G := M) x)) :=
  Rep.ofMulDistribMulAction_ρ_apply_apply g (Rep.toAdditive (M := G) (G := M) x)

/-- If `g : G` acts on `M` by inversion, then `g` acts by negation on the additive representation
`Rep.ofMulDistribMulAction G M`. -/
theorem ofMulDistribMulAction_ρ_eq_neg_of_smul_eq_inv [Monoid G] [CommGroup M]
    [MulDistribMulAction G M] {g : G} (hinv : ∀ m : M, g • m = m⁻¹)
    (x : Rep.ofMulDistribMulAction G M) :
    (Rep.ofMulDistribMulAction G M).ρ g x = -x := by
  apply (Rep.toAdditive (M := G) (G := M)).injective
  rw [toAdditive_ofMulDistribMulAction_ρ_apply, map_neg, hinv _, ofMul_inv, ofMul_toMul]

/-- An element `a : M` fixed by `g : G` defines an element in the kernel of `ρ(g) - 𝟙` on
`Rep.ofMulDistribMulAction G M`. -/
theorem mem_ker_applyAsHom_sub_of_smul_eq_self [CommMonoid G] [CommGroup M]
    [MulDistribMulAction G M] {g : G} {a : M} (ha : g • a = a) :
    (Rep.toAdditive (M := G) (G := M)).symm (Additive.ofMul a) ∈ LinearMap.ker
      (Rep.applyAsHom (Rep.ofMulDistribMulAction G M) g - 𝟙 _).hom.toLinearMap := by
  rw [LinearMap.mem_ker, Rep.applyAsHom_sub_id_apply]
  apply (Rep.toAdditive (M := G) (G := M)).injective
  rw [map_sub, map_zero, toAdditive_ofMulDistribMulAction_ρ_apply, AddEquiv.apply_symm_apply,
    toMul_ofMul, ha, sub_self]

end NormAndAction

end Rep

namespace MulEquiv

section CoefficientTransport

/-- The `ℤ`-linear equivalence between the underlying modules of `Rep.ofMulDistribMulAction G M`
and `Rep.ofMulDistribMulAction G' M'` induced by `eM : M' ≃* M`. -/
def ofMulDistribMulActionLinearEquiv {M M' : Type*} [CommGroup M] [CommGroup M']
    (eM : M' ≃* M) (G G' : Type*)
    [Monoid G] [MulDistribMulAction G M] [Monoid G'] [MulDistribMulAction G' M'] :
    (Rep.ofMulDistribMulAction G M).V ≃ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V :=
  ((Rep.toAdditive (M := G) (G := M)).trans
    ((MulEquiv.toAdditive eM.symm).trans
      (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv

/-- Pointwise action of `MulEquiv.ofMulDistribMulActionLinearEquiv` in additive coordinates. -/
theorem toAdditive_ofMulDistribMulActionLinearEquiv {G M G' M' : Type*}
    [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    [Monoid G'] [CommGroup M'] [MulDistribMulAction G' M']
    (eM : M' ≃* M) (a : Rep.ofMulDistribMulAction G M) :
    Rep.toAdditive (M := G') (G := M') (eM.ofMulDistribMulActionLinearEquiv G G' a) =
      Additive.ofMul (eM.symm (Additive.toMul (Rep.toAdditive (M := G) (G := M) a))) := by
  rw [ofMulDistribMulActionLinearEquiv, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    MulEquiv.toAdditive_apply_apply]

/-- The inverse of `ofMulDistribMulActionLinearEquiv` is induced by `eM.symm`. -/
@[simp]
theorem ofMulDistribMulActionLinearEquiv_symm {M M' : Type*} [CommGroup M] [CommGroup M']
    (eM : M' ≃* M) (G G' : Type*)
    [Monoid G] [MulDistribMulAction G M] [Monoid G'] [MulDistribMulAction G' M'] :
    (eM.ofMulDistribMulActionLinearEquiv G G').symm =
      eM.symm.ofMulDistribMulActionLinearEquiv G' G := by
  refine LinearEquiv.ext fun a ↦ (eM.ofMulDistribMulActionLinearEquiv G G').injective ?_
  apply (Rep.toAdditive (M := G') (G := M')).injective
  rw [LinearEquiv.apply_symm_apply, toAdditive_ofMulDistribMulActionLinearEquiv,
    toAdditive_ofMulDistribMulActionLinearEquiv, toMul_ofMul, MulEquiv.symm_symm,
    MulEquiv.symm_apply_apply, ofMul_toMul]

/-- `ofMulDistribMulActionLinearEquiv` intertwines the actions of `G` and `G'` when `eM` and `eG`
intertwine the underlying `MulDistribMulAction`s. -/
theorem ofMulDistribMulActionLinearEquiv_isIntertwining {G M G' M' : Type*}
    [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    [Monoid G'] [CommGroup M'] [MulDistribMulAction G' M']
    (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (g : G) :
    (eM.ofMulDistribMulActionLinearEquiv G G' : _ →ₗ[ℤ] _) ∘ₗ
        (Rep.ofMulDistribMulAction G M).ρ g =
      (Rep.ofMulDistribMulAction G' M').ρ (eG g) ∘ₗ
        (eM.ofMulDistribMulActionLinearEquiv G G' : _ →ₗ[ℤ] _) :=
  LinearMap.ext fun a ↦ (Rep.toAdditive (M := G') (G := M')).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      toAdditive_ofMulDistribMulActionLinearEquiv, Rep.toAdditive_ofMulDistribMulAction_ρ_apply,
      toMul_ofMul]
    exact congrArg Additive.ofMul (by simpa using (congrArg eM.symm (hsmul g (eM.symm _))).symm)

/-- The intertwining morphism `Rep.res eG.symm (Rep.ofMulDistribMulAction G M) ⟶
Rep.ofMulDistribMulAction G' M'` induced by action-intertwining equivalences `eM` and `eG`. -/
def ofMulDistribMulActionResHom {G G' : Type*} {M M' : Type _}
    [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    [Monoid G'] [CommGroup M'] [MulDistribMulAction G' M']
    (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) :
    Rep.res eG.symm.toMonoidHom (Rep.ofMulDistribMulAction G M) ⟶
      Rep.ofMulDistribMulAction G' M' :=
  Rep.ofHom
    { toLinearMap := (eM.ofMulDistribMulActionLinearEquiv G G' :
        (Rep.ofMulDistribMulAction G M).V →ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V)
      isIntertwining' := fun g' ↦ by
        rw [Rep.coe_res_obj_ρ', MulEquiv.coe_toMonoidHom]
        have h := eM.ofMulDistribMulActionLinearEquiv_isIntertwining eG hsmul (eG.symm g')
        rwa [MulEquiv.apply_symm_apply] at h }

/-- The underlying linear map of `MulEquiv.ofMulDistribMulActionResHom` is
`MulEquiv.ofMulDistribMulActionLinearEquiv`. -/
theorem ofMulDistribMulActionResHom_hom_toLinearMap {G G' : Type*} {M M' : Type _}
    [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    [Monoid G'] [CommGroup M'] [MulDistribMulAction G' M']
    (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) :
    (eM.ofMulDistribMulActionResHom eG hsmul).hom.toLinearMap =
      (eM.ofMulDistribMulActionLinearEquiv G G' :
        (Rep.ofMulDistribMulAction G M).V →ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V) := by
  exact congrArg Representation.IntertwiningMap.toLinearMap (Rep.hom_ofHom _)

/-- Pointwise evaluation of `MulEquiv.ofMulDistribMulActionResHom` in additive coordinates. -/
theorem toAdditive_ofMulDistribMulActionResHom_hom {G G' : Type*} {M M' : Type _}
    [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    [Monoid G'] [CommGroup M'] [MulDistribMulAction G' M']
    (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m)
    (a : Rep.ofMulDistribMulAction G M) :
    Rep.toAdditive (M := G') (G := M')
        ((eM.ofMulDistribMulActionResHom eG hsmul).hom a) =
      Additive.ofMul (eM.symm (Additive.toMul (Rep.toAdditive (M := G) (G := M) a))) := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply,
    ofMulDistribMulActionResHom_hom_toLinearMap]
  exact eM.toAdditive_ofMulDistribMulActionLinearEquiv a

end CoefficientTransport

end MulEquiv
