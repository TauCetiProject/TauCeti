/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Functorial isomorphism on group cohomology of multiplicative group actions

Given action-intertwining group equivalences `eM : M' ≃* M` and `eG : G ≃* G'` between abelian
groups `M` and `M'` with `MulDistribMulAction`s of `G` and `G'`, Mathlib's
`groupCohomology.mapIso` applied to `(MulEquiv.toAdditive eM.symm).toIntLinearEquiv` (transported
across `Rep.toAdditive`) produces an isomorphism
`MulEquiv.relabelCohomologyIso : Hⁿ(G, M) ≅ Hⁿ(G', M')`.

## Main definitions

* `MulEquiv.relabelCohomologyIso`: the isomorphism `Hⁿ(G, M) ≅ Hⁿ(G', M')`
  induced by action-intertwining equivalences `eM : M' ≃* M` and `eG : G ≃* G'`.

## Main results

* `MulEquiv.relabelCohomologyIso_hom`,
  `MulEquiv.relabelCohomologyIso_inv`: the forward and inverse maps of
  `relabelCohomologyIso` in terms of `groupCohomology.map`.
* `MulEquiv.relabelCohomologyIso_hom_H2π`: degree-`2` cocycle-level evaluation of
  `(relabelCohomologyIso eM eG hsmul 2).hom` on `H2π`.
-/

public section

namespace MulEquiv

open CategoryTheory _root_.groupCohomology

variable {G M G' M' : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
  [Group G'] [CommGroup M'] [MulDistribMulAction G' M']

private theorem toAdditive_relabelEquiv (eM : M' ≃* M)
    (x : Rep.ofMulDistribMulAction G M) :
    Rep.toAdditive (M := G') (G := M')
      ((((Rep.toAdditive (M := G) (G := M)).trans
        ((MulEquiv.toAdditive eM.symm).trans
          (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv :
          (Rep.ofMulDistribMulAction G M).V ≃ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V) x) =
      Additive.ofMul (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul) := by
  rw [AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply, MulEquiv.toAdditive_apply_apply]

private theorem relabel_isIntertwining (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (g : G) :
    (((Rep.toAdditive (M := G) (G := M)).trans
        ((MulEquiv.toAdditive eM.symm).trans
          (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv :
        (Rep.ofMulDistribMulAction G M).V →ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V) ∘ₗ
      (Rep.ofMulDistribMulAction G M).ρ g =
    (Rep.ofMulDistribMulAction G' M').ρ (eG g) ∘ₗ
      (((Rep.toAdditive (M := G) (G := M)).trans
          ((MulEquiv.toAdditive eM.symm).trans
            (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv :
          (Rep.ofMulDistribMulAction G M).V →ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V) := by
  refine LinearMap.ext fun x ↦ ?_
  set e' : (Rep.ofMulDistribMulAction G M).V ≃ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V :=
    ((Rep.toAdditive (M := G) (G := M)).trans
      ((MulEquiv.toAdditive eM.symm).trans
        (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv
  have he' : Rep.toAdditive (M := G') (G := M') (e' x) =
      Additive.ofMul (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul) :=
    toAdditive_relabelEquiv eM x
  -- `Rep.toAdditive` is `AddEquiv.refl _`, so `Rep.ofMulDistribMulAction_ρ_apply_apply` applies.
  have hL : (Rep.ofMulDistribMulAction G M).ρ g x =
      Additive.ofMul (g • (Rep.toAdditive (M := G) (G := M) x).toMul) := by
    have h := Rep.ofMulDistribMulAction_ρ_apply_apply g (Rep.toAdditive (M := G) (G := M) x)
    conv_lhs at h => rw [Rep.toAdditive_apply]
    exact h
  have hR : (Rep.ofMulDistribMulAction G' M').ρ (eG g) (e' x) =
      Additive.ofMul (eG g • eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul) := by
    have h := Rep.ofMulDistribMulAction_ρ_apply_apply (M := G') (eG g)
      (Rep.toAdditive (M := G') (G := M') (e' x))
    conv_lhs at h => rw [Rep.toAdditive_apply]
    rw [he', toMul_ofMul] at h
    exact h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hL, hR]
  have h := congrArg eM.symm (hsmul g (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul))
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply] at h
  exact congrArg Additive.ofMul h.symm

/-- **Isomorphism on group cohomology induced by relabelling coefficients and acting group.**
Equivalences `eM : M' ≃* M` and `eG : G ≃* G'` intertwining the actions induce an isomorphism
`Hⁿ(G, M) ≅ Hⁿ(G', M')` in every degree `n`. -/
noncomputable def relabelCohomologyIso (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (n : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction G M) n ≅
      groupCohomology (Rep.ofMulDistribMulAction G' M') n :=
  -- Keep `Rep.toAdditive` conjugation so `e'` carries `(Rep.ofMulDistribMulAction ..).hV2`
  -- rather than `Additive.intModule`, keeping `groupCohomology.mapIso_hom` well-typed.
  groupCohomology.mapIso eG
    ((Rep.toAdditive (M := G) (G := M)).trans
      ((MulEquiv.toAdditive eM.symm).trans
        (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv
    (relabel_isIntertwining eM eG hsmul) n

/-- The forward map of `relabelCohomologyIso` is `groupCohomology.map` along `eG.symm` and the
coefficient equivalence `eM.symm`. -/
theorem relabelCohomologyIso_hom (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (n : ℕ) :
    (eM.relabelCohomologyIso eG hsmul n).hom =
      groupCohomology.map eG.symm.toMonoidHom
        (Rep.ofHom
          (ρ := (Rep.res eG.symm.toMonoidHom (Rep.ofMulDistribMulAction G M)).ρ)
          (σ := (Rep.ofMulDistribMulAction G' M').ρ)
          ⟨(((Rep.toAdditive (M := G) (G := M)).trans
              ((MulEquiv.toAdditive eM.symm).trans
                (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv :
              (Rep.ofMulDistribMulAction G M).V →ₗ[ℤ] (Rep.ofMulDistribMulAction G' M').V),
            fun g' ↦ by
              have h := relabel_isIntertwining eM eG hsmul (eG.symm g')
              rwa [MulEquiv.apply_symm_apply] at h⟩) n :=
  (rfl)

/-- The inverse map of `relabelCohomologyIso` is `groupCohomology.map` along `eG` and the
coefficient equivalence `eM`. -/
theorem relabelCohomologyIso_inv (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (n : ℕ) :
    (eM.relabelCohomologyIso eG hsmul n).inv =
      groupCohomology.map eG.toMonoidHom
        (Rep.ofHom
          (ρ := (Rep.res eG.toMonoidHom (Rep.ofMulDistribMulAction G' M')).ρ)
          (σ := (Rep.ofMulDistribMulAction G M).ρ)
          ⟨(((Rep.toAdditive (M := G) (G := M)).trans
              ((MulEquiv.toAdditive eM.symm).trans
                (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv.symm :
              (Rep.ofMulDistribMulAction G' M').V →ₗ[ℤ] (Rep.ofMulDistribMulAction G M).V),
            fun g ↦ by
              have he := relabel_isIntertwining eM eG hsmul g
              rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc]
              exact (LinearEquiv.eq_comp_toLinearMap_symm _ _).2 he.symm⟩) n :=
  (rfl)

/-- On degree-`2` cocycle classes, `(eM.relabelCohomologyIso eG hsmul 2).hom` sends `H2π _ c` to
`H2π _ c'` whenever `c'` agrees with `eM.symm ∘ c ∘ (eG.symm × eG.symm)` in multiplicative
coordinates. -/
theorem relabelCohomologyIso_hom_H2π (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m)
    (c : cocycles₂ (Rep.ofMulDistribMulAction G M))
    (c' : cocycles₂ (Rep.ofMulDistribMulAction G' M'))
    (hc : ∀ g₁' g₂',
      (Rep.toAdditive (M := G') (G := M') (c' (g₁', g₂'))).toMul =
        eM.symm (Rep.toAdditive (M := G) (G := M) (c (eG.symm g₁', eG.symm g₂'))).toMul) :
    (eM.relabelCohomologyIso eG hsmul 2).hom (H2π _ c) = H2π _ c' := by
  rw [relabelCohomologyIso_hom, H2π_comp_map_apply]
  refine congrArg (H2π _)
    (cocycles₂_ext fun g₁' g₂' ↦ (Rep.toAdditive (M := G') (G := M')).injective ?_)
  rw [TauCeti.groupCohomology.mapCocycles₂_apply,
    ← Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_ofHom,
    Representation.IntertwiningMap.toLinearMap_mk, LinearEquiv.coe_coe,
    toAdditive_relabelEquiv]
  -- Both sides lie in `Additive M'`, so comparing `.toMul` suffices.
  apply Additive.toMul.injective
  rw [toMul_ofMul]
  exact (hc g₁' g₂').symm

end MulEquiv
