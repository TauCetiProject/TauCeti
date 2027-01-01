/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Twist.AbsDet
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal

/-!
# Twisting the modules of compact weights by a power of `|det|`

The twist of the `(𝔤𝔩₂(ℂ), O(2))`-module `TauCeti.CompactWeightModule k μ` of all compact weights by
`|det| ^ s` is `TauCeti.CompactWeightModule k (μ + 2s)`: the trace of the identity matrix is `2`, so
the central scalar moves by `2s`, and nothing else changes. The isomorphism is the identity on the
coordinates in the weight vectors, so it restricts to the submodules of the vectors supported on a
set of weights, such as the principal series, the discrete series and the irreducible
finite-dimensional modules.

## Main definitions

* `TauCeti.CompactWeightModule.absDetTwistHom k μ s`: the isomorphism from
  `CompactWeightModule k μ ⊗ |det| ^ s` to `CompactWeightModule k (μ + 2s)`.
* `TauCeti.CompactWeightModule.absDetTwistHomOfSupported`: its restriction to the modules on the
  vectors supported on a set of weights, with the action of `O(2)` twisted by `det^δ`.

## Main results

* `TauCeti.CompactWeightModule.absDetTwistHom_bijective`,
  `TauCeti.CompactWeightModule.absDetTwistHomOfSupported_bijective`: they are isomorphisms.
-/

public section

noncomputable section

open LieAlgebra Matrix

namespace TauCeti.CompactWeightModule

open LieCharacterTwist

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

section Ambient

variable (k μ s : ℂ)

/-- **The twist of `CompactWeightModule k μ` by `|det| ^ s` is `CompactWeightModule k (μ + 2s)`**:
the map that preserves the coordinates in the weight vectors, which is an isomorphism of
`(𝔤𝔩₂(ℂ), O(2))`-modules by `TauCeti.CompactWeightModule.absDetTwistHom_bijective`. -/
def absDetTwistHom :
    ((gkModule k μ).twist (GKModule.absDetPairCharacter (Fin 2) (.ofAdd s))).Hom
      (gkModule k (μ + 2 * s)) where
  toLieModuleHom :=
    { toLinearMap := ((LieCharacterTwist.linearEquiv _ _).trans
        ((equivFinsupp k μ).trans (equivFinsupp k (μ + 2 * s)).symm)).toLinearMap
      map_lie' := fun {x v} ↦ (equivFinsupp k (μ + 2 * s)).injective <| by
        have hx : compactCoordOne x = x.trace / 2 := by
          rw [compactCoordOne_apply, trace_fin_two]
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
          LinearEquiv.trans_apply, LieCharacterTwist.linearEquiv_apply,
          LinearEquiv.apply_symm_apply, equivFinsupp_lie, ofTwist_lie, map_add, map_smul,
          compactRep_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hx,
          GKModule.toLieCharacter_absDetPairCharacter_apply, toAdd_ofAdd]
        module }
  map_ρ g v := (equivFinsupp k (μ + 2 * s)).injective <| by
    simp only [LieModuleHom.coe_mk, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LieCharacterTwist.linearEquiv_apply, LinearEquiv.apply_symm_apply, GKModule.ofTwist_twist_ρ,
      GKModule.toMonoidHom_absDetPairCharacter, one_apply, Units.val_one, one_smul, gkModule_ρ]
    exact equivFinsupp_orthogonalRep_congr g (by rw [LinearEquiv.apply_symm_apply])

/-- The isomorphism `CompactWeightModule k μ ⊗ |det| ^ s ≅ CompactWeightModule k (μ + 2s)` preserves
the coordinates in the weight vectors. -/
@[simp]
theorem equivFinsupp_absDetTwistHom (v) :
    equivFinsupp k (μ + 2 * s) (absDetTwistHom k μ s v) = equivFinsupp k μ (ofTwist v) := by
  rw [absDetTwistHom, GKModule.Hom.coe_mk, LieModuleHom.coe_mk, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LieCharacterTwist.linearEquiv_apply]

/-- **`CompactWeightModule k μ ⊗ |det| ^ s ≅ CompactWeightModule k (μ + 2s)`**: the morphism
`TauCeti.CompactWeightModule.absDetTwistHom` is bijective. -/
theorem absDetTwistHom_bijective : Function.Bijective (absDetTwistHom k μ s) := by
  rw [absDetTwistHom, GKModule.Hom.coe_mk, LieModuleHom.coe_mk, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.bijective _

end Ambient

section Supported

variable {k μ s : ℂ} {S : Set ℤ} {δ : ZMod 2}
  {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
  {N' : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k (μ + 2 * s))}
  {P : GKModule (orthogonalAd (Fin 2)) N} {P' : GKModule (orthogonalAd (Fin 2)) N'}

/-- **Twisting a module of compact weights by `|det| ^ s`**: let `N ⊆ CompactWeightModule k μ` and
`N' ⊆ CompactWeightModule k (μ + 2s)` consist of the vectors supported on the same set `S` of
weights, with `O(2)` acting on both by the twist by `det^δ` of
`TauCeti.CompactWeightModule.orthogonalRep`. The restriction of
`TauCeti.CompactWeightModule.absDetTwistHom` is an isomorphism from `N ⊗ |det| ^ s` to `N'`, by
`TauCeti.CompactWeightModule.absDetTwistHomOfSupported_bijective`. -/
def absDetTwistHomOfSupported (hN : ∀ {v}, v ∈ N ↔ equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S)
    (hN' : ∀ {v}, v ∈ N' ↔ equivFinsupp k (μ + 2 * s) v ∈ Finsupp.supported ℂ ℂ S)
    (hP : ∀ g (v : N), (P.ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v)
    (hP' : ∀ g (v : N'), (P'.ρ g v : CompactWeightModule k (μ + 2 * s)) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k (μ + 2 * s) g v) :
    (P.twist (GKModule.absDetPairCharacter (Fin 2) (.ofAdd s))).Hom P' where
  toLieModuleHom := ((absDetTwistHom k μ s).toLieModuleHom.comp
    (LieCharacterTwist.map _ N.incl)).codRestrict N' fun v ↦ by
      rw [LieModuleHom.comp_apply, GKModule.Hom.coe_toLieModuleHom, hN',
        equivFinsupp_absDetTwistHom, ofTwist_map, LieSubmodule.incl_apply]
      exact hN.1 (ofTwist v).property
  map_ρ g v := Subtype.ext <| (equivFinsupp k (μ + 2 * s)).injective <| by
    simp only [LieModuleHom.codRestrict_apply, LieModuleHom.comp_apply,
      GKModule.Hom.coe_toLieModuleHom, hP', hP, map_smul, equivFinsupp_absDetTwistHom, ofTwist_map,
      LieSubmodule.incl_apply, GKModule.ofTwist_twist_ρ, GKModule.toMonoidHom_absDetPairCharacter,
      one_apply, Units.val_one, one_smul]
    exact congrArg _ (equivFinsupp_orthogonalRep_congr g (by simp))

variable (hN : ∀ {v}, v ∈ N ↔ equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S)
  (hN' : ∀ {v}, v ∈ N' ↔ equivFinsupp k (μ + 2 * s) v ∈ Finsupp.supported ℂ ℂ S)
  (hP : ∀ g (v : N), (P.ρ g v : CompactWeightModule k μ) =
    ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v)
  (hP' : ∀ g (v : N'), (P'.ρ g v : CompactWeightModule k (μ + 2 * s)) =
    ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k (μ + 2 * s) g v)

/-- The isomorphism `TauCeti.CompactWeightModule.absDetTwistHomOfSupported` preserves the
coordinates in the weight vectors. -/
@[simp]
theorem equivFinsupp_absDetTwistHomOfSupported (v) :
    equivFinsupp k (μ + 2 * s) (absDetTwistHomOfSupported hN hN' hP hP' v) =
      equivFinsupp k μ (ofTwist v : N) := by
  rw [absDetTwistHomOfSupported, GKModule.Hom.coe_mk, LieModuleHom.codRestrict_apply,
    LieModuleHom.comp_apply, GKModule.Hom.coe_toLieModuleHom, equivFinsupp_absDetTwistHom,
    ofTwist_map, LieSubmodule.incl_apply]

/-- **`N ⊗ |det| ^ s ≅ N'`** for the modules `N` and `N'` with central scalars `μ` and `μ + 2s` on
the same set of weights: the morphism `TauCeti.CompactWeightModule.absDetTwistHomOfSupported` is
bijective. -/
theorem absDetTwistHomOfSupported_bijective :
    Function.Bijective (absDetTwistHomOfSupported hN hN' hP hP') := by
  refine ⟨fun v w h ↦ ofTwist_injective <| Subtype.ext <| (equivFinsupp k μ).injective ?_,
    fun w ↦ ?_⟩
  · rw [← equivFinsupp_absDetTwistHomOfSupported hN hN' hP hP', h,
      equivFinsupp_absDetTwistHomOfSupported]
  · let v := (equivFinsupp k μ).symm (equivFinsupp k (μ + 2 * s) w)
    have hv : v ∈ N := hN.2 (by rw [LinearEquiv.apply_symm_apply]; exact hN'.1 w.property)
    refine ⟨toTwist _ ⟨v, hv⟩, Subtype.ext <| (equivFinsupp k (μ + 2 * s)).injective ?_⟩
    rw [equivFinsupp_absDetTwistHomOfSupported, ofTwist_toTwist, LinearEquiv.apply_symm_apply]

end Supported

end TauCeti.CompactWeightModule
