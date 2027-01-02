/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Projection

-- The comparison proof needs the unexposed identification of `indFDRepForgetIso` with
-- `Rep.mkIso (indFDRepForgetEquiv _)`.
import all TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# The projection formula on finite-dimensional representations

For a finite-index subgroup `S ≤ G` over a field `k`, this file specializes the projection formula
`TauCeti.indProjectionEquiv` of `TauCeti/RepresentationTheory/Induction/Projection.lean` to
finite-dimensional representations, as

`Ind_S^G (A ⊗ Res_S^G B) ≅ (Ind_S^G A) ⊗ B`  in  `FDRep k G`.

The field and the group may lie in different universes. We transport the equivalence on Mathlib's
induced carriers to the small carriers of `TauCeti.indFDRep` via `TauCeti.indFDRepForgetEquiv`,
tensoring the inverse comparison with the identity on `B` using `Representation.Equiv.tprod`.

## Main definitions

* `FDRep.indFDRepProjection`: the projection formula in `FDRep k G` for a finite-index subgroup.

## Main statements

* `FDRep.indFDRepProjection_hom_apply_mk`: the forward map on generators, with the inverse
  action on the second tensor factor.
* `FDRep.forget₂_map_indFDRepProjection_hom`: what `FDRep.indFDRepProjection` is, read through
  the forgetful functor when `k` and `G` share a universe, as required by `TauCeti.indProjection`.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

namespace FDRep

universe u v

section

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]

/-- **The projection formula on finite-dimensional representations**,
`Ind_S^G (A ⊗ Res_S^G B) ≅ (Ind_S^G A) ⊗ B` in `FDRep k G`.

On isomorphism classes this becomes the statement that induction is a homomorphism of modules over
the representation ring, `TauCeti.repRingInd_mul_repRingRes`. -/
noncomputable def indFDRepProjection (A : FDRep k S) (B : FDRep k G) :
    indFDRep (A ⊗ (Action.res (FGModuleCat k) S.subtype).obj B) ≅ indFDRep A ⊗ B := by
  let R : FDRep k S := (Action.res (FGModuleCat k) S.subtype).obj B
  let e := (indFDRepForgetEquiv (A ⊗ R)).trans ((FDRep.tprodEquiv A R).ind S.subtype)
  let f := ((indFDRepForgetEquiv A).symm.tprod (.refl B.ρ)).trans
    (FDRep.tprodEquiv (indFDRep A) B).symm
  exact ((e.trans (indProjectionEquiv S.subtype A.ρ B.ρ)).trans f).toFDRepIso

/-- On the induced carriers, the projection sends `⟦g ⊗ (a ⊗ b)⟧` to `⟦g ⊗ a⟧ ⊗ ρ_B(g⁻¹) b`.
As for `TauCeti.indProjectionHom_apply_mk`, this is not a `simp` lemma because `simp` unfolds
`Representation.IndV.mk`. -/
theorem indFDRepProjection_hom_apply_mk (A : FDRep k S) (B : FDRep k G)
    (g : G) (a : A) (b : B) :
    (indFDRepProjection A B).hom.hom.hom
        ((indFDRepForgetEquiv (A ⊗ (Action.res (FGModuleCat k) S.subtype).obj B)).symm
          (Representation.IndV.mk S.subtype _ g (a ⊗ₜ[k] b))) =
      (indFDRepForgetEquiv A).symm (Representation.IndV.mk S.subtype _ g a) ⊗ₜ[k] B.ρ g⁻¹ b := by
  -- Evaluate each factor separately: rewriting the whole composite with `trans_apply` makes
  -- Lean reconstruct the module instances across the forgotten and carried tensor actions.
  let R : FDRep k S := (Action.res (FGModuleCat k) S.subtype).obj B
  let t := FDRep.tprodEquiv A R
  have hInd := (congrArg (t.ind S.subtype) ((indFDRepForgetEquiv (A ⊗ R)).apply_symm_apply
      (Representation.IndV.mk S.subtype _ g (a ⊗ₜ[k] b)))).trans <|
    (Representation.Equiv.ind_mk S.subtype t g (a ⊗ₜ[k] b)).trans
      (congrArg (Representation.IndV.mk S.subtype (Representation.tprod A.ρ R.ρ) g)
        (FDRep.tprodEquiv_apply A R (a ⊗ₜ[k] b)))
  have hProj := (congrArg (indProjectionEquiv S.subtype A.ρ B.ρ) hInd).trans
    ((indProjectionEquiv_apply S.subtype A.ρ B.ρ _).trans
      (indProjectionHom_apply_mk S.subtype A.ρ B.ρ g a b))
  have hTensor := (congrArg ((indFDRepForgetEquiv A).symm.tprod (.refl B.ρ)) hProj).trans
    (Representation.Equiv.tprod_tmul (indFDRepForgetEquiv A).symm (.refl B.ρ) _ _)
  dsimp only [indFDRepProjection]
  -- The lemma rebundles the actions with `FDRep.of`, while the goal uses `indFDRep (A ⊗ R)`
  -- and `indFDRep A ⊗ B`. Matching these endpoints requires unfolding `forget₂` and `FDRep.ρ`
  -- beyond the transparency of `rw` or `simp only`.
  erw [Representation.Equiv.toFDRepIso_hom_hom_hom]
  exact (congrArg (FDRep.tprodEquiv (indFDRep A) B).symm hTensor).trans
    (FDRep.tprodEquiv_symm_apply (indFDRep A) B _)

end

/-- Read through the fully faithful `forget₂ (FDRep k G) (Rep k G)`, the forward direction of
`FDRep.indFDRepProjection` is the `Rep`-level projection formula conjugated by the small-carrier
comparisons `TauCeti.indFDRepForgetIso`. -/
theorem forget₂_map_indFDRepProjection_hom {k G : Type u} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) (B : FDRep k G) :
    (forget₂ (FDRep k G) (Rep k G)).map (indFDRepProjection A B).hom =
      (indFDRepForgetIso (A ⊗ (Action.res (FGModuleCat k) S.subtype).obj B)).hom ≫
        (indProjection S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)
            ((forget₂ (FDRep k G) (Rep k G)).obj B)).hom ≫
          (((indFDRepForgetIso A).symm ⊗ᵢ
              Iso.refl ((forget₂ (FDRep k G) (Rep k G)).obj B)).hom ≫
            eqToHom (FDRep.forget₂_obj_tensor (indFDRep A) B).symm) := by
  let X := (forget₂ (FDRep k S) (Rep k S)).obj A
  let Y := (forget₂ (FDRep k G) (Rep k G)).obj B
  let f := ((indFDRepForgetIso A).symm ⊗ᵢ Iso.refl Y).hom ≫
    eqToHom (FDRep.forget₂_obj_tensor (indFDRep A) B).symm
  refine (Iso.inv_comp_eq _).mp ?_
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (Representation.IndV.hom_ext S.subtype (X ⊗ Rep.res S.subtype Y).ρ fun g ↦
      TensorProduct.ext' fun a b ↦ ?_))
  -- On pure tensors `f` applies the inverse carrier comparison on the left; the final
  -- `eqToHom` only identifies two names for the same tensor product.
  exact (A.indFDRepProjection_hom_apply_mk B g a b).trans
    (congrArg f.hom (indProjection_hom_hom_apply S.subtype X Y g a b)).symm

end FDRep
