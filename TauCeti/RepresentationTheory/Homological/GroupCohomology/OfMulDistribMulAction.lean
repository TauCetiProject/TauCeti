/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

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
-/

public section

namespace MulEquiv

open CategoryTheory _root_.groupCohomology

variable {G M G' M' : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
  [Group G'] [CommGroup M'] [MulDistribMulAction G' M']

/-- **Isomorphism on group cohomology induced by relabelling coefficients and acting group.**
Equivalences `eM : M' ≃* M` and `eG : G ≃* G'` intertwining the actions induce an isomorphism
`Hⁿ(G, M) ≅ Hⁿ(G', M')` in every degree `n`. -/
@[expose] noncomputable def relabelCohomologyIso (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) (n : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction G M) n ≅
      groupCohomology (Rep.ofMulDistribMulAction G' M') n :=
  groupCohomology.mapIso eG
    -- Keep `Rep.toAdditive` conjugation so `e'` carries `(Rep.ofMulDistribMulAction ..).hV2`
    -- rather than `Additive.intModule`, keeping `groupCohomology.mapIso_hom` well-typed under `rw`.
    ((Rep.toAdditive (M := G) (G := M)).trans
      ((MulEquiv.toAdditive eM.symm).trans
        (Rep.toAdditive (M := G') (G := M')).symm)).toIntLinearEquiv
    (fun g ↦ LinearMap.ext fun x ↦ (Rep.toAdditive (M := G') (G := M')).injective <| by
      have h1 : Rep.toAdditive (M := G) (G := M) ((Rep.ofMulDistribMulAction G M).ρ g x) =
          Additive.ofMul (g • (Rep.toAdditive (M := G) (G := M) x).toMul) :=
        (Rep.toAdditive_apply _).trans <|
          (congrArg ((Rep.ofMulDistribMulAction G M).ρ g) (Rep.toAdditive_apply x).symm).trans <|
            (Rep.ofMulDistribMulAction_ρ_apply_apply g (Rep.toAdditive (M := G) (G := M) x)).trans
              (Rep.toAdditive_apply _).symm
      have h2 : Rep.toAdditive (M := G') (G := M')
          ((Rep.ofMulDistribMulAction G' M').ρ (eG g)
            ((Rep.toAdditive (M := G') (G := M')).symm
              (Additive.ofMul (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul)))) =
          Additive.ofMul (eG g • eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul) := by
        have hsymm : (Rep.toAdditive (M := G') (G := M')).symm
            (Additive.ofMul (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul)) =
            Additive.ofMul (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul) :=
          (Rep.toAdditive_apply _).symm.trans
            ((Rep.toAdditive (M := G') (G := M')).apply_symm_apply _)
        refine (Rep.toAdditive_apply _).trans ?_
        refine (congrArg ((Rep.ofMulDistribMulAction G' M').ρ (eG g)) hsymm).trans ?_
        refine (Rep.ofMulDistribMulAction_ρ_apply_apply (M := G') (eG g) _).trans ?_
        rw [toMul_ofMul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddEquiv.coe_toIntLinearEquiv,
        AddEquiv.trans_apply, AddEquiv.apply_symm_apply, MulEquiv.toAdditive_apply_apply,
        h1, h2, toMul_ofMul]
      exact congrArg Additive.ofMul (by
        have h := congrArg eM.symm (hsmul g (eM.symm (Rep.toAdditive (M := G) (G := M) x).toMul))
        rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply] at h
        exact h.symm))
    n

end MulEquiv
