/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback

/-!
# The base change of the Moore-path replacement of the identity

For the identity of `B`, the Moore-path replacement is the space of Moore paths in `B` with their
end point. Its base change along a map `g : B' → B`, the space of pairs `(y, (e, γ))` of a point
`y ∈ B'` and a Moore path `γ` from `e` to `g y`, retracts onto `B'` up to homotopy: the projection
to `B'` is a homotopy equivalence, with homotopy inverse `y ↦ (y, (g y, const))`
(`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`). It is the base change along `g`
(`TauCeti.FiberHomotopyEquiv.pullback`) of the fibre homotopy equivalence between the Hurewicz
fibration `id` and its replacement (`TauCeti.MooreReplacement.fiberHomotopyEquiv`), followed by
the identification of the base change of `id` along `g` with `B'`. Moving the point `e` along `γ`
joins the map `(y, (e, γ)) ↦ e` to `g` after the projection
(`TauCeti.MooreReplacement.homotopic_proj_comp_pullbackSnd`).

## Main definitions

* `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`: the projection from the base change along
  `g : B' → B` of the Moore-path replacement of the identity of `B` to `B'`, as a homotopy
  equivalence.

## Main results

* `TauCeti.MooreReplacement.homotopic_proj_comp_pullbackSnd`: on the base change along `g`,
  `(y, (e, γ)) ↦ e` is homotopic to `(y, (e, γ)) ↦ g y`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

noncomputable section

namespace TauCeti.MooreReplacement

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']

/-- **On the base change of the replacement of the identity, `e` is homotopic to `g y`**: on the
base change along `g` of the Moore-path replacement of the identity of `B`, moving `e` along `γ`
joins `(y, (e, γ)) ↦ e` to `(y, (e, γ)) ↦ g y`. -/
theorem homotopic_proj_comp_pullbackSnd (g : C(B', B)) :
    ((proj (.id B)).comp (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B)))).Homotopic
      (g.comp (ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B)))) := by
  have h := (homotopic_comp_proj_endpoint (.id B)).comp
    (ContinuousMap.Homotopic.refl (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B))))
  -- the end point of `γ` is `g y`
  have hsq : (endpoint (.id B)).comp (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B))) =
      g.comp (ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B))) :=
    ContinuousMap.ext fun z ↦ by simp
  rwa [ContinuousMap.id_comp, hsq] at h

/-- The identity of `B` is a Hurewicz fibration. -/
private theorem isHurewiczFibration_id : IsHurewiczFibration (ContinuousMap.id B) :=
  (Homeomorph.refl B).isHurewiczFibration

/-- The base change along `g` of the identity of `B` is `B'`: `(y, e) ↦ y`, with inverse
`y ↦ (y, g y)`. -/
private def pullbackIdHomeomorph (g : C(B', B)) :
    Function.Pullback ⇑g ⇑(ContinuousMap.id B) ≃ₜ B' where
  toFun z := z.val.1
  invFun y := ⟨(y, g y), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := Function.Pullback.continuous_fst
  continuous_invFun := (continuous_id.prodMk g.continuous).subtype_mk _

/-- **The base change of the Moore-path replacement of the identity retracts onto the base**: for
`g : B' → B`, the projection from the space of pairs `(y, (e, γ))` of a point `y ∈ B'` and a Moore
path `γ` from `e` to `g y` onto `B'` is a homotopy equivalence, with homotopy inverse
`y ↦ (y, (g y, const))`. It is the base change along `g` of the fibre homotopy equivalence
between `id` and its replacement. -/
def pullbackIdHomotopyEquiv (g : C(B', B)) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback (.id B) g) B' :=
  ((fiberHomotopyEquiv isHurewiczFibration_id).symm.pullback ⇑g).toHomotopyEquiv.trans
    (pullbackIdHomeomorph g).toHomotopyEquiv

/-- The homotopy equivalence `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` is the projection
`(y, (e, γ)) ↦ y`. -/
@[simp]
theorem pullbackIdHomotopyEquiv_apply (g : C(B', B))
    (z : MooreReplacementPullback (.id B) g) :
    pullbackIdHomotopyEquiv g z = z.val.1 := by
  rw [pullbackIdHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, FiberHomotopyEquiv.toHomotopyEquiv_apply]
  exact congrArg Prod.fst (FiberHomotopyEquiv.coe_pullback_toFun_apply _ _ z)

/-- The homotopy inverse of `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` sends `y` to the
constant path at `g y`. -/
@[simp]
theorem coe_pullbackIdHomotopyEquiv_symm_apply (g : C(B', B)) (y : B') :
    ((pullbackIdHomotopyEquiv g).symm y : B' × MooreReplacement (.id B)) =
      (y, incl (.id B) (g y)) := by
  rw [pullbackIdHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm_trans,
    ContinuousMap.HomotopyEquiv.trans_apply, ← Homeomorph.symm_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, FiberHomotopyEquiv.toHomotopyEquiv_symm_apply,
    FiberHomotopyEquiv.coe_pullback_invFun_apply, FiberHomotopyEquiv.symm_invFun,
    fiberHomotopyEquiv_toFun]
  rfl

end TauCeti.MooreReplacement
