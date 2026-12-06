/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback

/-!
# The end point of the Moore-path replacement and the replacement of the identity

For a map `p : E → B`, the total space `E' = {(e, γ) | γ starts at p e}` of its Moore-path
replacement has two maps to `B`: `p` after the projection `(e, γ) ↦ e`, and the end point map
`(e, γ) ↦ γ(ℓ)`. Moving the point `p e` along `γ` joins them, so they are homotopic
(`TauCeti.MooreReplacement.homotopic_comp_proj_endpoint`).

For the identity of `B`, the replacement is the space of Moore paths in `B` with their end point.
Its base change along a map `g : B' → B`, the space of pairs `(y, (e, γ))` of a point `y ∈ B'`
and a Moore path `γ` from `e` to `g y`, retracts onto `B'` up to homotopy: the projection to `B'`
is a homotopy equivalence, with homotopy inverse `y ↦ (y, (g y, const))`
(`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`). The homotopy is the vertical homotopy
`TauCeti.MooreReplacement.rightHomotopy` of the replacement of the Hurewicz fibration `id`, which
fixes the end points and so stays in the base change.

## Main definitions

* `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`: the projection from the base change along
  `g : B' → B` of the Moore-path replacement of the identity of `B` to `B'`, as a homotopy
  equivalence.

## Main results

* `TauCeti.MooreReplacement.homotopic_comp_proj_endpoint`: `p ∘ proj` is homotopic to the end
  point map.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

noncomputable section

namespace TauCeti.MooreReplacement

variable {E B B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']

/-- **The end point of the Moore-path replacement is homotopic to `p ∘ proj`**: moving the point
`p e` along the path `γ`, through the end points `γ(s ℓ)` of the truncations of `γ`, joins
`(e, γ) ↦ p e` to `(e, γ) ↦ γ(ℓ)`. -/
theorem homotopic_comp_proj_endpoint (p : C(E, B)) :
    (p.comp (proj p)).Homotopic (endpoint p) := by
  have h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (endpoint p))
    ⟨(shrinkHomotopy p).toHomotopy⟩
  rwa [← ContinuousMap.comp_assoc, endpoint_comp_incl, ContinuousMap.comp_id] at h

/-- The section `y ↦ (y, (g y, const))` of the base change along `g` of the Moore-path replacement
of the identity. -/
private def pullbackIdSection (g : C(B', B)) :
    C(B', MooreReplacementPullback (.id B) g) :=
  ⟨fun y ↦ ⟨(y, incl (.id B) (g y)), (endpoint_incl (p := .id B) (g y)).symm⟩,
    (continuous_id.prodMk ((incl (.id B)).continuous.comp g.continuous)).subtype_mk _⟩

/-- The vertical homotopy of the Moore-path replacement of the identity, from the identity to
`(y, (e, γ)) ↦ (y, (g y, const))` on its base change along `g`. -/
private def pullbackIdHomotopy (g : C(B', B)) :
    ContinuousMap.Homotopy (.id (MooreReplacementPullback (.id B) g))
      ((pullbackIdSection g).comp (ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B)))) :=
  -- the identity is a Hurewicz fibration, with the vertical homotopy `H` of its replacement
  have hid : IsHurewiczFibration (ContinuousMap.id B) := (Homeomorph.refl B).isHurewiczFibration
  let H := rightHomotopy hid
  { toFun tz := ⟨(tz.2.val.1, H (tz.1, tz.2.val.2)),
      tz.2.property.trans (DFunLike.congr_fun (H.prop tz.1) tz.2.val.2).symm⟩
    continuous_toFun := ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))))).subtype_mk _
    map_zero_left z := Subtype.ext (Prod.ext rfl (by simp [H]))
    -- the end point of `H` is the constant path at the end point of `γ`, which is `g y`
    map_one_left z :=
      have hz := congrFun (ContinuousMap.coe_pullbackFst ⇑g ⇑(endpoint (.id B))) z
      Subtype.ext (Prod.ext hz.symm ((ContinuousMap.HomotopyWith.apply_one _ _).trans
        (congrArg (incl (.id B)) ((apply_homotopyInverse hid z.val.2).trans
          ((endpoint_apply z.val.2).symm.trans ((congrArg g hz).trans z.property).symm))))) }

/-- **The base change of the Moore-path replacement of the identity retracts onto the base**: for
`g : B' → B`, the projection from the space of pairs `(y, (e, γ))` of a point `y ∈ B'` and a Moore
path `γ` from `e` to `g y` onto `B'` is a homotopy equivalence, with homotopy inverse
`y ↦ (y, (g y, const))`. -/
def pullbackIdHomotopyEquiv (g : C(B', B)) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback (.id B) g) B'
    where
  toFun := ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B))
  invFun := pullbackIdSection g
  left_inv := ⟨(pullbackIdHomotopy g).symm⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast
    (ContinuousMap.ext fun _ ↦ congrFun (ContinuousMap.coe_pullbackFst _ _) _).symm rfl⟩

/-- The homotopy equivalence `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` is the projection
`(y, (e, γ)) ↦ y`. -/
@[simp]
theorem pullbackIdHomotopyEquiv_apply (g : C(B', B))
    (z : MooreReplacementPullback (.id B) g) :
    pullbackIdHomotopyEquiv g z = z.val.1 :=
  congrFun (ContinuousMap.coe_pullbackFst _ _) z

/-- The homotopy inverse of `TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` sends `y` to the
constant path at `g y`. -/
@[simp]
theorem coe_pullbackIdHomotopyEquiv_symm_apply (g : C(B', B)) (y : B') :
    ((pullbackIdHomotopyEquiv g).symm y : B' × MooreReplacement (.id B)) =
      (y, incl (.id B) (g y)) :=
  (rfl)

end TauCeti.MooreReplacement
