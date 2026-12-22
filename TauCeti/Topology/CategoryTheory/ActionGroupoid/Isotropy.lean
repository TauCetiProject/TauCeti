/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Isotropy
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.ProperAction.Basic

import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The isotropy groups of a topological action groupoid

For an action of a group `G` on `X`, the isotropy group of the action groupoid `G ⋉ X` at the
object of `x` is the stabilizer of `x`, an arrow being sent to its label
(`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`). When `G` and `X` are topological
spaces, the isotropy group carries the subspace topology of the total arrows
(`TauCeti.Isotropy.isEmbedding_arrow`), and the total arrows carry the topology of their labels
and sources (`TauCeti.ActionGroupoid.arrowHomeomorph`). As the source of an isotropy arrow at `x`
is `x` itself, its label alone determines it, so the identification of the isotropy group with
the stabilizer, with the subspace topology of `G`, is a homeomorphism
(`TauCeti.ActionGroupoid.isotropyContinuousMulEquivStabilizer`). Properness of the actions of
the isotropy groups on the fibres of an equivariant map may thus be read off from properness of
the action of `G` (`TauCeti.ActionGroupoid.properSMul_isotropy`).

## Main definitions

* `TauCeti.ActionGroupoid.isotropyContinuousMulEquivStabilizer`: the isotropy group of `G ⋉ X`
  at `x` is isomorphic to the stabilizer of `x` as a topological group.

## Main results

* `TauCeti.ActionGroupoid.isEmbedding_isotropy_label`: the label of an isotropy arrow at `x` is a
  topological embedding of the isotropy group into `G`.
* `TauCeti.ActionGroupoid.properSMul_isotropy`: if `G` acts properly on `X`, the isotropy group
  of `G ⋉ Y` at `y` acts properly on the fibre over `y` of an equivariant map `f : X →[G] Y`.
-/

public section

open CategoryTheory Topology MulAction
open CategoryTheory.ActionCategory

namespace TauCeti.ActionGroupoid

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]

variable (G) in
/-- **The isotropy group of a topological action groupoid is the stabilizer.** The isotropy group
of `G ⋉ X` at the object of `x`, with the subspace topology of the total arrows, is isomorphic as a
topological group to the stabilizer of `x`, with the subspace topology of `G`: an arrow is sent to
its label. -/
noncomputable def isotropyContinuousMulEquivStabilizer (x : X) :
    Isotropy (ActionCategory G X) (objEquiv G X x) ≃ₜ* stabilizer G x where
  toMulEquiv := isotropyMulEquivStabilizer G x
  continuous_toFun := continuous_induced_rng.2 <|
    ((continuous_label G X).comp Isotropy.isEmbedding_arrow.continuous).congr fun g ↦
      (coe_isotropyMulEquivStabilizer_apply x g).symm
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    -- The arrow labelled `g` from `x` to itself has label-source coordinates `(g, x)`.
    have h : Isotropy.arrow ∘ (isotropyMulEquivStabilizer G x).invFun =
        (arrowHomeomorph G X).symm ∘ fun g : stabilizer G x ↦ ((g : G), x) :=
      funext fun g ↦ ((arrowHomeomorph G X).symm_apply_eq.2 <| by
        rw [Function.comp_apply, MulEquiv.invFun_eq_symm, arrowHomeomorph_apply]
        exact Prod.ext (hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply x g).symm
          ((coe_back (M := G) x).symm.trans (congrArg ActionCategory.back
            (left_arrow_isotropyMulEquivStabilizer_symm_apply x g).symm))).symm
    rw [h]
    exact (arrowHomeomorph G X).symm.continuous.comp
      (continuous_subtypeVal.prodMk continuous_const)

/-- The stabilizer element corresponding to an isotropy arrow is its label. -/
@[simp]
theorem coe_isotropyContinuousMulEquivStabilizer_apply (x : X)
    (g : Isotropy (ActionCategory G X) (objEquiv G X x)) :
    (isotropyContinuousMulEquivStabilizer G x g : G) = g.arrow.hom.hom :=
  coe_isotropyMulEquivStabilizer_apply x g

/-- The inverse of `isotropyContinuousMulEquivStabilizer` is that of
`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`. -/
@[simp]
theorem isotropyContinuousMulEquivStabilizer_symm_apply (x : X) (g : stabilizer G x) :
    (isotropyContinuousMulEquivStabilizer G x).symm g = (isotropyMulEquivStabilizer G x).symm g :=
  (rfl)

variable (G) in
/-- **The label embeds the isotropy group.** Sending an isotropy arrow of `G ⋉ X` at `x` to its
label is a topological embedding of the isotropy group into `G`, with image the stabilizer of
`x`. -/
theorem isEmbedding_isotropy_label (x : X) :
    IsEmbedding fun g : Isotropy (ActionCategory G X) (objEquiv G X x) ↦ g.arrow.hom.hom := by
  have h : (fun g : Isotropy (ActionCategory G X) (objEquiv G X x) ↦ g.arrow.hom.hom) =
      Subtype.val ∘ isotropyContinuousMulEquivStabilizer G x :=
    funext fun g ↦ (coe_isotropyContinuousMulEquivStabilizer_apply x g).symm
  rw [h]
  exact IsEmbedding.subtypeVal.comp
    (isotropyContinuousMulEquivStabilizer G x).toHomeomorph.isEmbedding

/-- **The isotropy group acts properly on a fibre.** If `G` acts properly on `X`, then for an
equivariant map `f : X →[G] Y` the isotropy group of `G ⋉ Y` at `y` acts properly on the fibre
`f⁻¹(y)`. -/
theorem properSMul_isotropy {Y : Type*} [MulAction G Y] [TopologicalSpace Y] [ProperSMul G X]
    (f : X →[G] Y) (y : Y) :
    ProperSMul (Isotropy (ActionCategory G Y) (objEquiv G Y y))
      {z : X // objEquiv G Y (f z) = objEquiv G Y y} :=
  -- The isotropy group embeds into `G` by the labels of its arrows, and every element of `G`
  -- carrying a point of the fibre into the fibre is such a label.
  IsEmbedding.subtypeVal.properSMul_of_isEmbedding (isEmbedding_isotropy_label G y)
    (GroupoidAction.coe_smul_actionCategory f) fun _ z z' hzz' ↦
      GroupoidAction.exists_isotropy_label_eq f ((objEquiv G Y).injective z.property)
        ((objEquiv G Y).injective z'.property) hzz'

end TauCeti.ActionGroupoid
