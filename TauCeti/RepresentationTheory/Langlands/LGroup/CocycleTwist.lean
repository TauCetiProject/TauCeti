/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.GroupTheory.CrossedCocycle.Twist
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# The L-group of an action twisted by a crossed cocycle

Let `W` act on an affine group `G = Spec B` over `E` through `τ`, and let `a` be a continuous
crossed cocycle of `W` with values in `G(E)`. The twisted action `ρ`, in which `w` acts by
`Ad(a(w)) ∘ w`, has the same L-group: `(g, w) ↦ (g a(w), w)` is a group isomorphism and a
homeomorphism from `G(E) ⋊ W` for `ρ` to `G(E) ⋊ W` for `τ`. No continuity of the actions is
assumed, so the two L-groups need not be topological groups; if one of them is, then so is the
other. On abstract groups the isomorphism is the inverse of
`TauCeti.CrossedCocycle.semidirectProductTwistEquiv`.

## Main definitions

* `TauCeti.Langlands.LGroup.cocycleTwistContinuousMulEquiv`: the group isomorphism
  `(g, w) ↦ (g a(w), w)`, which is a homeomorphism.

## Main results

* `TauCeti.Langlands.LGroup.cocycleTwistContinuousMulEquiv_apply_eq_mul`: the isomorphisms for two
  cocycles with the same twist differ by central points.
* `TauCeti.Langlands.LGroup.isTopologicalGroup_iff_of_cocycleTwist`: the L-group of the twisted
  action is a topological group exactly when the L-group of the original action is.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VI.11.
* T. Richarz, *A new approach to the geometric Satake equivalence*, Doc. Math. 19 (2014),
  209–246, Corollary 5.8.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {B : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W]
  {τ ρ : W →* Aut B} (a : CrossedCocycle (pointsAction τ E))
  (hρ : ρ = cocycleTwist τ a) (ha : Continuous a)

section Equiv

variable [ContinuousMul (WithConv (B →ₐ[E] E))]

/-- **The L-group of a twisted action.** For the action `ρ` twisted by the crossed cocycle `a`, the
map `(g, w) ↦ (g a(w), w)` is a group isomorphism and a homeomorphism from the L-group of `ρ` to the
L-group of the original action. The multiplication of the points of `G` has to be continuous, which
holds for example over a topological ring. -/
def cocycleTwistContinuousMulEquiv : LGroup ρ E ≃ₜ* LGroup τ E where
  toMulEquiv := (a.semidirectProductTwistEquiv (ψ := pointsAction ρ E) fun w ↦ by
    rw [hρ, pointsAction_cocycleTwist, mapCocycle_self]).symm
  continuous_toFun := by
    refine (continuous_left.mul (ha.comp continuous_right)).semidirectProduct_mk continuous_right
      |>.congr fun x ↦ ?_
    exact SemidirectProduct.ext (by simp) (by simp)
  continuous_invFun := by
    refine (continuous_left.mul (ha.comp continuous_right).inv).semidirectProduct_mk
      continuous_right |>.congr fun x ↦ ?_
    exact SemidirectProduct.ext (by simp) (by simp)

/-- As an isomorphism of abstract groups, `(g, w) ↦ (g a(w), w)` is the inverse of the isomorphism
of semidirect products attached to the crossed cocycle `a`. -/
theorem cocycleTwistContinuousMulEquiv_toMulEquiv :
    (cocycleTwistContinuousMulEquiv a hρ ha).toMulEquiv =
      (a.semidirectProductTwistEquiv (ψ := pointsAction ρ E) fun w ↦ by
        rw [hρ, pointsAction_cocycleTwist, mapCocycle_self]).symm :=
  (rfl)

@[simp]
theorem cocycleTwistContinuousMulEquiv_apply (x : LGroup ρ E) :
    cocycleTwistContinuousMulEquiv a hρ ha x = ⟨x.left * a x.right, x.right⟩ :=
  SemidirectProduct.ext (CrossedCocycle.semidirectProductTwistEquiv_symm_left ..)
    (CrossedCocycle.semidirectProductTwistEquiv_symm_right ..)

@[simp]
theorem cocycleTwistContinuousMulEquiv_symm_apply (x : LGroup τ E) :
    (cocycleTwistContinuousMulEquiv a hρ ha).symm x = ⟨x.left * (a x.right)⁻¹, x.right⟩ :=
  SemidirectProduct.ext (CrossedCocycle.semidirectProductTwistEquiv_left ..)
    (CrossedCocycle.semidirectProductTwistEquiv_right ..)

/-- If the twists by `a` and `c` are the same action, then the isomorphism for `c` is the
isomorphism for `a` multiplied by the points `c(w) a(w)⁻¹`, which are central by
`TauCeti.CommHopfAlgCat.cocycleTwist_eq_cocycleTwist_iff`. -/
theorem cocycleTwistContinuousMulEquiv_apply_eq_mul (c : CrossedCocycle (pointsAction τ E))
    (hρ' : ρ = cocycleTwist τ c) (hc : Continuous c) (x : LGroup ρ E) :
    cocycleTwistContinuousMulEquiv c hρ' hc x =
      inl (c x.right / a x.right) * cocycleTwistContinuousMulEquiv a hρ ha x := by
  have h := (cocycleTwist_eq_cocycleTwist_iff.mp (hρ'.symm.trans hρ) x.right).commute x.left
  refine SemidirectProduct.ext ?_ (by
    simp only [cocycleTwistContinuousMulEquiv_apply, SemidirectProduct.mul_right, right_inl,
      one_mul])
  simp only [cocycleTwistContinuousMulEquiv_apply, SemidirectProduct.mul_left, left_inl, right_inl,
    map_one, MulAut.one_apply]
  rw [← mul_assoc, h.eq, mul_assoc, div_mul_cancel]

end Equiv

include hρ ha in
/-- The L-group of an action twisted by a continuous crossed cocycle is a topological group exactly
when the L-group of the original action is. -/
theorem isTopologicalGroup_iff_of_cocycleTwist :
    IsTopologicalGroup (LGroup ρ E) ↔ IsTopologicalGroup (LGroup τ E) :=
  -- The points of `G` are a subgroup of both L-groups, so their multiplication is continuous.
  ⟨fun _ ↦
    have := isEmbedding_inl.isInducing.continuousMul (inl : _ →* LGroup ρ E)
    (cocycleTwistContinuousMulEquiv a hρ ha).symm.isTopologicalGroup,
  fun _ ↦
    have := isEmbedding_inl.isInducing.continuousMul (inl : _ →* LGroup τ E)
    (cocycleTwistContinuousMulEquiv a hρ ha).isTopologicalGroup⟩

end TauCeti.Langlands.LGroup
