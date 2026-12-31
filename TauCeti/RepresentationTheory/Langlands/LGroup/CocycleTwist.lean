/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic

/-!
# The L-group of an action twisted by a crossed cocycle

Let `W` act on an affine group `G = Spec B` over `E` through `τ`, and let `a` be a continuous
crossed cocycle of `W` with values in `G(E)`. The twisted action `ρ`, in which `w` acts by
`Ad(a(w)) ∘ w`, has the same L-group: if the multiplication of `G(E)` is continuous, for example if
`E` is a topological ring, then `(g, w) ↦ (g a(w), w)` is a group isomorphism and a homeomorphism
from `G(E) ⋊ W` for `ρ` to `G(E) ⋊ W` for `τ`. No continuity of the actions is assumed, so the two
L-groups need not be topological groups; if one of them is, then so is the other. These are the
results of `TauCeti.GroupTheory.CrossedCocycle.Continuous` on semidirect products, for the action
on the points of `G`.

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
holds for example over a topological ring. If only the action on the points of `G` is known to be
the twisted one, use `TauCeti.CrossedCocycle.semidirectProductTwistContinuousMulEquiv`. -/
def cocycleTwistContinuousMulEquiv : LGroup ρ E ≃ₜ* LGroup τ E :=
  (a.semidirectProductTwistContinuousMulEquiv (ψ := pointsAction ρ E)
    (fun w ↦ by rw [hρ, pointsAction_cocycleTwist_self]) ha).symm

/-- The isomorphism `(g, w) ↦ (g a(w), w)` is the inverse of the isomorphism of semidirect products
attached to the crossed cocycle `a`. -/
theorem cocycleTwistContinuousMulEquiv_def :
    cocycleTwistContinuousMulEquiv a hρ ha =
      (a.semidirectProductTwistContinuousMulEquiv (ψ := pointsAction ρ E)
        (fun w ↦ by rw [hρ, pointsAction_cocycleTwist_self]) ha).symm :=
  (rfl)

@[simp]
theorem cocycleTwistContinuousMulEquiv_apply (x : LGroup ρ E) :
    cocycleTwistContinuousMulEquiv a hρ ha x = ⟨x.left * a x.right, x.right⟩ := by
  ext1 <;> simp [cocycleTwistContinuousMulEquiv_def]

@[simp]
theorem cocycleTwistContinuousMulEquiv_symm_apply (x : LGroup τ E) :
    (cocycleTwistContinuousMulEquiv a hρ ha).symm x = ⟨x.left * (a x.right)⁻¹, x.right⟩ := by
  ext1 <;> simp [cocycleTwistContinuousMulEquiv_def]

/-- If the twists by `a` and `c` are the same action, then the isomorphism for `c` is the
isomorphism for `a` multiplied by the points `c(w) a(w)⁻¹`, which are central by
`TauCeti.CommHopfAlgCat.cocycleTwist_eq_cocycleTwist_iff`. -/
theorem cocycleTwistContinuousMulEquiv_apply_eq_mul (c : CrossedCocycle (pointsAction τ E))
    (hρ' : ρ = cocycleTwist τ c) (hc : Continuous c) (x : LGroup ρ E) :
    cocycleTwistContinuousMulEquiv c hρ' hc x =
      inl (c x.right / a x.right) * cocycleTwistContinuousMulEquiv a hρ ha x := by
  rw [cocycleTwistContinuousMulEquiv_def, cocycleTwistContinuousMulEquiv_def,
    CrossedCocycle.semidirectProductTwistContinuousMulEquiv_symm_apply,
    CrossedCocycle.semidirectProductTwistContinuousMulEquiv_symm_apply,
    a.semidirectProductTwistEquiv_symm_apply_eq_mul c]

end Equiv

include hρ ha in
/-- The L-group of an action twisted by a continuous crossed cocycle is a topological group exactly
when the L-group of the original action is. -/
theorem isTopologicalGroup_iff_of_cocycleTwist :
    IsTopologicalGroup (LGroup ρ E) ↔ IsTopologicalGroup (LGroup τ E) :=
  a.isTopologicalGroup_semidirectProduct_iff_of_twistAction
    (fun w ↦ by rw [hρ, pointsAction_cocycleTwist_self]) ha

end TauCeti.Langlands.LGroup
