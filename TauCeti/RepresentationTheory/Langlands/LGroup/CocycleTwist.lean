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

Let `W` act on an affine group `G = Spec B` over `E` through `τ`, and let `a` be a crossed cocycle
of `W` with values in `G(E)`. In the twisted action `ρ`, an element `w` acts by `Ad(a(w)) ∘ w`. Let
`K` be an `E`-algebra with a topology for which the image of `a` in `G(K)` is continuous. The
twisted action has the same L-group: if the multiplication of `G(K)` is continuous, for example if
`K` is a topological ring, then `(g, w) ↦ (g a(w), w)` is a group isomorphism and a homeomorphism
from `G(K) ⋊ W` for `ρ` to `G(K) ⋊ W` for `τ`. No continuity of the actions is assumed, so the two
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
  209–246, Corollary 6.8 (5.8 in arXiv:1207.5314).
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {E : Type u} [CommRing E] {B : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W]
  {τ ρ : W →* Aut B} (a : CrossedCocycle (pointsAction τ E)) (hρ : ρ = cocycleTwist τ a)
  {K : Type*} [CommRing K] [Algebra E K] [TopologicalSpace K] (ha : Continuous (mapCocycle a K))

section Equiv

variable [ContinuousMul (WithConv (B →ₐ[E] K))]

/-- **The L-group of a twisted action.** For the action `ρ` twisted by the crossed cocycle `a`, the
map `(g, w) ↦ (g a(w), w)` is a group isomorphism and a homeomorphism from the L-group of `ρ` to the
L-group of the original action. Here `a(w)` stands for its image in `G(K)`, the value of
`mapCocycle a K`. The multiplication of `G(K)` has to be continuous, which holds for example if `K`
is a topological ring. If only the action on the points of `G` is known to be the twisted one, use
`TauCeti.CrossedCocycle.semidirectProductTwistContinuousMulEquiv`. -/
def cocycleTwistContinuousMulEquiv : LGroup ρ K ≃ₜ* LGroup τ K :=
  ((mapCocycle a K).semidirectProductTwistContinuousMulEquiv (ψ := pointsAction ρ K)
    (fun w ↦ by rw [hρ, pointsAction_cocycleTwist]) ha).symm

/-- The isomorphism `(g, w) ↦ (g a(w), w)` is the inverse of the isomorphism of semidirect products
attached to the crossed cocycle `mapCocycle a K`. -/
theorem cocycleTwistContinuousMulEquiv_def :
    cocycleTwistContinuousMulEquiv a hρ ha =
      ((mapCocycle a K).semidirectProductTwistContinuousMulEquiv (ψ := pointsAction ρ K)
        (fun w ↦ by rw [hρ, pointsAction_cocycleTwist]) ha).symm :=
  (rfl)

@[simp]
theorem cocycleTwistContinuousMulEquiv_apply (x : LGroup ρ K) :
    cocycleTwistContinuousMulEquiv a hρ ha x = ⟨x.left * mapCocycle a K x.right, x.right⟩ := by
  ext1 <;> simp [cocycleTwistContinuousMulEquiv_def]

@[simp]
theorem cocycleTwistContinuousMulEquiv_symm_apply (x : LGroup τ K) :
    (cocycleTwistContinuousMulEquiv a hρ ha).symm x =
      ⟨x.left * (mapCocycle a K x.right)⁻¹, x.right⟩ := by
  ext1 <;> simp [cocycleTwistContinuousMulEquiv_def]

/-- If the twists by `a` and `c` are the same action, then the isomorphism for `c` is the
isomorphism for `a` multiplied by the images in `G(K)` of the points `c(w) a(w)⁻¹`, which are
central by `TauCeti.CommHopfAlgCat.cocycleTwist_eq_cocycleTwist_iff`. -/
theorem cocycleTwistContinuousMulEquiv_apply_eq_mul (c : CrossedCocycle (pointsAction τ E))
    (hρ' : ρ = cocycleTwist τ c) (hc : Continuous (mapCocycle c K)) (x : LGroup ρ K) :
    cocycleTwistContinuousMulEquiv c hρ' hc x =
      inl (mapCocycle c K x.right / mapCocycle a K x.right) *
        cocycleTwistContinuousMulEquiv a hρ ha x := by
  rw [cocycleTwistContinuousMulEquiv_def, cocycleTwistContinuousMulEquiv_def,
    CrossedCocycle.semidirectProductTwistContinuousMulEquiv_symm_apply,
    CrossedCocycle.semidirectProductTwistContinuousMulEquiv_symm_apply,
    (mapCocycle a K).semidirectProductTwistEquiv_symm_apply_eq_mul (mapCocycle c K)]

end Equiv

include hρ ha in
/-- The L-group of an action twisted by a crossed cocycle whose image in `G(K)` is continuous is a
topological group exactly when the L-group of the original action is. -/
theorem isTopologicalGroup_iff_of_cocycleTwist :
    IsTopologicalGroup (LGroup ρ K) ↔ IsTopologicalGroup (LGroup τ K) :=
  (mapCocycle a K).isTopologicalGroup_semidirectProduct_iff_of_twistAction
    (fun w ↦ by rw [hρ, pointsAction_cocycleTwist]) ha

end TauCeti.Langlands.LGroup
