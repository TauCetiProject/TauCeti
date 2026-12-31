/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# The L-group of an action twisted by a crossed cocycle

Let `W` act on an affine group `G = Spec B` over `E` through `τ`, and let `a` be a continuous
crossed cocycle of `W` with values in `G(E)`. The twisted action `ρ`, in which `w` acts by
`Ad(a(w)) ∘ w`, has the same L-group: `(g, w) ↦ (g a(w), w)` is an isomorphism from `G(E) ⋊ W` for
`ρ` to `G(E) ⋊ W` for `τ`. The file gives it as a pair of inverse L-homomorphisms with the identity
as homomorphism of affine groups, and as a group isomorphism that is a homeomorphism. No continuity
of the actions is assumed, so the two L-groups need not be topological groups; if one of them is,
then so is the other. On abstract groups the isomorphism is the inverse of
`TauCeti.CrossedCocycle.semidirectProductTwistEquiv`.

Through these isomorphisms, a homomorphism `f` that is equivariant for the twisted actions gives an
L-homomorphism for the original ones. If the actions on source and target are twisted by `a` and
`c`, it is `(g, w) ↦ (f(g) f(a(w))⁻¹ c(w), w)`. The dual group of a Levi subgroup is an example: the
geometric actions on it and on the dual group of `G` are twists of the pinned actions, by different
cocycles.

## Main definitions

* `TauCeti.Langlands.LHom.ofCocycleTwist` and `TauCeti.Langlands.LHom.toCocycleTwist`: the
  L-homomorphisms `(id, a)` and `(id, a⁻¹)` between the twisted and the original action.
* `TauCeti.Langlands.LHom.ofTwistEquivariant`: the L-homomorphism of a homomorphism that is
  equivariant for the twisted actions.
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

namespace TauCeti.Langlands

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W]

namespace LHom

variable {σ : W →* Aut A} {τ : W →* Aut B}

section Twist

variable {ρ : W →* Aut B} (a : CrossedCocycle (pointsAction τ E)) (hρ : ρ = cocycleTwist τ a)
  (ha : Continuous a)

/-- The L-homomorphism `(id, a)` from the action twisted by `a` to the original action. On points it
is `(g, w) ↦ (g a(w), w)`. -/
def ofCocycleTwist : LHom ρ τ where
  hom := 𝟙 B
  cocycle := a
  continuous_cocycle := ha
  cocycle_smul w := by
    have h : ((ρ w)⁻¹).asIso.hom =
        (B.innerConjugationIso (a w)⁻¹).inv ≫ ((τ w)⁻¹).asIso.hom := by simp [hρ]
    rw [Category.comp_id, Category.id_comp, h, CommHopfAlgCat.smul_hom_def,
      CommHopfAlgCat.innerConjugationIso_inv_point, Iso.symm_inv]

@[simp]
theorem ofCocycleTwist_hom : (ofCocycleTwist a hρ ha).hom = 𝟙 B :=
  (rfl)

@[simp]
theorem ofCocycleTwist_cocycle : (ofCocycleTwist a hρ ha).cocycle = a :=
  (rfl)

/-- The L-homomorphism `(id, a⁻¹)` from the original action to the action twisted by `a`. On points
it is `(g, w) ↦ (g a(w)⁻¹, w)`. -/
def toCocycleTwist : LHom τ ρ where
  hom := 𝟙 B
  cocycle := ⟨fun w ↦ (a w)⁻¹, fun v w ↦ by
    rw [hρ, pointsAction_cocycleTwist, mapCocycle_self]
    simpa only [CrossedCocycle.divEquiv_apply_apply, CrossedCocycle.one_apply, one_mul] using
      (a.divEquiv 1).apply_mul v w⟩
  continuous_cocycle := ha.inv
  cocycle_smul w := by
    subst hρ
    rw [CommHopfAlgCat.smul_hom_def]
    simp

@[simp]
theorem toCocycleTwist_hom : (toCocycleTwist a hρ ha).hom = 𝟙 B :=
  (rfl)

@[simp]
theorem toCocycleTwist_cocycle_apply (w : W) : (toCocycleTwist a hρ ha).cocycle w = (a w)⁻¹ :=
  (rfl)

variable [IsTopologicalSemiring E]

/-- The point homomorphism of `(id, a)` is `(g, w) ↦ (g a(w), w)`. -/
@[simp]
theorem pointHom_ofCocycleTwist_apply (x : LGroup ρ E) :
    (ofCocycleTwist a hρ ha).pointHom x = ⟨x.left * a x.right, x.right⟩ := by
  rw [pointHom_apply]
  simp

/-- The point homomorphism of `(id, a⁻¹)` is `(g, w) ↦ (g a(w)⁻¹, w)`. -/
@[simp]
theorem pointHom_toCocycleTwist_apply (x : LGroup τ E) :
    (toCocycleTwist a hρ ha).pointHom x = ⟨x.left * (a x.right)⁻¹, x.right⟩ := by
  rw [pointHom_apply]
  simp

@[simp]
theorem ofCocycleTwist_comp_toCocycleTwist :
    (ofCocycleTwist a hρ ha).comp (toCocycleTwist a hρ ha) = LHom.id τ :=
  LHom.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply])

@[simp]
theorem toCocycleTwist_comp_ofCocycleTwist :
    (toCocycleTwist a hρ ha).comp (ofCocycleTwist a hρ ha) = LHom.id ρ :=
  LHom.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply])

end Twist

section Map

variable [IsTopologicalSemiring E] {σ' : W →* Aut A} {a : CrossedCocycle (pointsAction σ E)}
  (hσ' : σ' = cocycleTwist σ a) (ha : Continuous a) {τ' : W →* Aut B}
  {c : CrossedCocycle (pointsAction τ E)} (hτ' : τ' = cocycleTwist τ c) (hc : Continuous c)
  (f : B ⟶ A) (hf : ∀ w, (τ' w).asIso.hom ≫ f = f ≫ (σ' w).asIso.hom)

/-- A homomorphism `f` of affine groups that is equivariant for the actions twisted by `a` and `c`,
as an L-homomorphism for the original actions. On points it is
`(g, w) ↦ (f(g) f(a(w))⁻¹ c(w), w)`. -/
def ofTwistEquivariant : LHom σ τ :=
  (ofCocycleTwist c hτ' hc).comp ((ofEquivariant f hf).comp (toCocycleTwist a hσ' ha))

/-- The L-homomorphism of `f` is the L-homomorphism `(f, 1)` between the twisted actions, composed
with the comparisons of the twisted and the original actions. -/
theorem ofTwistEquivariant_def : ofTwistEquivariant hσ' ha hτ' hc f hf =
    (ofCocycleTwist c hτ' hc).comp ((ofEquivariant f hf).comp (toCocycleTwist a hσ' ha)) :=
  (rfl)

@[simp]
theorem ofTwistEquivariant_hom : (ofTwistEquivariant hσ' ha hτ' hc f hf).hom = f := by
  simp [ofTwistEquivariant_def]

/-- The crossed cocycle of `f` is `w ↦ f(a(w))⁻¹ c(w)`. If `f` is also equivariant for the original
actions, its values centralize `f` (`TauCeti.Langlands.LHom.cocycle_smul_hom_eq_self_iff`). -/
@[simp]
theorem ofTwistEquivariant_cocycle_apply (w : W) :
    (ofTwistEquivariant hσ' ha hτ' hc f hf).cocycle w =
      (BialgHom.mapDomain f.hom (a w))⁻¹ * c w := by
  simp [ofTwistEquivariant_def, -BialgHom.mapDomain_apply]

/-- The point homomorphism of `f` is `(g, w) ↦ (f(g) f(a(w))⁻¹ c(w), w)`. -/
@[simp]
theorem pointHom_ofTwistEquivariant_apply (x : LGroup σ E) :
    (ofTwistEquivariant hσ' ha hτ' hc f hf).pointHom x =
      ⟨BialgHom.mapDomain f.hom x.left *
        ((BialgHom.mapDomain f.hom (a x.right))⁻¹ * c x.right), x.right⟩ := by
  rw [pointHom_apply, ofTwistEquivariant_hom, ofTwistEquivariant_cocycle_apply]

end Map

end LHom

namespace LGroup

variable {τ ρ : W →* Aut B} (a : CrossedCocycle (pointsAction τ E))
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

end LGroup

end TauCeti.Langlands
