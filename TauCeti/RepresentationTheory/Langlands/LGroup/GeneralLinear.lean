/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The L-group of `GLₙ` with trivial action

Let `W` act trivially on `GLₙ` over a commutative ring `k`. Then the L-group is `GLₙ(K) × W`. This
file defines its projection to `GLₙ(K)`. The triviality of the action is a hypothesis `τ = 1` on the
homomorphism `τ` that defines it, because `τ` often has another form.

## Main definitions

* `TauCeti.Langlands.LGroup.toGeneralLinear`: the projection from the L-group to `GLₙ(K)`.

## Main results

* `TauCeti.Langlands.LGroup.ext_toGeneralLinear`: an element of the L-group is determined by its
  coordinates in `GLₙ(K)` and `W`.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct
open scoped MatrixGroups

namespace TauCeti.Langlands.LGroup

universe u v w

variable {k : Type u} [CommRing k] {n : ℕ} {W : Type v} [Group W]
  {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} (hτ : τ = 1)
  {K : Type w} [CommRing K] [Algebra k K]

/-- **The projection from the L-group `GLₙ(K) × W` to `GLₙ(K)`**, for a trivial action of `W`. -/
def toGeneralLinear : LGroup τ K →* GL (Fin n) K :=
  SemidirectProduct.liftOfInvariant (GeneralLinear.pointsMulEquiv (R := k) n).toMonoidHom
    fun w g ↦ by simp [hτ]

/-- The projection is the matrix of the `GLₙ(K)`-coordinate. This is not a `simp` lemma, because
statements about parameters of `GLₙ` are formulated with the projection. -/
theorem toGeneralLinear_apply (x : LGroup τ K) :
    toGeneralLinear hτ x = GeneralLinear.pointsMulEquiv n x.left :=
  SemidirectProduct.liftOfInvariant_apply _ _ x

/-- The projection takes the element `(p, 1)` of the L-group to the matrix of the point `p`. -/
@[simp]
theorem toGeneralLinear_inl (p : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] K)) :
    toGeneralLinear hτ (inl p) = GeneralLinear.pointsMulEquiv n p := by
  rw [toGeneralLinear_apply, left_inl]

/-- The projection is trivial on `W`. -/
@[simp]
theorem toGeneralLinear_inr (w : W) : toGeneralLinear (K := K) hτ (inr w) = 1 := by
  rw [toGeneralLinear_apply, left_inr, map_one]

/-- The projection takes the element of the L-group given by a matrix `g` to `g`. -/
theorem toGeneralLinear_inl_symm (g : GL (Fin n) K) :
    toGeneralLinear hτ (inl ((GeneralLinear.pointsMulEquiv n).symm g)) = g := by
  rw [toGeneralLinear_inl, MulEquiv.apply_symm_apply]

/-- An element of the L-group of `GLₙ` is determined by its `GLₙ(K)`-coordinate and its
`W`-coordinate. -/
theorem ext_toGeneralLinear {x y : LGroup τ K} (h : toGeneralLinear hτ x = toGeneralLinear hτ y)
    (hr : x.right = y.right) : x = y :=
  SemidirectProduct.ext ((GeneralLinear.pointsMulEquiv n).injective
    (by simpa only [toGeneralLinear_apply] using h)) hr

end TauCeti.Langlands.LGroup
