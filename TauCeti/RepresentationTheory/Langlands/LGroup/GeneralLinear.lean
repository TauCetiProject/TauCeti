/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The L-group of `GL_n`

The group `GL_n` is its own dual group (`TauCeti.GeneralLinear.dualRootModel`), and as `GL_n` is
split, the Galois group acts trivially on its based root datum
(`TauCeti.GeneralLinear.galoisAction_absoluteRootData`). So its L-group is the direct product
`GL_n(A) × W`. The projection to `GL_n(A)` is defined without a topology on `A` or `W`. The
triviality of the action is a hypothesis `σ = 1` on the homomorphism `σ` that defines it, because
`σ` often has another form.

## Main definitions

* `TauCeti.Langlands.LGroup.toGeneralLinear`: the projection from the L-group of a trivial action on
  `GL_n` to `GL_n(A)`.
* `TauCeti.Langlands.LGroup.generalLinearContinuousMulEquiv`: the L-group of a trivial action on
  `GL_n` is `GL_n(A) × W`, as a topological group.

## Main results

* `TauCeti.Langlands.LGroup.ext_toGeneralLinear`: an element of the L-group is determined by its
  coordinates in `GL_n(A)` and `W`.
* `TauCeti.Langlands.LGroup.fst_generalLinearContinuousMulEquiv`: the projection is the first
  component of the isomorphism with `GL_n(A) × W`.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {R : Type u} [CommRing R] {W : Type*} [Group W] {n : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra R n)} (hσ : σ = 1)

section Projection

variable {A : Type*} [CommRing A] [Algebra R A]

/-- **The projection from the L-group `GL_n(A) × W` to `GL_n(A)`**, for the trivial action `σ` of
`W` on `GL_n`. -/
def toGeneralLinear : LGroup σ A →* Matrix.GeneralLinearGroup (Fin n) A :=
  SemidirectProduct.liftOfInvariant (GeneralLinear.pointsMulEquiv (R := R) n).toMonoidHom
    fun w g ↦ by simp [hσ]

/-- The projection is the matrix of the `GL_n(A)`-coordinate. This is not a `simp` lemma, because
statements about parameters of `GL_n` are formulated with the projection. -/
theorem toGeneralLinear_apply (x : LGroup σ A) :
    toGeneralLinear hσ x = GeneralLinear.pointsMulEquiv n x.left :=
  SemidirectProduct.liftOfInvariant_apply _ _ x

/-- The projection takes the element `(p, 1)` of the L-group to the matrix of the point `p`. -/
@[simp]
theorem toGeneralLinear_inl (p : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] A)) :
    toGeneralLinear hσ (inl p) = GeneralLinear.pointsMulEquiv n p := by
  rw [toGeneralLinear_apply, left_inl]

/-- The projection is trivial on `W`. -/
@[simp]
theorem toGeneralLinear_inr (w : W) : toGeneralLinear (A := A) hσ (inr w) = 1 := by
  rw [toGeneralLinear_apply, left_inr, map_one]

/-- An element of the L-group of `GL_n` is determined by its `GL_n(A)`-coordinate and its
`W`-coordinate. -/
theorem ext_toGeneralLinear {x y : LGroup σ A} (h : toGeneralLinear hσ x = toGeneralLinear hσ y)
    (hr : x.right = y.right) : x = y :=
  SemidirectProduct.ext ((GeneralLinear.pointsMulEquiv n).injective
    (by simpa only [toGeneralLinear_apply] using h)) hr

end Projection

section Topology

variable [TopologicalSpace W] (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalRing A]

/-- **The L-group of `GL_n`** is the direct product `GL_n(A) × W`, for the trivial action `σ` of `W`
on `GL_n`. -/
def generalLinearContinuousMulEquiv :
    LGroup σ A ≃ₜ* Matrix.GeneralLinearGroup (Fin n) A × W :=
  (SemidirectProduct.continuousMulEquivProd (by rw [hσ, pointsAction_one])).trans <|
    .prodCongr (GeneralLinear.pointsContinuousMulEquiv n) (.refl W)

@[simp]
theorem generalLinearContinuousMulEquiv_apply (x : LGroup σ A) :
    generalLinearContinuousMulEquiv hσ A x = (GeneralLinear.pointsMulEquiv n x.left, x.right) := by
  rw [generalLinearContinuousMulEquiv, ContinuousMulEquiv.trans_apply, continuousMulEquivProd_apply,
    ContinuousMulEquiv.prodCongr_apply, GeneralLinear.pointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.refl_apply]

@[simp]
theorem generalLinearContinuousMulEquiv_symm_apply
    (x : Matrix.GeneralLinearGroup (Fin n) A × W) :
    (generalLinearContinuousMulEquiv hσ A).symm x =
      ⟨(GeneralLinear.pointsMulEquiv n).symm x.1, x.2⟩ := by
  rw [ContinuousMulEquiv.symm_apply_eq, generalLinearContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

/-- The first component of the isomorphism of the L-group with `GL_n(A) × W` is the projection
`toGeneralLinear`. -/
theorem fst_generalLinearContinuousMulEquiv (x : LGroup σ A) :
    (generalLinearContinuousMulEquiv hσ A x).1 = toGeneralLinear hσ x := by
  rw [generalLinearContinuousMulEquiv_apply, toGeneralLinear_apply]

end Topology

end TauCeti.Langlands.LGroup
