/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The L-group of `GL_n`

The group `GL_n` is its own dual group (`TauCeti.GeneralLinear.dualRootModel`), and as `GL_n` is
split, the Galois group acts trivially on its based root datum
(`TauCeti.GeneralLinear.galoisAction_absoluteRootData`). So its L-group is the direct product
`GL_n(A) × W`.

## Main definitions

* `TauCeti.Langlands.LGroup.generalLinearContinuousMulEquiv`: the L-group of a trivial action on
  `GL_n` is `GL_n(A) × W`, as a topological group.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {R : Type u} [CommRing R] {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra R n)} (hσ : σ = 1)
  (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A]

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

end TauCeti.Langlands.LGroup
