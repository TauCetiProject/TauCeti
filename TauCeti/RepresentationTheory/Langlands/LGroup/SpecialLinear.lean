/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The L-group of `PGL_n`

The dual group of `PGL_n` is `SL_n` (`TauCeti.SpecialLinear.dualRootModel`), and as `PGL_n` is
split, the Galois group acts trivially on its based root datum
(`TauCeti.ProjectiveGeneralLinear.galoisAction_absoluteRootData`). So the L-group of `PGL_n` is the
direct product `SL_n(A) × W`. As for `GL_n`, the triviality of the action is a hypothesis `σ = 1` on
the homomorphism `σ` that defines it.

## Main definitions

* `TauCeti.Langlands.LGroup.specialLinearContinuousMulEquiv`: the L-group of a trivial action on
  `SL_n` is `SL_n(A) × W`, as a topological group.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {R : Type u} [CommRing R] {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {σ : W →* Aut (SpecialLinear.coordinateHopfAlgebra R n)} (hσ : σ = 1)
  (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A]

/-- **The L-group of `PGL_n`** is the direct product `SL_n(A) × W`, for the trivial action `σ` of
`W` on `SL_n`. -/
def specialLinearContinuousMulEquiv :
    LGroup σ A ≃ₜ* Matrix.SpecialLinearGroup (Fin n) A × W :=
  (SemidirectProduct.continuousMulEquivProd (by rw [hσ, pointsAction_one])).trans <|
    .prodCongr (SpecialLinear.pointsContinuousMulEquiv R A n) (.refl W)

@[simp]
theorem specialLinearContinuousMulEquiv_apply (x : LGroup σ A) :
    specialLinearContinuousMulEquiv hσ A x =
      (SpecialLinear.pointsMulEquiv (R := R) (A := A) n x.left, x.right) := by
  rw [specialLinearContinuousMulEquiv, ContinuousMulEquiv.trans_apply, continuousMulEquivProd_apply,
    ContinuousMulEquiv.prodCongr_apply, SpecialLinear.pointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.refl_apply]

@[simp]
theorem specialLinearContinuousMulEquiv_symm_apply
    (x : Matrix.SpecialLinearGroup (Fin n) A × W) :
    (specialLinearContinuousMulEquiv hσ A).symm x =
      ⟨(SpecialLinear.pointsMulEquiv (R := R) (A := A) n).symm x.1, x.2⟩ := by
  rw [ContinuousMulEquiv.symm_apply_eq, specialLinearContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

end TauCeti.Langlands.LGroup
