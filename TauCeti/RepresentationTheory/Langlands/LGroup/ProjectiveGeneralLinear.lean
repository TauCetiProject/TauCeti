/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The L-group of `SL_n`

The dual group of `SL_n` is `PGL_n` (`TauCeti.ProjectiveGeneralLinear.dualRootModel`), and as `SL_n`
is split, the Galois group acts trivially on its based root datum
(`TauCeti.SpecialLinear.galoisAction_absoluteRootData`). So over a topological field `A`, or more
generally over a local topological ring with open units, the L-group of `SL_n` is the direct product
`PGL(n, A) × W`. As for `GL_n`, the triviality of the action is a hypothesis `σ = 1` on the
homomorphism `σ` that defines it.

## Main definitions

* `TauCeti.Langlands.LGroup.projGenLinGroupContinuousMulEquiv`: the L-group of a trivial action on
  `PGL_n` is `PGL(n, A) × W`, as a topological group.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups

namespace TauCeti.Langlands.LGroup

universe u

variable {R : Type u} [CommRing R] {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {σ : W →* Aut (ProjectiveGeneralLinear.coordinateHopfAlgebra n R)} (hσ : σ = 1)
  (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsLocalRing A] [IsOpenUnits A]

/-- **The L-group of `SL_n`** is the direct product `PGL(n, A) × W`, for the trivial action `σ` of
`W` on `PGL_n`. -/
def projGenLinGroupContinuousMulEquiv : LGroup σ A ≃ₜ* PGL(n, A) × W :=
  (SemidirectProduct.continuousMulEquivProd (by rw [hσ, pointsAction_one])).trans <|
    .prodCongr (ProjectiveGeneralLinear.pointsContinuousMulEquiv R A n) (.refl W)

@[simp]
theorem projGenLinGroupContinuousMulEquiv_apply (x : LGroup σ A) :
    projGenLinGroupContinuousMulEquiv hσ A x =
      (ProjectiveGeneralLinear.pointsMulEquivProjGenLinGroup n R A x.left, x.right) := by
  rw [projGenLinGroupContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    continuousMulEquivProd_apply, ContinuousMulEquiv.prodCongr_apply,
    ProjectiveGeneralLinear.pointsContinuousMulEquiv_apply, ContinuousMulEquiv.refl_apply]

@[simp]
theorem projGenLinGroupContinuousMulEquiv_symm_apply (x : PGL(n, A) × W) :
    (projGenLinGroupContinuousMulEquiv hσ A).symm x =
      ⟨(ProjectiveGeneralLinear.pointsMulEquivProjGenLinGroup n R A).symm x.1, x.2⟩ := by
  rw [ContinuousMulEquiv.symm_apply_eq, projGenLinGroupContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

end TauCeti.Langlands.LGroup
