/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Reindexing the unitary group of a form

Let `A` be a square matrix over a commutative topological ring with involution, indexed by `n`, and
let `e : n ≃ m`. Reindexing `g ↦ (g_{e⁻¹ i, e⁻¹ j})` identifies the unitary group
`Matrix.unitaryGroupOf A` of the form `A` with that of the reindexed form.
`Equiv.reindexGL_mem_unitaryGroupOf_iff` is the statement for elements; here it is an isomorphism of
topological groups.

## Main definitions and results

* `Matrix.unitaryGroupOf.reindexContinuousMulEquiv`: the isomorphism of topological groups.
* `Matrix.unitaryGroupOf.coe_reindexContinuousMulEquiv_apply`: its value, as a matrix.
* `Matrix.unitaryGroupOf.coe_symm_reindexContinuousMulEquiv_apply`: its inverse, as a matrix.
-/

public section

namespace Matrix.unitaryGroupOf

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {R : Type*} [CommRing R] [StarRing R]

variable [TopologicalSpace R]

/-- **Reindexing the unitary group of a form** along `e : n ≃ m`: the isomorphism of topological
groups `g ↦ (g_{e⁻¹ i, e⁻¹ j})` from the unitary group of `A` to that of the reindexed matrix. -/
def reindexContinuousMulEquiv (e : n ≃ m) (A : Matrix n n R) :
    unitaryGroupOf A ≃ₜ* unitaryGroupOf (A.submatrix e.symm e.symm) :=
  (GeneralLinearGroup.reindexContinuousMulEquiv R e).ofSubgroups _ _ <| by
    rw [← reindex_apply, ← Equiv.map_reindexGL_unitaryGroupOf]
    refine congrArg (fun f ↦ Subgroup.map f _) (MonoidHom.ext fun g ↦ ?_)
    exact congrFun (GeneralLinearGroup.coe_reindexContinuousMulEquiv _) g

/-- The matrix of the reindexed element. -/
@[simp]
theorem coe_reindexContinuousMulEquiv_apply (e : n ≃ m) (A : Matrix n n R)
    (g : unitaryGroupOf A) :
    ((reindexContinuousMulEquiv e A g : GL m R) : Matrix m m R) =
      ((g : GL n R) : Matrix n n R).submatrix e.symm e.symm := by
  simp [reindexContinuousMulEquiv]

/-- The inverse of `Matrix.unitaryGroupOf.reindexContinuousMulEquiv` reindexes along `e.symm`. -/
@[simp]
theorem coe_symm_reindexContinuousMulEquiv_apply (e : n ≃ m) (A : Matrix n n R)
    (g : unitaryGroupOf (A.submatrix e.symm e.symm)) :
    (((reindexContinuousMulEquiv e A).symm g : GL n R) : Matrix n n R) =
      ((g : GL m R) : Matrix m m R).submatrix e e := by
  simp [reindexContinuousMulEquiv]

end Matrix.unitaryGroupOf
