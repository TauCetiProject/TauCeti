/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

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
* `Matrix.unitaryGroupOf.symm_reindexContinuousMulEquiv_apply`: its inverse, as a matrix.
-/

public section

namespace Matrix.unitaryGroupOf

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {R : Type*} [CommRing R] [StarRing R]

/-- Reindexing back carries the unitary group of the reindexed form to that of the form. -/
private theorem reindexGL_symm_mem_unitaryGroupOf {e : n ≃ m} {A : Matrix n n R} {g : GL m R}
    (hg : g ∈ unitaryGroupOf (A.submatrix e.symm e.symm)) :
    e.symm.reindexGL R g ∈ unitaryGroupOf A := by
  rwa [← Equiv.reindexGL_mem_unitaryGroupOf_iff (e := e), Equiv.reindexGL_apply_symm_reindexGL,
    reindex_apply]

variable [TopologicalSpace R]

/-- **Reindexing the unitary group of a form** along `e : n ≃ m`: the isomorphism of topological
groups `g ↦ (g_{e⁻¹ i, e⁻¹ j})` from the unitary group of `A` to that of the reindexed matrix. -/
def reindexContinuousMulEquiv (e : n ≃ m) (A : Matrix n n R) :
    unitaryGroupOf A ≃ₜ* unitaryGroupOf (A.submatrix e.symm e.symm) where
  toFun g := ⟨e.reindexGL R g, Equiv.reindexGL_mem_unitaryGroupOf_iff.2 g.property⟩
  invFun g := ⟨e.symm.reindexGL R g, reindexGL_symm_mem_unitaryGroupOf g.property⟩
  left_inv g := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (map_mul _ _ _)
  continuous_toFun := (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _

/-- The matrix of the reindexed element. -/
@[simp]
theorem coe_reindexContinuousMulEquiv_apply (e : n ≃ m) (A : Matrix n n R)
    (g : unitaryGroupOf A) :
    ((reindexContinuousMulEquiv e A g : GL m R) : Matrix m m R) =
      ((g : GL n R) : Matrix n n R).submatrix e.symm e.symm :=
  Equiv.coe_reindexGL e R g

/-- The inverse of `Matrix.unitaryGroupOf.reindexContinuousMulEquiv` reindexes along `e.symm`. -/
@[simp]
theorem symm_reindexContinuousMulEquiv_apply (e : n ≃ m) (A : Matrix n n R)
    (g : unitaryGroupOf (A.submatrix e.symm e.symm)) :
    (((reindexContinuousMulEquiv e A).symm g : GL n R) : Matrix n n R) =
      ((g : GL m R) : Matrix m m R).submatrix e e :=
  Equiv.coe_reindexGL e.symm R g

end Matrix.unitaryGroupOf
