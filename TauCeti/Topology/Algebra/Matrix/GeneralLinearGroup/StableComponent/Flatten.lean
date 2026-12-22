/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic

/-!
# Flattened block matrices in the stable component group

Over a connected topological ring `R`, the invertible `(d + 1) × (d + 1)` block matrix
`diag(1, …, 1, p)`, whose last diagonal block is an invertible matrix `p` over `R`, flattens to an
invertible matrix over `R` with the same class as `p` in the stable component group
(`TauCeti.StableComponentGroup.mk_flattenGL_diagonal_snoc_one`). It is deduced from the Morita
isomorphism of algebraic `K₁`, along the comparison of `K₁` with the stable component group.
-/

public section

open Matrix

namespace TauCeti

/-- The class of the flattening of the invertible block matrix `diag(1, …, 1, p)` is the class of
`p`. -/
theorem StableComponentGroup.mk_flattenGL_diagonal_snoc_one {R : Type*} [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] [PreconnectedSpace R] {m d : ℕ} (p : GL (Fin m) R) :
    mk R _ (flattenGL (Fin m) R (d + 1) (GeneralLinearGroup.diagonal
      (Fin.snoc (α := fun _ ↦ GL (Fin m) R) 1 p))) = mk R m p := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have (k : ℕ) (hk : k = 0) (w : GL (Fin k) R) : mk R k w = 1 := by
      subst hk
      rw [Subsingleton.elim w 1, map_one]
    have hm0 : m = 0 := Fin.isEmpty_iff.1 hm
    rw [this m hm0, this _ (by simp [hm0])]
  · rw [← AlgebraicK1.toStableComponentGroup_mk, ← AlgebraicK1.toStableComponentGroup_mk,
      ← AlgebraicK1.matrixEquiv_mk, ← AlgebraicK1.mkOfFintype_fin (d + 1),
      AlgebraicK1.mkOfFintype_diagGL, Fin.prod_univ_castSucc]
    simp [AlgebraicK1.matrixEquiv_ofUnits, AlgebraicK1.mkOfFintype_fin]

end TauCeti
