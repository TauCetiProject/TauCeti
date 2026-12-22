/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Flattening invertible block matrices is continuous

Over a topological ring, the isomorphism `TauCeti.flattenGL` from the invertible `k × k` matrices
with entries in `Matrix ι ι R` to the invertible matrices of size `k * card ι` over `R` is
continuous (`TauCeti.continuous_flattenGL`), for the units topologies. So it carries paths of
invertible block matrices to paths of invertible matrices.

In the stable component group, flattening the block matrix `diag(1, …, 1, p)` gives the class of `p`
(`TauCeti.StableComponentGroup.mk_flattenGL_diagonal_snoc_one`).
-/

public section

open Matrix

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- Flattening invertible block matrices is continuous. -/
@[fun_prop]
theorem continuous_flattenGL (k : ℕ) : Continuous (flattenGL ι R k) := by
  have h : Continuous fun u : GL (Fin k) (Matrix ι ι R) ↦
      (flattenGL ι R k u : Matrix (Fin (k * Fintype.card ι)) (Fin (k * Fintype.card ι)) R) := by
    refine continuous_matrix fun p q ↦ ?_
    obtain ⟨⟨i, a⟩, rfl⟩ :=
      (((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv).surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ :=
      (((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv).surjective q
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      flattenGL_apply_finProdFinEquiv]
    exact Units.continuous_val.matrix_elem i j |>.matrix_elem a b
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  simp only [← map_inv]
  exact h.comp continuous_inv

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
