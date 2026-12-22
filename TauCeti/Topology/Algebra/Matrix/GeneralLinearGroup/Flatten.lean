/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
import Mathlib.Topology.Algebra.Group.Units

/-!
# Flattening invertible block matrices is continuous

Over a topological ring, the isomorphism `TauCeti.flattenGL` from the invertible `k × k` matrices
with entries in `Matrix ι ι R` to the invertible matrices of size `k * card ι` over `R` is
continuous (`TauCeti.continuous_flattenGL`), for the units topologies. So it carries paths of
invertible block matrices to paths of invertible matrices.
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

end TauCeti
