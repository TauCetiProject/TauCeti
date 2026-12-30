/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq

/-!
# Continuity of the squared projective trace

The squared trace on `PSL(2, R)` is continuous for the quotient topology when `R` is a topological
commutative ring. Its pullback to `SL(2, R)` is the square of the continuous matrix trace.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.continuous_traceSq` gives continuity of the squared trace.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The squared projective trace is continuous for the quotient topology. -/
@[fun_prop]
theorem continuous_traceSq {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (traceSq : PSL(2, R) → R) := by
  refine (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, R))).continuous_iff.2 ?_
  exact (continuous_subtypeVal.matrix_trace.pow 2 :
    Continuous fun A : SL(2, R) ↦ (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2).congr
    fun A ↦ (traceSq_mk A).symm

end Matrix.ProjectiveSpecialLinearGroup
