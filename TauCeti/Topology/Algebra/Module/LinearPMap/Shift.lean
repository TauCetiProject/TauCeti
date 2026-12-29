/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Scalar shifts of closed partial linear maps

A scalar shift `A - z I` (`LinearPMap.subScalar`) of a closed operator `A` is closed
(`LinearPMap.IsClosed.subScalar`). The analogous statement for self-adjoint operators and real
shifts is `IsSelfAdjoint.subScalar_ofReal`.
-/

public section

namespace LinearPMap

variable {R S E : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- A scalar shift `A - z I` of a closed operator `A` is closed: its graph is the preimage of the
graph of `A` under the continuous map `(x, y) ↦ (x, y + z • x)`. -/
theorem IsClosed.subScalar [DistribSMul S E] [SMulCommClass R S E] [ContinuousConstSMul S E]
    [ContinuousAdd E] {A : E →ₗ.[R] E} (hA : A.IsClosed) (z : S) : (A.subScalar z).IsClosed := by
  have h : ((A.subScalar z).graph : Set (E × E)) =
      (fun p : E × E ↦ (p.1, p.2 + z • p.1)) ⁻¹' A.graph := by
    ext ⟨x, y⟩
    exact mem_graph_subScalar_iff
  rw [LinearPMap.IsClosed, h]
  exact hA.preimage (continuous_fst.prodMk (continuous_snd.add (continuous_fst.const_smul z)))

end LinearPMap
