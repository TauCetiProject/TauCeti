/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# Scalar shifts of closed partial linear maps

A scalar shift `A - z I` (`LinearPMap.subScalar`) of a closed operator `A` is closed
(`LinearPMap.IsClosed.subScalar`). The analogous statement for self-adjoint operators and real
shifts is `IsSelfAdjoint.subScalar_ofReal`.
-/

public section

namespace LinearPMap

variable {R S E : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- A scalar shift `A - z I` of a closed operator `A` is closed, as adding the continuous linear map
`z I` to it gives `A` (`LinearPMap.IsClosed.of_vadd`). -/
theorem IsClosed.subScalar [DistribSMul S E] [SMulCommClass R S E] [ContinuousConstSMul S E]
    [ContinuousAdd E] {A : E →ₗ.[R] E} (hA : A.IsClosed) (z : S) : (A.subScalar z).IsClosed := by
  refine .of_vadd ⟨z • LinearMap.id, continuous_const_smul z⟩ ?_
  simpa [subScalar] using hA

end LinearPMap
