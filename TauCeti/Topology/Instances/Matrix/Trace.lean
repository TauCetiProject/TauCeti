/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# The trace of matrices, as a continuous linear map

For the entrywise product topology the trace of a square matrix is a finite sum of continuous
functions, so `Matrix.traceLinearMap` is a continuous linear map. The entries may lie in any
topological module over the ring of scalars, so this covers for instance the trace of complex
matrices as a real linear map. The topologies of Mathlib's scoped matrix norms agree with the
product topology by definition, so the map can be used with each of them; its definition is exposed
so that its values unfold to traces there too.

## Main definitions

* `Matrix.traceCLM`: the trace as a continuous linear map.
-/

public section

namespace Matrix

variable (n R A : Type*) [Fintype n] [Semiring R] [AddCommMonoid A] [TopologicalSpace A]
  [ContinuousAdd A] [Module R A]

/-- The trace of square matrices as a continuous linear map, for the entrywise product topology. -/
@[expose] def traceCLM : Matrix n n A →L[R] A where
  toLinearMap := traceLinearMap n R A
  cont := continuous_id.matrix_trace

variable {n A}

/-- `Matrix.traceCLM` is the trace. -/
@[simp]
theorem traceCLM_apply (M : Matrix n n A) : traceCLM n R A M = M.trace :=
  (rfl)

end Matrix
