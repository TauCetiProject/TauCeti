/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Trace.Basic

/-!
# The field trace in a normal closure

For a finite separable extension `L/K`, the trace of `x` is the sum of its images under the
`K`-embeddings of `L` into its normal closure in an algebraically closed field `Ω`.
-/

public section

open IntermediateField

namespace normalClosure

/-- The trace of an element of a finite separable extension, computed in the normal closure. -/
theorem algebraMap_trace_eq_sum (K L Ω : Type*) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed Ω] (x : L) :
    algebraMap K (normalClosure K L Ω) (Algebra.trace K L x) =
      ∑ σ : L →ₐ[K] normalClosure K L Ω, σ x := by
  apply Subtype.val_injective
  rw [IntermediateField.coe_sum, IntermediateField.coe_algebraMap_apply,
    trace_eq_sum_embeddings Ω]
  -- The equivalence postcomposes each embedding with the inclusion into Ω.
  exact (Fintype.sum_equiv (normalClosure.algHomEquiv K L Ω) _ _ fun _ ↦ rfl).symm

end normalClosure
