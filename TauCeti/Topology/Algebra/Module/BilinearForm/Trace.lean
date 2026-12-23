/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace
public import TauCeti.Topology.Algebra.Module.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Traces of continuous bilinear forms with one index raised

A nondegenerate continuous bilinear form `g` on a finite-dimensional Hausdorff topological vector
space is invertible as a map into the dual. Composing a second form `C` with its inverse gives the
endomorphism obtained from `C` by raising one index.

## Main results

* `ContinuousLinearMap.traceCLM_inverse_comp_eq_traceOf`: the trace of that endomorphism is the
  trace of `C` with respect to `g`.
-/

public section

namespace TauCeti

/-- Raising one index of a bilinear form `C` with the inverse of a nondegenerate form `g` and taking
the endomorphism trace gives the trace of `C` with respect to `g`. No symmetry or positivity of `g`
is assumed. -/
theorem _root_.ContinuousLinearMap.traceCLM_inverse_comp_eq_traceOf {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
    [FiniteDimensional 𝕜 V] (g : V →L[𝕜] V →L[𝕜] 𝕜) (hg : g.toBilinForm.Nondegenerate)
    (C : V →L[𝕜] V →L[𝕜] 𝕜) :
    traceCLM 𝕜 V (g.inverse ∘L C) = g.toBilinForm.traceOf hg C.toBilinForm := by
  rw [traceCLM_apply]
  refine (g.toBilinForm.traceOf_eq_trace hg fun v w ↦ ?_).symm
  simp [(ContinuousLinearMap.isInvertible_of_separatingLeft hg.1).self_apply_inverse]

end TauCeti
