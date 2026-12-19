/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.AffineSubspace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closure and affine span

In a Hausdorff topological vector space over a complete nontrivially normed field, a
finite-dimensional subspace is closed (`Submodule.isClosed_of_finiteDimensional`), and an affine
subspace is closed exactly when its direction is (`AffineSubspace.isClosed_direction_iff`). Hence
the closure of a set with finite-dimensional vector span lies in its affine span
(`TauCeti.closure_subset_affineSpan`). In a finite-dimensional space this holds for every set.

## Main results

* `TauCeti.closure_subset_affineSpan`: `closure s ⊆ affineSpan 𝕜 s` when `vectorSpan 𝕜 s` is
  finite-dimensional.
-/

public section

namespace TauCeti

variable {𝕜 V P : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V] [ContinuousSMul 𝕜 V] [T2Space V]
  [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P]

/-- The closure of a set with finite-dimensional vector span lies in its affine span, which is
closed. In a finite-dimensional space this holds for every set. -/
theorem closure_subset_affineSpan (s : Set P) [FiniteDimensional 𝕜 (vectorSpan 𝕜 s)] :
    closure s ⊆ (affineSpan 𝕜 s : Set P) :=
  closure_minimal (subset_affineSpan 𝕜 s) <| (affineSpan 𝕜 s).isClosed_direction_iff.1 <| by
    rw [direction_affineSpan]
    exact (vectorSpan 𝕜 s).isClosed_of_finiteDimensional

end TauCeti
