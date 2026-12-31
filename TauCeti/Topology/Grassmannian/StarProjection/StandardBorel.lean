/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Topology.Grassmannian.StarProjection.Basic

/-!
# The Grassmannian is a standard Borel space

For a finite-dimensional inner product space `E` over `𝕜 = ℝ` or `ℂ`, the Grassmannian
`Euclidean.grassmannian 𝕜 E k` of orthogonal projections onto the `k`-planes of `E` is a closed
subset of the space of continuous linear maps `E →L[𝕜] E`, so with its Borel σ-algebra it is a
standard Borel space (`Euclidean.standardBorelSpace_grassmannian`). In particular measures on a
product with the Grassmannian can be disintegrated.
-/

public section

namespace Euclidean

/-- The Grassmannian `G(E, k)`, a closed set of operators, is a standard Borel space. -/
instance standardBorelSpace_grassmannian {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E] {k : ℕ} :
    StandardBorelSpace (grassmannian 𝕜 E k) :=
  -- A proper space is second countable, hence so is `E →L[𝕜] E`.
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  isClosed_grassmannian.measurableSet.standardBorel

end Euclidean
