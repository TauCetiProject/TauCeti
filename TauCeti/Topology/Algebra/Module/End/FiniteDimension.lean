/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous endomorphisms in finite dimension

The inverse of `Module.End.toContinuousLinearMap` sends a continuous endomorphism
to its underlying linear map.
-/

public section

namespace Module.End

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The inverse endomorphism equivalence forgets continuity. -/
@[simp]
theorem toContinuousLinearMap_symm_apply (x : E →L[𝕜] E) :
    (toContinuousLinearMap (𝕜 := 𝕜) E).symm x = x.toLinearMap :=
  rfl

end Module.End
