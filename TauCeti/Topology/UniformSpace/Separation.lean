/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Separation

/-!
# The uniformity of a separation quotient

If the uniformity of a space is countably generated, then so is the uniformity of its separation
quotient.

## Main results

* `SeparationQuotient.instIsCountablyGeneratedUniformity`: the uniformity of a separation quotient
  is countably generated if the uniformity of the space is.
-/

public section

open Filter
open scoped Uniformity

/-- The uniformity of a separation quotient is countably generated if the uniformity of the space
is. -/
instance SeparationQuotient.instIsCountablyGeneratedUniformity {α : Type*} [UniformSpace α]
    [(𝓤 α).IsCountablyGenerated] : (𝓤 (SeparationQuotient α)).IsCountablyGenerated := by
  rw [SeparationQuotient.uniformity_eq]
  infer_instance
