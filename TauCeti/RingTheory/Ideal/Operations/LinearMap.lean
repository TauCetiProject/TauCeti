/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Linear maps and ideal multiples of submodules over a smaller ring

Let `M` and `N` be modules over a ring `K` and over a ring `O` with compatible actions, for instance
vector spaces over the fraction field of `O`, and let `I` be an ideal of `O`. A `K`-linear map that
sends an `O`-submodule `L` of `M` into an `O`-submodule `L'` of `N` sends `I • L` into `I • L'`
(`Submodule.map_mem_smul`).
-/

public section

namespace Submodule

variable {O K M N : Type*} [Semiring O] [Semiring K] [AddCommMonoid M] [AddCommMonoid N]
  [Module O M] [Module K M] [Module O N] [Module K N] [LinearMap.CompatibleSMul M N O K]

/-- A `K`-linear map that sends an `O`-submodule `L` into an `O`-submodule `L'` sends `I • L` into
`I • L'`, for every ideal `I` of `O`. -/
theorem map_mem_smul {L : Submodule O M} {L' : Submodule O N} {g : M →ₗ[K] N}
    (hg : ∀ x ∈ L, g x ∈ L') {I : Ideal O} {x : M} (hx : x ∈ I • L) : g x ∈ I • L' := by
  have hle : L ≤ L'.comap (g.restrictScalars O) := fun y hy => by simpa using hg y hy
  simpa using smul_comap_le_comap_smul (g.restrictScalars O) L' I (smul_mono_right I hle hx)

end Submodule
