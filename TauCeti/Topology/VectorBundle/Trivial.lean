/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Charts of the trivial vector bundle

The trivial bundle `Bundle.Trivial B F` has the single global trivialization
`Bundle.Trivial.trivialization B F`, which is its preferred chart `trivializationAt` at every point.
So that chart reads every fibre identically
(`Bundle.Trivial.continuousLinearMapAt_trivializationAt_apply`), the form in which it appears when
the coordinates of a section of a bundle of forms or maps with values in a trivial bundle are
computed. Hence a linear map between fibres of trivial bundles is its own coordinate expression
(`Bundle.Trivial.inCoordinates_trivial`).
-/

public section

open Bundle

namespace Bundle.Trivial

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The chart of the trivial bundle at any point reads every fibre identically. -/
theorem continuousLinearMapAt_trivializationAt_apply (x₀ x : B) (z : F) :
    (trivializationAt F (Trivial B F) x₀).continuousLinearMapAt 𝕜 x z = z :=
  -- `trivializationAt` of the trivial bundle is `Bundle.Trivial.trivialization` by definition.
  ContinuousLinearMap.ext_iff.mp (continuousLinearMapAt_trivialization 𝕜 B F x) z

/-- In the coordinates of trivial bundles a continuous semilinear map between fibres is itself. -/
@[simp]
theorem inCoordinates_trivial {𝕜' B' F' : Type*} [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'}
    [TopologicalSpace B'] [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] (x₀ x : B) (y₀ y : B')
    (A : F →SL[σ] F') :
    ContinuousLinearMap.inCoordinates F (Trivial B F) F' (Trivial B' F') x₀ x y₀ y A = A := by
  ext v
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, continuousLinearMapAt_trivializationAt_apply]
  exact congrArg A (ContinuousLinearMap.ext_iff.mp (symmL_trivialization 𝕜 B F x) v)

end Bundle.Trivial
