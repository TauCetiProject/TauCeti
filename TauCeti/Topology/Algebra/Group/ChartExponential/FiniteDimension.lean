/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Topology.Algebra.Group.ChartExponential
import TauCeti.Topology.Algebra.Module.FiniteDimension.LocallyCompact

/-!
# Finite-dimensionality of a space with a chart of a locally compact space

Let `G` be a locally compact space with an addition and a zero, `V` a normed group that is a
topological vector space over a complete nontrivially normed field `𝕜`, and `φ : G → V`,
`ψ : V → G` maps with `ψ 0 = 0`, `φ` continuous near `0`, `ψ` continuous at `0`, and
`‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` for `(p, q)` near `0`. This file shows that `V` is
finite-dimensional over `𝕜`. The bound at `q = 0` says that `φ ∘ ψ` is the identity near `0`
(`TauCeti.ChartExponential.eventually_φ_ψ`), so `V` is locally inverted into a locally compact
space, and `TauCeti.finiteDimensional_of_eventually_leftInverse` applies.

These are some of the hypotheses of `TauCeti.tendsto_nsmul_chartExp`, on the exponential of a
compact commutative group with one chart. That `ψ ∘ φ` is the identity near `0`, that `G` is a
topological group and that `V` is a real normed space are not needed here.

## Main results

* `TauCeti.finiteDimensional_of_chart`: `V` is finite-dimensional.
-/

public section

open Filter Topology

namespace TauCeti

/-- **A normed group with a continuous scalar multiplication that carries a chart of a locally
compact space with addition is finite-dimensional**, over any complete nontrivially normed field
`𝕜`. The chart `(φ, ψ)` is as in `tendsto_nsmul_chartExp`, but `ψ ∘ φ` need not be the identity
near `0`, and the addition of `G` need only satisfy `x + 0 = x` and `0 + x = x`. -/
theorem finiteDimensional_of_chart (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {G V : Type*} [AddZeroClass G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NormedAddCommGroup V] [Module 𝕜 V] [ContinuousSMul 𝕜 V] {φ : G → V} {ψ : V → G}
    (hψ0 : ψ 0 = 0) (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
    (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0,
      ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖) :
    FiniteDimensional 𝕜 V :=
  finiteDimensional_of_eventually_leftInverse 𝕜 hψ (by rwa [hψ0])
    (ChartExponential.eventually_φ_ψ hψ0 hm)

end TauCeti

end
