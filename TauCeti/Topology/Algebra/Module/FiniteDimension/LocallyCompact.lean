/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Topological vector spaces locally inverted into a locally compact space

A Hausdorff topological vector space `V` over a complete nontrivially normed field is
finite-dimensional as soon as a neighbourhood of a point `p₀` in it is mapped into a locally compact
space `X` by a map with a continuous left inverse: maps `ψ : V → X`, continuous at `p₀`, and
`φ : X → V`, continuous near `ψ p₀`, with `φ (ψ p) = p` for `p` near `p₀`. No algebraic structure on
`X` is used. This is how a chart of a locally compact space with values in `V` bounds the dimension
of `V`.

A compact neighbourhood `K` of `ψ p₀` on which `φ` is continuous has a compact image, and
`φ '' K` contains every `p = φ (ψ p)` near `p₀`. So `V` is locally compact, hence
finite-dimensional by Riesz's theorem.

## Main results

* `TauCeti.finiteDimensional_of_eventually_leftInverse`: the criterion above.

## References

* The last step is Riesz's theorem, `FiniteDimensional.of_locallyCompactSpace` in Mathlib.
-/

public section

open Filter Topology

namespace TauCeti

/-- **A Hausdorff topological vector space that is, near a point `p₀`, continuously inverted into a
locally compact space is finite-dimensional.** If `ψ : V → X` is continuous at `p₀`, `φ : X → V` is
continuous near `ψ p₀`, and `φ (ψ p) = p` for `p` near `p₀`, with `X` locally compact, then `V` is
finite-dimensional over the complete nontrivially normed field `𝕜`. -/
theorem finiteDimensional_of_eventually_leftInverse (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {X V : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    {φ : X → V} {ψ : V → X} {p₀ : V} (hψ : ContinuousAt ψ p₀)
    (hφ : ∀ᶠ x in 𝓝 (ψ p₀), ContinuousAt φ x) (hφψ : ∀ᶠ p in 𝓝 p₀, φ (ψ p) = p) :
    FiniteDimensional 𝕜 V := by
  -- a compact neighbourhood `K` of `ψ p₀` on which `φ` is continuous
  obtain ⟨K, hK, hKφ, hKc⟩ := local_compact_nhds hφ
  -- its compact image is a neighbourhood of `p₀`, since it contains every `p = φ (ψ p)` near `p₀`
  have hmem : φ '' K ∈ 𝓝 p₀ := by
    filter_upwards [hφψ, hψ.preimage_mem_nhds hK] with p hp hpK
    exact ⟨ψ p, hpK, hp⟩
  have := (hKc.image_of_continuousOn fun x hx ↦
    (hKφ hx).continuousWithinAt).locallyCompactSpace_of_mem_nhds_of_addGroup hmem
  exact .of_locallyCompactSpace 𝕜

end TauCeti

end
