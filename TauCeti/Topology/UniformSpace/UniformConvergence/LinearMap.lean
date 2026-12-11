/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Linear maps and uniform closures of spans

For a linear map `L` between spaces of functions `X → E` and `Y → F` with values in seminormed
modules, `LinearMap.ofFun_mem_closure_span_of_bound` shows that if `L` multiplies uniform bounds
by at most a constant `C` and sends a set `S` into the span of a set `D`, then `L` sends uniform
limits of linear combinations of functions in `S` to uniform limits of linear combinations of
functions in `D`. The closures are taken in `UniformFun`, the type of functions with the topology
of uniform convergence.

## Main results

* `LinearMap.ofFun_mem_closure_span_of_bound`: a linear map that is bounded for the uniform
  norm and sends `S` into the span of `D` sends the uniform closure of the span of `S` into
  that of the span of `D`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.map_mem_uniformClosure_of_bound` in `src/Lib/GaloisRep/WeightCongruence.lean`.
Ports the approach of @weiwensangsang,
[Tau Ceti PR #54323](https://github.com/TauCetiProject/TauCeti/pull/54323).
-/

public section

namespace LinearMap

variable {k X Y E F : Type*} [Semiring k] [SeminormedAddCommGroup E] [Module k E]
  [SeminormedAddCommGroup F] [Module k F]

/-- A linear map `L` between spaces of functions with values in seminormed modules that
multiplies uniform bounds by at most `C` and sends `S` into the span
of `D` sends uniform limits of combinations of functions in `S` to uniform limits of
combinations of functions in `D`. -/
theorem ofFun_mem_closure_span_of_bound (L : (X → E) →ₗ[k] Y → F) {S : Set (X → E)}
    {D : Set (Y → F)} {C : ℝ}
    (hbound : ∀ (φ : X → E) (δ : ℝ), 0 < δ → (∀ x, ‖φ x‖ ≤ δ) → ∀ y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ Submodule.span k D) {φ : X → E}
    (hφ : UniformFun.ofFun φ ∈ closure (UniformFun.ofFun '' (Submodule.span k S : Set (X → E)))) :
    UniformFun.ofFun (L φ) ∈
      closure (UniformFun.ofFun '' (Submodule.span k D : Set (Y → F))) := by
  rw [mem_closure_iff_nhds_basis (UniformFun.hasBasis_nhds_of_basis _ _ _
    Metric.uniformity_basis_dist_le)] at hφ ⊢
  intro ε hε
  have hC : 0 < max C 1 := lt_max_of_lt_right one_pos
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hψφ⟩ := hφ (ε / max C 1) (div_pos hε hC)
  refine ⟨_, ⟨L ψ, Submodule.span_le (p := (Submodule.span k D).comap L) |>.2 hS hψ, rfl⟩,
    fun y ↦ ?_⟩
  simp only [UniformFun.gen, Set.mem_ofPred_eq, UniformFun.toFun_ofFun, dist_eq_norm] at hψφ ⊢
  calc ‖L φ y - L ψ y‖ = ‖L (φ - ψ) y‖ := by simp
    _ ≤ C * (ε / max C 1) := hbound _ _ (div_pos hε hC) hψφ y
    _ ≤ max C 1 * (ε / max C 1) := by gcongr; exact le_max_left _ _
    _ = ε := mul_div_cancel₀ ε hC.ne'

end LinearMap
