/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Sums of equicontinuous families of continuous linear maps

Let `N` be a complete Hausdorff linearly topologized module and `g i : M → N` a family of continuous
linear maps which tends to zero pointwise along the cofinite filter. Then the series `∑ i, g i m`
converges for every `m`, since `N` is nonarchimedean. If the family is equicontinuous at zero, then
its sum is a continuous linear map too. No norm is needed. Convergence alone does not suffice: on
the finitely supported sequences with the topology of coordinatewise convergence, the sum of the
coordinate functionals is discontinuous.

## Main results

* `TauCeti.exists_continuousLinearMap_hasSum_of_tendsto_cofinite`: the sum of a family of
  continuous linear maps which is equicontinuous at zero and tends to zero pointwise.
-/

public section

open Filter Topology

namespace TauCeti

/-- Let the continuous linear maps `g i : M → N` into a complete Hausdorff linearly topologized
module tend to zero pointwise along the cofinite filter, and let them be equicontinuous at zero:
every neighbourhood of zero contains `g i m` for all `i`, for all `m` near zero. Then the series
`∑ i, g i m` converge, and some continuous linear map has them as its values. -/
theorem exists_continuousLinearMap_hasSum_of_tendsto_cofinite {R M N ι : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [AddCommGroup N]
    [Module R N] [UniformSpace N] [IsUniformAddGroup N] [IsLinearTopology R N] [CompleteSpace N]
    [T2Space N] (g : ι → M →L[R] N) (h₀ : ∀ m, Tendsto (g · m) cofinite (𝓝 0))
    (h : ∀ U ∈ 𝓝 (0 : N), ∀ᶠ m in 𝓝 (0 : M), ∀ i, g i m ∈ U) :
    ∃ φ : M →L[R] N, ∀ m, HasSum (g · m) (φ m) := by
  have := IsLinearTopology.nonarchimedeanAddGroup R (M := N)
  have := IsLinearTopology.continuousConstSMul R N
  have hs (m : M) : Summable (g · m) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (h₀ m)
  let φ : M →ₗ[R] N :=
    { toFun m := ∑' i, g i m
      map_add' x y := by simpa using (hs x).tsum_add (hs y)
      map_smul' r x := by simpa using (hs x).tsum_const_smul r }
  refine ⟨⟨φ, continuous_of_continuousAt_zero φ ?_⟩, fun m ↦ (hs m).hasSum⟩
  rw [ContinuousAt, map_zero]
  refine (IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff.mpr fun U hU ↦ ?_
  filter_upwards [h U (hU.mem_nhds U.zero_mem)] with m hm
  exact tsum_mem (U.toAddSubgroup.isClosed_of_isOpen hU) hm

end TauCeti
