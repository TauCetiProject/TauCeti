/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Separable sets, convex hulls and increasing sequences of finitely generated submodules

A separable subset `S` of a topological module lies in the closure of the union of an increasing
sequence of finitely generated submodules
(`TopologicalSpace.IsSeparable.exists_monotone_fg_subset_closure_iUnion`): the spans of an
increasing sequence of finite sets whose union is a countable set with closure containing `S`. No
compatibility between the topology and the module structure is needed. Over a division ring the
submodules are finite-dimensional.

When the topology comes from a distance, the distances from every point of the closure of `S` to
these submodules tend to `0` (`TopologicalSpace.IsSeparable.exists_monotone_fg_tendsto_infDist`).

The convex hull of a separable set is separable (`TopologicalSpace.IsSeparable.convexHull`), since
it is contained in the span.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne, declaration
`exists_finiteDimensional_tendsto_starProjection`, which is stated there for real inner product
spaces.
-/

public section

open Filter Set
open scoped Topology

namespace TopologicalSpace.IsSeparable

/-- The convex hull of a separable set is separable, over a separable ordered scalar ring. -/
protected theorem convexHull {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
    [SeparableSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul 𝕜 E] {s : Set E} (hs : IsSeparable s) : IsSeparable (convexHull 𝕜 s) :=
  (hs.span (R := 𝕜)).mono (convexHull_min Submodule.subset_span (Submodule.span 𝕜 s).convex)

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Finitely generated approximation of a separable set**: a separable subset `S` of a
topological module lies in the closure of the union of an increasing sequence of finitely generated
submodules. -/
theorem exists_monotone_fg_subset_closure_iUnion [TopologicalSpace M] {S : Set M}
    (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule R M, Monotone V ∧ (∀ n, (V n).FG) ∧
      S ⊆ closure (⋃ n, (V n : Set M)) := by
  obtain ⟨c, hc, hSc⟩ := hS
  set K := hc.finiteExhaustion
  refine ⟨fun n ↦ .span R (K n), fun m n h ↦ Submodule.span_mono (K.mono h),
    fun n ↦ Submodule.fg_span (K.finite n), hSc.trans (closure_mono ?_)⟩
  exact K.iUnion_eq.symm.subset.trans (iUnion_mono fun n ↦ Submodule.subset_span)

/-- For a separable subset `S` of a module with a distance, there is an increasing sequence of
finitely generated submodules whose distance to every point of the closure of `S` tends to `0`. -/
theorem exists_monotone_fg_tendsto_infDist [PseudoMetricSpace M] {S : Set M}
    (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule R M, Monotone V ∧ (∀ n, (V n).FG) ∧
      ∀ y ∈ closure S, Tendsto (fun n ↦ Metric.infDist y (V n : Set M)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hfg, hSV⟩ := hS.exists_monotone_fg_subset_closure_iUnion R
  exact ⟨V, hV, hfg, fun y hy ↦ Metric.tendsto_infDist_of_mem_closure_iUnion
    (fun _ _ h ↦ hV h) (closure_minimal hSV isClosed_closure hy)⟩

end TopologicalSpace.IsSeparable
