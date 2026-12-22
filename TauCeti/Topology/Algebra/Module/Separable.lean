/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Separable sets and increasing sequences of finitely generated submodules

A separable subset `S` of a topological module lies in the closure of the union of an increasing
sequence of finitely generated submodules
(`TopologicalSpace.IsSeparable.exists_monotone_fg_subset_closure_iUnion`): the spans of the initial
segments of a sequence whose closure contains `S`. No compatibility between the topology and the
module structure is needed. Over a division ring the submodules are finite-dimensional.

When the topology comes from a distance, the distances from every point of the closure of `S` to
these submodules tend to `0` (`TopologicalSpace.IsSeparable.exists_monotone_fg_tendsto_infDist`).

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

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Finitely generated approximation of a separable set**: a separable subset `S` of a
topological module lies in the closure of the union of an increasing sequence of finitely generated
submodules. -/
theorem exists_monotone_fg_subset_closure_iUnion [TopologicalSpace M] {S : Set M}
    (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule R M, Monotone V ∧ (∀ n, (V n).FG) ∧
      S ⊆ closure (⋃ n, (V n : Set M)) := by
  obtain ⟨c, hc, hSc⟩ := hS
  -- Adding `0` to `c` makes it the range of a sequence.
  obtain ⟨x, hx⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 c)
  refine ⟨fun n ↦ .span R (x '' Iic n), fun m n h ↦ Submodule.span_mono
    (image_mono (Iic_subset_Iic.2 h)), fun n ↦ Submodule.fg_span ((finite_Iic n).image x),
    hSc.trans (closure_mono fun y hy ↦ ?_)⟩
  obtain ⟨n, rfl⟩ : y ∈ range x := hx ▸ mem_insert_of_mem 0 hy
  exact mem_iUnion.2 ⟨n, Submodule.subset_span ⟨n, self_mem_Iic, rfl⟩⟩

/-- For a separable subset `S` of a module with a distance, there is an increasing sequence of
finitely generated submodules whose distance to every point of the closure of `S` tends to `0`. -/
theorem exists_monotone_fg_tendsto_infDist [PseudoMetricSpace M] {S : Set M}
    (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule R M, Monotone V ∧ (∀ n, (V n).FG) ∧
      ∀ y ∈ closure S, Tendsto (fun n ↦ Metric.infDist y (V n : Set M)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hfg, hSV⟩ := hS.exists_monotone_fg_subset_closure_iUnion R
  exact ⟨V, hV, hfg, fun y hy ↦ Monotone.tendsto_infDist_of_mem_closure_iUnion
    (fun _ _ h ↦ hV h) (closure_minimal hSV isClosed_closure hy)⟩

end TopologicalSpace.IsSeparable
