/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Segments in topological affine spaces

The points `AffineMap.lineMap p q t` of the line through `p` and `q` tend to `p` as `t` tends to
`0` (`AffineMap.tendsto_lineMap_zero`).

The endpoints of a closed segment avoiding a closed set in a topological real affine
space can be perturbed while keeping the segment disjoint from that set.

Adapted from `Mei/Geometry/Affine/Segment.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Filter Topology

/-- The points `lineMap p q t` tend to `p` as `t` tends to `0`. -/
theorem AffineMap.tendsto_lineMap_zero {R V P : Type*} [Ring R] [TopologicalSpace R]
    [AddCommGroup V] [Module R V] [TopologicalSpace V] [ContinuousSMul R V] [AddTorsor V P]
    [TopologicalSpace P] [IsTopologicalAddTorsor P] (p q : P) :
    Tendsto (fun t : R => lineMap p q t) (𝓝 0) (𝓝 p) := by
  simpa using (lineMap_continuous (R := R) (p := p) (q := q)).tendsto 0

/-- Avoiding a closed set along an entire closed segment is an open condition on its endpoints. -/
theorem IsClosed.isOpen_setOf_lineMap_notMem
    {V P : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
    [AddTorsor V P] [TopologicalSpace P] [IsTopologicalAddTorsor P] {S : Set P}
    (hS : IsClosed S) :
    IsOpen {p : P × P | ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p.1 p.2 t ∉ S} := by
  let f (q : (P × P) × Icc (0 : ℝ) 1) := AffineMap.lineMap q.1.1 q.1.2 (q.2 : ℝ)
  have hc : Continuous f :=
    continuous_fst.fst.lineMap continuous_fst.snd (continuous_subtypeVal.comp continuous_snd)
  have hclosed := isClosedMap_fst_of_compactSpace _ (hS.preimage hc)
  convert hclosed.isOpen_compl using 1
  ext p
  simp [f, Set.mem_image, Prod.exists, not_exists]
