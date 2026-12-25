/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Extended-distance-preserving open partial homeomorphisms

The inverse and transition of distance-preserving open parametrizations preserve
extended distances on their corresponding domains.
-/

public section

open Set

/-- The inverse of a distance-preserving open parametrization preserves extended distances on
its target. -/
theorem OpenPartialHomeomorph.edist_symm_eq_of_edist_eq {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (a : OpenPartialHomeomorph X Y)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, edist (a x) (a y) = edist x y)
    {u v : Y} (hu : u ∈ a.target) (hv : v ∈ a.target) :
    edist (a.symm u) (a.symm v) = edist u v := by
  simpa only [a.right_inv hu, a.right_inv hv] using
    (ha _ (a.map_target hu) _ (a.map_target hv)).symm

/-- The transition between two extended-distance-preserving open parametrizations preserves
extended distances on the overlap in the coordinates of the first. -/
theorem OpenPartialHomeomorph.edist_trans_symm_eq_of_edist_eq {X E F : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (a : OpenPartialHomeomorph E X) (b : OpenPartialHomeomorph F X)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, edist (a x) (a y) = edist x y)
    (hb : ∀ x ∈ b.source, ∀ y ∈ b.source, edist (b x) (b y) = edist x y)
    {x y : E} (hx : x ∈ (a.trans b.symm).source) (hy : y ∈ (a.trans b.symm).source) :
    edist ((a.trans b.symm) x) ((a.trans b.symm) y) = edist x y := by
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hx hy
  exact (b.edist_symm_eq_of_edist_eq hb hx.2 hy.2).trans (ha x hx.1 y hy.1)

/-- The inverse of a distance-preserving open parametrization preserves distances on
its target. -/
theorem OpenPartialHomeomorph.dist_symm_eq_of_dist_eq {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (a : OpenPartialHomeomorph X Y)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, dist (a x) (a y) = dist x y)
    {u v : Y} (hu : u ∈ a.target) (hv : v ∈ a.target) :
    dist (a.symm u) (a.symm v) = dist u v := by
  rw [dist_edist, dist_edist, a.edist_symm_eq_of_edist_eq (fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, ha x hx y hy]) hu hv]

/-- The transition between two distance-preserving open parametrizations preserves distances
on the overlap in the coordinates of the first. -/
theorem OpenPartialHomeomorph.dist_trans_symm_eq_of_dist_eq {X E F : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace E] [PseudoMetricSpace F]
    (a : OpenPartialHomeomorph E X) (b : OpenPartialHomeomorph F X)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, dist (a x) (a y) = dist x y)
    (hb : ∀ x ∈ b.source, ∀ y ∈ b.source, dist (b x) (b y) = dist x y)
    {x y : E} (hx : x ∈ (a.trans b.symm).source) (hy : y ∈ (a.trans b.symm).source) :
    dist ((a.trans b.symm) x) ((a.trans b.symm) y) = dist x y := by
  rw [dist_edist, dist_edist, a.edist_trans_symm_eq_of_edist_eq b
    (fun u hu v hv ↦ by rw [edist_dist, edist_dist, ha u hu v hv])
    (fun u hu v hv ↦ by rw [edist_dist, edist_dist, hb u hu v hv]) hx hy]
