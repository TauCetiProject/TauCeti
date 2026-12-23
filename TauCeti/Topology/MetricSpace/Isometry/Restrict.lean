/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Restricting distance-preserving maps to subtypes

If a distance-preserving map `f : X → Y` maps `s` into `t`, then its restriction
`Set.MapsTo.restrict f s t : s → t` preserves distances (`Isometry.mapsToRestrict`). Together with
`Isometry.mapsTo_eball`, this restricts a distance-preserving map to finite-distance components.

`Isometry.continuousOn_uncurry_prod_closedBall_inter_range_iff` tests joint continuity on
the image of a closed ball by parametrizing it with the original ball.
-/

public section

/-- The restriction of a distance-preserving map to subtypes it maps between preserves
distances. -/
theorem Isometry.mapsToRestrict {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {s : Set X} {t : Set Y} (h : Set.MapsTo f s t) :
    Isometry (h.restrict f s t) :=
  fun x y ↦ hf.edist_eq x y

open Set Metric in
/-- Joint continuity on the part of a closed ball in the range of an isometry is equivalent
to joint continuity after pulling back to the closed ball in the domain. -/
theorem Isometry.continuousOn_uncurry_prod_closedBall_inter_range_iff
    {X Y P M : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TopologicalSpace P] [TopologicalSpace M] {e : X → Y} (he : Isometry e)
    (x : X) (r : ℝ) {φ : P → Y → M} :
    ContinuousOn (Function.uncurry φ) (univ ×ˢ (closedBall (e x) r ∩ range e)) ↔
      Continuous fun q : P × closedBall x r ↦ φ q.1 (e q.2) := by
  conv_lhs =>
    rw [← image_preimage_eq_inter_range, he.preimage_closedBall, ← image_id (univ : Set P),
      ← prodMap_image_prod,
      (Topology.IsInducing.id.prodMap he.isUniformInducing.isInducing).continuousOn_image_iff,
      ← Subtype.range_val (s := closedBall x r), ← image_univ, ← image_id (univ : Set P),
      ← prodMap_image_prod, (Topology.IsInducing.id.prodMap .subtypeVal).continuousOn_image_iff,
      univ_prod_univ, continuousOn_univ]
  rfl
