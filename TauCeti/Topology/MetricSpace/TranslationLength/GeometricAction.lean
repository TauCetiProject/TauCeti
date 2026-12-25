/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Geometric
public import TauCeti.Topology.MetricSpace.TranslationLength

import Mathlib.Tactic.TypeStar

/-!
# Bounded translation lengths in geometric actions

`TauCeti.IsGeometricAction.exists_finite_conj_representatives_of_translationLength_le` gives a
finite set of elements of bounded translation length that meets each conjugacy class of such
elements. A point whose displacement approximates the translation length can be moved into a
fixed closed ball. The conjugate maps the resulting point into a larger fixed ball, and metric
properness gives finitely many candidates.

The argument generalizes the use of compact orbit representatives in
`LiZhongQC.lengthSpectrum_discrete` from `lean-low-dimensional-topology`.
Original formalization: Copyright 2026 Wu Xiaobin, released under the Apache License 2.0.
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch08/S30_ModularGroupDiscontinuity.lean#L1318)
[Original source](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch08/S30_ModularGroupDiscontinuity.lean)
[License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/LICENSE).
-/

public section

open Metric

namespace TauCeti

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

/-- For a geometric action, a finite set of elements of translation length at most `L`
meets every conjugacy class of such elements. -/
theorem IsGeometricAction.exists_finite_conj_representatives_of_translationLength_le
    (hact : IsGeometricAction G X) (L : ℝ) :
    ∃ S : Set G, S.Finite ∧ (∀ g ∈ S, translationLength X g ≤ L) ∧
      ∀ g : G, translationLength X g ≤ L → ∃ h : G, h * g * h⁻¹ ∈ S := by
  let := hact.nonempty
  let := hact.isIsometricSMul
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨r, hcover⟩ := (isCoboundedAction_iff_exists_closedBall x₀).mp hact.isCoboundedAction
  let B := closedBall x₀ (r + max L 0 + 1)
  let T : Set G := {g | ((g • ·) '' B ∩ B).Nonempty}
  have hT : T.Finite :=
    hact.isMetricallyProperAction.finite_image_inter_nonempty isBounded_closedBall
  refine ⟨{g ∈ T | translationLength X g ≤ L}, hT.sep _, ?_, ?_⟩
  · exact fun _ hg ↦ (Set.mem_sep_iff.mp hg).2
  intro g hg
  obtain ⟨x, hx⟩ : ∃ x : X, dist (g • x) x < L + 1 := by
    have hlt := hg.trans_lt (lt_add_of_pos_right L zero_lt_one)
    simpa only [le_translationLength_iff, not_forall, not_le] using not_le.mpr hlt
  obtain ⟨h, b, hb, rfl⟩ := hcover x
  let k := h⁻¹ * g * (h⁻¹)⁻¹
  have hk : dist (k • b) b < L + 1 := by
    dsimp only [k]
    rwa [dist_conj_smul, inv_inv]
  have hbB : b ∈ B := closedBall_subset_closedBall (by linarith only [le_max_right L 0]) hb
  have hkb : k • b ∈ B := closedBall_subset_closedBall'
    (by linarith only [mem_closedBall.mp hb, le_max_left L 0]) (mem_closedBall.mpr hk.le)
  refine ⟨h⁻¹, Set.mem_sep ?_ ?_⟩
  · exact ⟨k • b, Set.mem_inter (Set.mem_image_of_mem _ hbB) hkb⟩
  · simpa only [translationLength_conj] using hg

end TauCeti
