/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Embedding

/-!
# Control functions for coarse embeddings

A coarse embedding admits monotone lower and upper bounds on image distances in terms of
source distances, with the lower bound tending to infinity. Including the radius itself in
the lower infimum handles bounded domains, even the empty space.

## References

* A. Leitner and F. Vigolo, *An invitation to coarse groups* (2023), Example 2.4.8.
-/

public section

open Filter
open scoped NNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Bornologous maps are exactly those admitting a monotone upper control function. -/
theorem bornologous_iff_exists_monotone :
    Bornologous f ↔ ∃ u : ℝ≥0 → ℝ≥0, Monotone u ∧
      ∀ x y, nnDist (f x) (f y) ≤ u (nnDist x y) := by
  rw [bornologous_iff]
  constructor
  · intro hf
    let A (r : ℝ≥0) := {s : ℝ≥0 | ∃ x y, nnDist x y ≤ r ∧ nnDist (f x) (f y) = s}
    have hb (r) : BddAbove (A r) := by
      obtain ⟨S, hS⟩ := hf r
      refine ⟨S.toNNReal, ?_⟩
      rintro _ ⟨x, y, h, rfl⟩
      rw [← NNReal.coe_le_coe, coe_nnDist]
      rw [← NNReal.coe_le_coe, coe_nnDist] at h
      exact (hS x y h).trans S.le_coe_toNNReal
    refine ⟨fun r ↦ sSup (A r), ?_, fun x y ↦ le_csSup (hb _) ⟨x, y, le_rfl, rfl⟩⟩
    intro r t h
    apply csSup_le'
    rintro _ ⟨x, y, hxy, rfl⟩
    exact le_csSup (hb t) ⟨x, y, hxy.trans h, rfl⟩
  · rintro ⟨u, hu, h⟩ R
    refine ⟨u R.toNNReal, fun x y hxy ↦ ?_⟩
    rw [← coe_nnDist, NNReal.coe_le_coe]
    apply (h x y).trans
    apply hu
    rw [← NNReal.coe_le_coe, coe_nnDist]
    exact hxy.trans R.le_coe_toNNReal

/-- A map is a coarse embedding iff it admits monotone controls, the lower tending to infinity. -/
theorem isCoarseEmbedding_iff_exists_monotone :
    IsCoarseEmbedding f ↔ ∃ l u : ℝ≥0 → ℝ≥0, Monotone l ∧ Monotone u ∧
      Tendsto l atTop atTop ∧ ∀ x y, l (nnDist x y) ≤ nnDist (f x) (f y) ∧
        nnDist (f x) (f y) ≤ u (nnDist x y) := by
  constructor
  · intro hf
    obtain ⟨u, hu, h⟩ := bornologous_iff_exists_monotone.mp hf.bornologous
    let A (r : ℝ≥0) := insert r {s : ℝ≥0 | ∃ x y, r ≤ nnDist x y ∧ nnDist (f x) (f y) = s}
    have hr (r) : r ∈ A r := Set.mem_insert _ _
    refine ⟨fun r ↦ sInf (A r), u, ?_, hu, ?_, fun x y ↦
      ⟨csInf_le (OrderBot.bddBelow _) (Or.inr ⟨x, y, le_rfl, rfl⟩), h x y⟩⟩
    · intro r t hrt
      apply le_csInf ⟨t, hr t⟩
      rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
      · exact (csInf_le (OrderBot.bddBelow _) (hr r)).trans hrt
      · exact csInf_le (OrderBot.bddBelow _) (Or.inr ⟨x, y, hrt.trans hxy, rfl⟩)
    · apply Filter.tendsto_atTop.mpr
      intro b
      obtain ⟨R, hR⟩ := hf.exists_dist_le b
      filter_upwards [eventually_ge_atTop b, eventually_gt_atTop R.toNNReal] with t ht hRt
      apply le_csInf ⟨t, hr t⟩
      rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
      · exact ht
      · by_contra! hlt
        apply (hRt.trans_le hxy).not_ge
        rw [← NNReal.coe_le_coe, coe_nnDist]
        rw [← NNReal.coe_lt_coe, coe_nnDist] at hlt
        exact (hR x y hlt.le).trans R.le_coe_toNNReal
  · rintro ⟨l, u, _, hu, hl, h⟩
    refine ⟨bornologous_iff_exists_monotone.mpr ⟨u, hu, fun x y ↦ (h x y).2⟩, fun S ↦ ?_⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hl.eventually (eventually_gt_atTop S.toNNReal))
    refine ⟨R, fun x y hxy ↦ ?_⟩
    rw [← coe_nnDist, NNReal.coe_le_coe]
    by_contra! hge
    apply (hR _ hge.le).not_ge
    apply (h x y).1.trans
    rw [← NNReal.coe_le_coe, coe_nnDist]
    exact hxy.trans S.le_coe_toNNReal

end Metric
