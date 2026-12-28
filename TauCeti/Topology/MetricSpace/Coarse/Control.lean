/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Embedding

/-!
# Control functions for coarse embeddings

A map between pseudometric spaces is bornologous if and only if a monotone function of the
source distance bounds the image distance from above. It is a coarse embedding if and only if
it also admits a monotone lower bound tending to infinity. Both characterizations apply to
bounded and empty spaces.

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
      exact NNReal.le_toNNReal_of_coe_le (hS x y (dist_le_coe.mpr h))
    refine ⟨fun r ↦ sSup (A r), ?_, fun x y ↦ le_csSup (hb _) ⟨x, y, le_rfl, rfl⟩⟩
    exact fun _ t h ↦ csSup_le_csSup' (hb t) fun _ ⟨x, y, hxy, e⟩ ↦ ⟨x, y, hxy.trans h, e⟩
  · rintro ⟨u, hu, h⟩ R
    refine ⟨u R.toNNReal, fun x y hxy ↦ ?_⟩
    exact dist_le_coe.mpr ((h x y).trans (hu (NNReal.le_toNNReal_of_coe_le hxy)))

/-- A map is a coarse embedding iff it admits monotone controls, the lower tending to infinity. -/
theorem isCoarseEmbedding_iff_exists_monotone :
    IsCoarseEmbedding f ↔ ∃ l u : ℝ≥0 → ℝ≥0, Monotone l ∧ Monotone u ∧
      Tendsto l atTop atTop ∧ ∀ x y, l (nnDist x y) ≤ nnDist (f x) (f y) ∧
        nnDist (f x) (f y) ≤ u (nnDist x y) := by
  constructor
  · intro hf
    obtain ⟨u, hu, h⟩ := bornologous_iff_exists_monotone.mp hf.bornologous
    -- The radius gives a finite fallback when no pair is that far apart.
    let A (r : ℝ≥0) := insert r {s : ℝ≥0 | ∃ x y, r ≤ nnDist x y ∧ nnDist (f x) (f y) = s}
    have hr (r) : r ∈ A r := Set.mem_insert _ _
    refine ⟨fun r ↦ sInf (A r), u, ?_, hu, ?_, fun x y ↦
      ⟨csInf_le' (Or.inr ⟨x, y, le_rfl, rfl⟩), h x y⟩⟩
    · intro r t hrt
      apply le_csInf ⟨t, hr t⟩
      rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
      · exact (csInf_le' (hr r)).trans hrt
      · exact csInf_le' (Or.inr ⟨x, y, hrt.trans hxy, rfl⟩)
    · apply Filter.tendsto_atTop.mpr
      intro b
      obtain ⟨R, hR⟩ := hf.exists_dist_le b
      filter_upwards [eventually_ge_atTop b, eventually_gt_atTop R.toNNReal] with t ht hRt
      apply le_csInf ⟨t, hr t⟩
      rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
      · exact ht
      · by_contra! hlt
        apply (hRt.trans_le hxy).not_ge
        exact NNReal.le_toNNReal_of_coe_le (hR x y (dist_le_coe.mpr hlt.le))
  · rintro ⟨l, u, _, hu, hl, h⟩
    refine ⟨bornologous_iff_exists_monotone.mpr ⟨u, hu, fun x y ↦ (h x y).2⟩, fun S ↦ ?_⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hl.eventually (eventually_gt_atTop S.toNNReal))
    refine ⟨R, fun x y hxy ↦ ?_⟩
    apply dist_le_coe.mpr
    by_contra! hge
    apply (hR _ hge.le).not_ge
    exact (h x y).1.trans (NNReal.le_toNNReal_of_coe_le hxy)

end Metric
