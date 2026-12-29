/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic

/-!
# Upper bounds for the Hausdorff measure of graph-directed sets

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system with finitely many edges and `K` an
attractor of `G`. The maps are arbitrary contractions with Lipschitz bounds `G.ratio e`. Suppose
that the vertices carry positive weights `h v` such that, for a real number `s`,

`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex `v`.

Then every set `K v` has finite `s`-dimensional Hausdorff measure, at most `h v` times the largest
of the numbers `(diam (K w)) ^ s / h w` (`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_le`), and
Hausdorff dimension at most `s` (`TauCeti.GraphIFS.IsAttractor.dimH_le`).

The hypothesis says that `h` is a positive vector with `A h ≤ h` for the matrix `A` whose `(v, w)`
entry is the sum of `G.ratio e ^ s` over the edges `e` from `v` to `w`. If the graph is strongly
connected and `A` has spectral radius `1`, the Perron–Frobenius theorem provides such a vector, with
equality; this is the case treated by Mauldin and Williams. The graph need not be strongly connected
here. For one vertex and `h = 1` the hypothesis is `∑ e, G.ratio e ^ s ≤ 1`.

The proof covers `K v` by the images of the sets `K w` under the composites along the walks of
length `n` from `v`. The weights bound the sum of the `s`-th powers of the diameters independently
of `n`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, (69)–(71).
-/

public section

open Filter Function Metric MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [DecidableEq V] [Fintype ι] [MetricSpace X] {G : GraphIFS V ι X} {s : ℝ}
  {h : V → ℝ≥0}

/-- If positive weights `h` on the vertices satisfy
`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex `v`, and every vertex is
the source of an edge, then `s` is nonnegative. -/
theorem nonneg_of_sum_ratio_rpow_mul_le [Nonempty V] (hsrc : Surjective G.src)
    (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) : 0 ≤ s := by
  -- Consider an edge leaving a vertex of least weight.
  have := Finite.of_surjective G.src hsrc
  obtain ⟨v, hv⟩ := Finite.exists_min h
  obtain ⟨e, rfl⟩ := hsrc v
  have hle : G.ratio e ^ s * h (G.tgt e) ≤ h (G.tgt e) :=
    (Finset.single_le_sum (f := fun e ↦ G.ratio e ^ s * h (G.tgt e)) (fun _ _ ↦ zero_le)
      (by simp)).trans ((hs _).trans (hv _))
  by_contra! hneg
  exact hle.not_gt (lt_mul_of_one_lt_left (hpos _)
    (NNReal.one_lt_rpow_of_pos_of_lt_one_of_neg (G.ratio_pos e) (G.ratio_lt_one e) hneg))

namespace IsAttractor

variable {K : V → Set X}

/-- For every `n`, the set of a vertex `v` has a finite cover by sets of diameter at most
`G.maxRatio ^ n * D` whose sum of `s`-th powers of diameters is at most `C * h v`, where `C` and
`D` do not depend on `n`. -/
private theorem exists_finset_cover (hK : G.IsAttractor K) (hs₀ : 0 ≤ s) {C D : ℝ≥0∞}
    (hC : ∀ w, ediam (K w) ^ s ≤ C * h w) (hD : ∀ w, ediam (K w) ≤ D)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) (n : ℕ) (v : V) :
    ∃ S : Finset (Set X), K v ⊆ ⋃ t ∈ S, t ∧ (∀ t ∈ S, ediam t ≤ G.maxRatio ^ n * D) ∧
      ∑ t ∈ S, ediam t ^ s ≤ C * h v := by
  classical
  induction n generalizing v with
  | zero => exact ⟨{K v}, by simp, by simpa using hD v, by simpa using hC v⟩
  | succ n ih =>
    choose S hKS hSD hSC using ih
    refine ⟨((G.outEdges v).sigma fun e ↦ S (G.tgt e)).image fun p ↦ G p.1 '' p.2,
      fun x hx ↦ ?_, ?_, ?_⟩
    · obtain ⟨e, rfl, y, hy, rfl⟩ := hK.mem_iff.1 hx
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hKS _ hy)
      exact mem_iUnion₂.2 ⟨G e '' t, Finset.mem_image.2
        ⟨⟨e, t⟩, Finset.mem_sigma.2 ⟨by simp, ht⟩, rfl⟩, mem_image_of_mem _ hyt⟩
    · simp only [Finset.forall_mem_image, Finset.mem_sigma]
      rintro ⟨e, t⟩ ⟨-, ht⟩
      calc ediam (G e '' t) ≤ G.ratio e * ediam t := (G.lipschitz e).ediam_image_le t
        _ ≤ G.maxRatio * (G.maxRatio ^ n * D) := by
          gcongr
          · exact G.ratio_le_maxRatio e
          · exact hSD _ t ht
        _ = G.maxRatio ^ (n + 1) * D := by ring
    · calc ∑ t ∈ ((G.outEdges v).sigma fun e ↦ S (G.tgt e)).image fun p ↦ G p.1 '' p.2, ediam t ^ s
          ≤ ∑ e ∈ G.outEdges v, ∑ t ∈ S (G.tgt e), ediam (G e '' t) ^ s :=
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le).trans_eq (Finset.sum_sigma _ _ _)
        _ ≤ ∑ e ∈ G.outEdges v, ∑ t ∈ S (G.tgt e), (G.ratio e : ℝ≥0∞) ^ s * ediam t ^ s := by
            gcongr with e _ t _
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hs₀]
            exact ENNReal.rpow_le_rpow ((G.lipschitz e).ediam_image_le t) hs₀
        _ ≤ ∑ e ∈ G.outEdges v, (G.ratio e : ℝ≥0∞) ^ s * (C * h (G.tgt e)) := by
            simp_rw [← Finset.mul_sum]
            gcongr with e
            exact hSC _
        _ = C * ((∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) : ℝ≥0) : ℝ≥0∞) := by
            simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul,
              ENNReal.coe_rpow_of_nonneg _ hs₀, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by ring
        _ ≤ C * h v := by
            gcongr
            exact hs v

section HausdorffMeasure

variable [MeasurableSpace X] [BorelSpace X]

/-- **Upper bound for the Hausdorff measure of graph-directed sets.** Let `K` be an attractor of a
graph-directed system with finitely many edges and let positive weights `h` on the vertices satisfy
`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex `v`. Then `μH[s] (K v)` is
at most `h v` times the largest of the numbers `(diam (K w)) ^ s / h w` (Mauldin and Williams 1988,
(69)–(71), for similarities and a strongly connected graph). -/
theorem hausdorffMeasure_le (hK : G.IsAttractor K) (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) (v : V) :
    μH[s] (K v) ≤ (⨆ w, ediam (K w) ^ s / h w) * h v := by
  have : Nonempty V := ⟨v⟩
  have := Finite.of_surjective G.src hK.surjective_src
  have hs₀ : 0 ≤ s := nonneg_of_sum_ratio_rpow_mul_le hK.surjective_src hpos hs
  have hC (w : V) : ediam (K w) ^ s ≤ (⨆ w, ediam (K w) ^ s / h w) * h w :=
    (ENNReal.div_le_iff (ENNReal.coe_ne_zero.2 (hpos w).ne') ENNReal.coe_ne_top).1
      (le_iSup (fun w ↦ ediam (K w) ^ s / h w) w)
  obtain ⟨w, hw⟩ := Finite.exists_max fun w ↦ ediam (K w)
  choose S hKS hSD hSC using fun n ↦ hK.exists_finset_cover hs₀ hC hw hs n v
  have hlim : Tendsto (fun n : ℕ ↦ (G.maxRatio : ℝ≥0∞) ^ n * ediam (K w)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.coe_lt_one_iff.2 G.maxRatio_lt_one))
      (Or.inr (hK.isCompact w).isBounded.ediam_ne_top)
  refine (Measure.hausdorffMeasure_le_liminf_sum s (K v) _ hlim (fun n (t : S n) ↦ (t : Set X))
    (.of_forall fun n t ↦ hSD n t t.property) (.of_forall fun n ↦ ?_)).trans ?_
  · simpa [iUnion_subtype] using hKS n
  · refine (liminf_le_liminf (.of_forall fun n ↦ ?_)).trans_eq (liminf_const _)
    rw [Finset.sum_coe_sort (S n) fun t ↦ ediam t ^ s]
    exact hSC n

/-- Let `K` be an attractor of a graph-directed system with finitely many edges. If positive weights
`h` on the vertices satisfy `∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex
`v`, then every set `K v` has finite `s`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_lt_top (hK : G.IsAttractor K) (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) (v : V) :
    μH[s] (K v) < ∞ := by
  have : Nonempty V := ⟨v⟩
  have := Finite.of_surjective G.src hK.surjective_src
  have hs₀ : 0 ≤ s := nonneg_of_sum_ratio_rpow_mul_le hK.surjective_src hpos hs
  refine (hK.hausdorffMeasure_le hpos hs v).trans_lt (ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top)
  obtain ⟨w, hw⟩ := exists_eq_ciSup_of_finite (f := fun w ↦ ediam (K w) ^ s / h w)
  rw [← hw]
  exact ENNReal.div_lt_top (ENNReal.rpow_ne_top_of_nonneg hs₀
    (hK.isCompact w).isBounded.ediam_ne_top) (ENNReal.coe_ne_zero.2 (hpos w).ne')

end HausdorffMeasure

/-- Let `K` be an attractor of a graph-directed system with finitely many edges. If positive weights
`h` on the vertices satisfy `∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex
`v`, then every set `K v` has Hausdorff dimension at most `s`. -/
theorem dimH_le (hK : G.IsAttractor K) (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) (v : V) :
    dimH (K v) ≤ ENNReal.ofReal s := by
  borelize X
  have : Nonempty V := ⟨v⟩
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [Real.coe_toNNReal s (nonneg_of_sum_ratio_rpow_mul_le hK.surjective_src hpos hs)]
  exact (hK.hausdorffMeasure_lt_top hpos hs v).ne

end IsAttractor

end TauCeti.GraphIFS
