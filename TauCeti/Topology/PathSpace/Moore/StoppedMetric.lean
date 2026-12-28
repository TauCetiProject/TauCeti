/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore
public import TauCeti.Topology.ContinuousMap.Polish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The stopped-path metric on Moore paths

The state of a Brownian snake records both the lifetime of a path and all its spatial
values. The distance between two states is the difference in lifetimes in absolute value
plus the uniform distance between the constantly extended paths. In particular the
lifetime distinguishes constant paths with the same spatial value.

We give `TauCeti.MoorePath` the corresponding pseudometric over any pseudometric space,
retaining its original topology. Near any given path the lifetimes are bounded, so
uniform convergence on a single compact interval controls the entire half-line.
Recording the lifetime and the bounded continuous function gives an embedding with a
continuous left inverse, hence completeness for complete targets. The embedding is closed
for Hausdorff targets.
Polishness follows separately from the compact-open embedding.

## References

* J.-F. Le Gall, *Spatial Branching Processes, Random Snakes and Partial Differential
  Equations* (1999), Chapter IV, §4, pp. 55–57.
-/

public noncomputable section

open Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace TauCeti.MoorePath

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- The space of stopped paths in a Polish space is Polish. -/
instance [PolishSpace X] : PolishSpace (MoorePath X) :=
  isClosedEmbedding_length_toContinuousMap.polishSpace

/-- The measurable structure for laws of stopped paths. -/
instance : MeasurableSpace (MoorePath X) := borel _

instance : BorelSpace (MoorePath X) := ⟨rfl⟩

end Topology

section Bounded

variable {X : Type*} [PseudoMetricSpace X]

/-- The constant extension of a Moore path, viewed as a bounded continuous function
with the uniform distance. -/
def toBoundedContinuousFunction (γ : MoorePath X) : ℝ≥0 →ᵇ X :=
  BoundedContinuousFunction.mkOfBound γ.toContinuousMap (Metric.diam (Set.range γ)) fun s t ↦
    Metric.dist_le_diam_of_mem γ.isCompact_range.isBounded (Set.mem_range_self s)
      (Set.mem_range_self t)

@[simp]
theorem toBoundedContinuousFunction_apply (γ : MoorePath X) (t : ℝ≥0) :
    γ.toBoundedContinuousFunction t = γ t := (rfl)

@[simp]
theorem toContinuousMap_toBoundedContinuousFunction (γ : MoorePath X) :
    γ.toBoundedContinuousFunction.toContinuousMap = γ.toContinuousMap := (rfl)

/-- Compact-open convergence together with convergence of the lengths gives uniform
convergence on the whole half-line. -/
@[fun_prop]
theorem continuous_toBoundedContinuousFunction :
    Continuous (toBoundedContinuousFunction : MoorePath X → ℝ≥0 →ᵇ X) := by
  refine continuous_iff_continuousAt.mpr fun γ ↦ ?_
  obtain ⟨L, hL⟩ := exists_gt γ.length
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (continuous_toContinuousMap.tendsto γ) (Set.Icc 0 L) isCompact_Icc
  refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr fun V hV ↦ ?_
  filter_upwards [h V hV, continuous_length.continuousAt.eventually (gt_mem_nhds hL)]
    with δ hδ hd
  intro t
  simp only [toBoundedContinuousFunction_apply]
  rcases le_total t L with ht | ht
  · exact hδ t ⟨zero_le, ht⟩
  · rw [γ.apply_of_length_le (hL.le.trans ht), δ.apply_of_length_le (hd.le.trans ht)]
    simpa only [γ.apply_of_length_le hL.le, δ.apply_of_length_le hd.le] using hδ L ⟨zero_le, le_rfl⟩

private theorem continuous_stop :
    Continuous fun p : WithLp 1 (ℝ≥0 × (ℝ≥0 →ᵇ X)) ↦ p.snd.toContinuousMap.toMoorePath p.fst := by
  refine Continuous.continuousMap_toMoorePath ?_ (WithLp.continuous_fst ..)
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (((WithLp.continuous_snd ..).comp continuous_fst).eval continuous_snd)

private theorem leftInverse_stop :
    Function.LeftInverse
      (fun p : WithLp 1 (ℝ≥0 × (ℝ≥0 →ᵇ X)) ↦ p.snd.toContinuousMap.toMoorePath p.fst)
      (fun γ : MoorePath X ↦ WithLp.toLp 1 (γ.length, γ.toBoundedContinuousFunction)) := by
  intro γ
  simp

/-- The length and uniform path coordinates embed Moore paths into their sum metric product. -/
theorem isEmbedding_length_toBoundedContinuousFunction :
    IsEmbedding fun γ : MoorePath X ↦
      WithLp.toLp 1 (γ.length, γ.toBoundedContinuousFunction) :=
  leftInverse_stop.isEmbedding continuous_stop (by fun_prop)

/-- For a Hausdorff target the image of the length and uniform path coordinates is closed. -/
theorem isClosedEmbedding_length_toBoundedContinuousFunction [T2Space X] :
    IsClosedEmbedding fun γ : MoorePath X ↦
      WithLp.toLp 1 (γ.length, γ.toBoundedContinuousFunction) := by
  let := MetricSpace.ofT0PseudoMetricSpace X
  exact leftInverse_stop.isClosedEmbedding continuous_stop
    isEmbedding_length_toBoundedContinuousFunction.continuous

/-- The stopped-path pseudometric is the sum of the distances in the length and uniform
path coordinates. Its topology is the original Moore path topology. -/
instance : PseudoMetricSpace (MoorePath X) :=
  isEmbedding_length_toBoundedContinuousFunction.comapPseudoMetricSpace

/-- Decompose the metric into its two coordinates. -/
theorem dist_eq_add_dist (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length +
      dist γ.toBoundedContinuousFunction δ.toBoundedContinuousFunction := by
  rw [← isEmbedding_length_toBoundedContinuousFunction.to_isometry.dist_eq,
    WithLp.prod_dist_eq_add (by simp)]
  simp

/-- Distance in the stopped-path metric, with the spatial supremum taken after
constant extension. -/
theorem dist_eq (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length + ⨆ t : ℝ≥0, dist (γ t) (δ t) := by
  simp only [dist_eq_add_dist, BoundedContinuousFunction.dist_eq_iSup,
    toBoundedContinuousFunction_apply]

/-- A bound on the stopped-path distance is equivalent to a simultaneous bound at
each spatial time, including the difference in lengths. -/
theorem dist_le_iff {γ δ : MoorePath X} {r : ℝ} :
    dist γ δ ≤ r ↔ ∀ t, dist γ.length δ.length + dist (γ t) (δ t) ≤ r := by
  rw [dist_eq_add_dist, ← le_sub_iff_add_le', BoundedContinuousFunction.dist_le_iff_of_nonempty]
  simp only [toBoundedContinuousFunction_apply, ← le_sub_iff_add_le']

/-- Stopping the limit in the complete product gives a limit in the stopped-path space. -/
instance [CompleteSpace X] : CompleteSpace (MoorePath X) :=
  CompleteSpace.of_comp_eq_id _ _ leftInverse_stop.comp_eq_id continuous_stop
    isEmbedding_length_toBoundedContinuousFunction.to_isometry.uniformContinuous

/-- On a compact space `K`, convergence in `C(K, MoorePath X)` is equivalent to uniform
convergence in the stopped-path distance. -/
theorem tendsto_iff_uniform_dist {K ι : Type*} [TopologicalSpace K] [CompactSpace K]
    {l : Filter ι} {W : ι → C(K, MoorePath X)} {w : C(K, MoorePath X)} :
    Tendsto W l (𝓝 w) ↔ Tendsto (fun i ↦ ⨆ s : K,
      (dist (W i s).length (w s).length + ⨆ t : ℝ≥0, dist (W i s t) (w s t))) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [ContinuousMap.dist_eq_iSup, dist_eq]

end Bounded

/-- For metric targets the stopped-path distance separates Moore paths. -/
instance {X : Type*} [MetricSpace X] : MetricSpace (MoorePath X) :=
  isEmbedding_length_toBoundedContinuousFunction.comapMetricSpace _

end TauCeti.MoorePath
