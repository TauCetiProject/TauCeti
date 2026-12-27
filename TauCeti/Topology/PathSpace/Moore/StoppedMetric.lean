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

We give `TauCeti.MoorePath` this metric over any metric space, retaining its original
topology. Near any given path the lifetimes are bounded, so uniform convergence on a
single compact interval controls the entire half-line. Recording the lifetime and
the bounded continuous function gives a closed embedding, hence completeness for
complete targets. Polishness follows separately from the compact-open embedding.

## References

* J.-F. Le Gall, *Spatial Branching Processes, Random Snakes and Partial Differential
  Equations* (1999), Chapter IV, §4, pp. 55–57.
-/

public noncomputable section

open Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace ContinuousMap

open TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Stop a continuous trajectory at time `L`, retaining `L` as its length even if the
trajectory has already become constant. -/
def toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) : MoorePath X where
  toFun t := f (min t L)
  continuous_toFun := by fun_prop
  length := L
  apply_of_length_le' t ht := by simp [min_eq_right ht]

@[simp]
theorem toMoorePath_apply (f : C(ℝ≥0, X)) (L t : ℝ≥0) :
    f.toMoorePath L t = f (min t L) := (rfl)

@[simp]
theorem length_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).length = L := (rfl)

@[simp]
theorem source_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).source = f 0 := by
  simp [MoorePath.source_def]

@[simp]
theorem target_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).target = f L := by
  simp [MoorePath.target_def]

/-- Stopping is jointly continuous in the trajectory and the stopping time. -/
@[fun_prop]
theorem _root_.Continuous.continuousMap_toMoorePath {Y : Type*} [TopologicalSpace Y]
    {f : Y → C(ℝ≥0, X)} {L : Y → ℝ≥0} (hf : Continuous f) (hL : Continuous L) :
    Continuous fun y ↦ (f y).toMoorePath (L y) := by
  rw [MoorePath.continuous_iff]
  simp only [length_toMoorePath, toMoorePath_apply]
  exact ⟨hL, by fun_prop⟩

end ContinuousMap

namespace TauCeti.MoorePath

section Topology

variable {X : Type*} [TopologicalSpace X]

@[simp]
theorem toMoorePath_toContinuousMap (γ : MoorePath X) :
    γ.toContinuousMap.toMoorePath γ.length = γ :=
  ext (by simp) fun t ↦ (ContinuousMap.toMoorePath_apply ..).trans (γ.apply_min_length t)

/-- The stopping rule cuts out a closed subspace in the compact-open model. -/
theorem isClosedEmbedding_length_toContinuousMap [T2Space X] :
    IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun p : ℝ≥0 × C(ℝ≥0, X) ↦ p.2.toMoorePath p.1)
    toMoorePath_toContinuousMap (by fun_prop) isEmbedding_length_toContinuousMap.continuous

/-- The space of stopped paths in a Polish space is Polish. -/
instance [PolishSpace X] : PolishSpace (MoorePath X) :=
  isClosedEmbedding_length_toContinuousMap.polishSpace

/-- The measurable structure for laws of stopped paths. -/
instance : MeasurableSpace (MoorePath X) := borel _

instance : BorelSpace (MoorePath X) := ⟨rfl⟩

/-- A stopped path has compact range even though its domain is unbounded. -/
theorem isCompact_range (γ : MoorePath X) : IsCompact (Set.range γ) := by
  have h : Set.range γ = γ '' Set.Icc 0 γ.length := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨zero_le, min_le_right t γ.length⟩, γ.apply_min_length t⟩
  rw [h]
  exact isCompact_Icc.image γ.continuous

end Topology

section Bounded

variable {X : Type*} [PseudoMetricSpace X]

/-- The constant extension of a Moore path, viewed as a bounded continuous function
with the uniform distance. -/
def toBoundedContinuousFunction (γ : MoorePath X) : ℝ≥0 →ᵇ X :=
  ⟨γ.toContinuousMap, Metric.isBounded_range_iff.mp γ.isCompact_range.isBounded⟩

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

end Bounded

variable {X : Type*} [MetricSpace X]

/-- The length and uniform path coordinates give a closed embedding into their
sum metric product. This product is complete when `X` is complete. -/
theorem isClosedEmbedding_length_toBoundedContinuousFunction :
    IsClosedEmbedding fun γ : MoorePath X ↦
      WithLp.toLp 1 (γ.length, γ.toBoundedContinuousFunction) := by
  refine (WithLp.homeomorphProd 1 ℝ≥0 (ℝ≥0 →ᵇ X)).symm.isClosedEmbedding.comp
    (f := fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction)) ?_
  let stop := fun p : ℝ≥0 × (ℝ≥0 →ᵇ X) ↦ p.2.toContinuousMap.toMoorePath p.1
  have hstop : Continuous stop := by
    refine Continuous.continuousMap_toMoorePath ?_ continuous_fst
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_snd.comp continuous_fst).eval continuous_snd)
  refine Function.LeftInverse.isClosedEmbedding (f := stop) ?_ hstop (by fun_prop)
  intro γ
  simp [stop]

/-- The stopped-path metric is the sum of the distances in the length and uniform
path coordinates. Its topology is the original Moore path topology. -/
instance : MetricSpace (MoorePath X) :=
  isClosedEmbedding_length_toBoundedContinuousFunction.isEmbedding.comapMetricSpace _

/-- Decompose the metric into its two coordinates. -/
theorem dist_eq_add_dist (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length +
      dist γ.toBoundedContinuousFunction δ.toBoundedContinuousFunction := by
  rw [← isClosedEmbedding_length_toBoundedContinuousFunction.isEmbedding.to_isometry.dist_eq,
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

/-- Constant paths retain the full distance between their lengths. -/
@[simp]
theorem dist_constOfLength_constOfLength (x y : X) (L M : ℝ≥0) :
    dist (constOfLength x L) (constOfLength y M) = dist L M + dist x y := by
  simp [dist_eq]

/-- The stopped-path metric is complete for every complete spatial metric. -/
instance [CompleteSpace X] : CompleteSpace (MoorePath X) := by
  have h := isClosedEmbedding_length_toBoundedContinuousFunction (X := X)
  rw [completeSpace_iff_isComplete_range h.isEmbedding.to_isometry.isUniformInducing]
  exact h.isClosed_range.isComplete

/-- On a compact exploration interval, convergence of histories is uniform in
exploration time for the stopped-path distance. -/
theorem tendsto_iff_uniform_dist {K ι : Type*} [TopologicalSpace K] [CompactSpace K]
    {l : Filter ι} {W : ι → C(K, MoorePath X)} {w : C(K, MoorePath X)} :
    Tendsto W l (𝓝 w) ↔ Tendsto (fun i ↦ ⨆ s : K,
      (dist (W i s).length (w s).length + ⨆ t : ℝ≥0, dist (W i s t) (w s t))) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [ContinuousMap.dist_eq_iSup, dist_eq]

end TauCeti.MoorePath
