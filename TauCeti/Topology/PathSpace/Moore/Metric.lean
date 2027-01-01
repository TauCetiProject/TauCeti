/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Bounded.ToContinuousMap
public import TauCeti.Topology.PathSpace.Moore.Metrizable
public import TauCeti.Topology.PathSpace.Moore.Stop
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The stopped-path metric on Moore paths

For Moore paths `γ, δ` in a pseudometric space `X`, the **stopped-path distance** is the
difference of the lengths plus the uniform distance of the paths on all of `[0, ∞)`:

$$d(γ, δ) = |ℓ(γ) - ℓ(δ)| + \sup_{t ≥ 0} d(γ(t), δ(t)).$$

The supremum is finite because each path is stopped at its length, so its range is compact
(`TauCeti.MoorePath.isCompact_range`). We register this distance as the pseudometric space
structure on `TauCeti.MoorePath X` (`TauCeti.MoorePath.dist_eq`), with a metric space structure
when `X` is a metric space. Its topology is the existing topology of Moore paths, the subspace
topology of the length and the compact-open map on `[0, ∞)`: a family of Moore paths whose lengths
stay bounded is constant past a common time, so uniform convergence on that compact interval
suffices (`TauCeti.MoorePath.continuous_toBoundedContinuousFunction`).

For a Hausdorff target the stopping condition cuts out a closed subspace of the product of the
length and the compact-open path
(`TauCeti.MoorePath.isClosedEmbedding_length_toContinuousMap`), and the same holds with bounded
continuous functions and the uniform topology
(`TauCeti.MoorePath.isClosedEmbedding_length_toBoundedContinuousFunction`). Stopping a
trajectory at its prescribed length gives a continuous left inverse to the embedding, so the
stopped-path pseudometric is complete whenever `X` is complete, even without separation.
Moore paths in a completely metrizable space are completely metrizable, and Moore paths in a
Polish space form a Polish space. This is the state space of path-valued processes such as the
Brownian snake, where a path of variable length is erased and regrown along a lifetime process.

## Main declarations

* `TauCeti.MoorePath.toBoundedContinuousFunction`: a Moore path as a bounded continuous function.
* `TauCeti.MoorePath.dist_eq`: the stopped-path distance.
* `TauCeti.MoorePath.isClosedEmbedding_length_toBoundedContinuousFunction`: for Hausdorff
  targets the stopped paths form a closed subspace of `[0, ∞) × (ℝ≥0 →ᵇ X)`.
* `TauCeti.MoorePath.tendsto_iff_iSup_tendsto_zero`: uniform convergence of continuous families
  on a compact parameter space.
* `TauCeti.MoorePath.instCompleteSpace`, `TauCeti.MoorePath.instPolishSpace`: completeness and
  Polishness.

## References

* J.-F. Le Gall, *Spatial Branching Processes, Random Snakes and Partial Differential
  Equations*, Lectures in Mathematics ETH Zürich, Birkhäuser, 1999, §IV.4.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped NNReal BoundedContinuousFunction

namespace TauCeti

namespace MoorePath

variable {X : Type*}

/-! ### The stopped-path distance -/

section PseudoMetric

variable [PseudoMetricSpace X]

/-- A Moore path in a pseudometric space, as a bounded continuous function on `[0, ∞)`. It is
bounded because its range is compact. -/
def toBoundedContinuousFunction (γ : MoorePath X) : ℝ≥0 →ᵇ X :=
  .mkOfBound γ.toContinuousMap _
    (Metric.isBounded_range_iff.1 γ.isCompact_range.isBounded).choose_spec

@[simp]
theorem coe_toBoundedContinuousFunction (γ : MoorePath X) : ⇑γ.toBoundedContinuousFunction = ⇑γ :=
  (rfl)

theorem toBoundedContinuousFunction_apply (γ : MoorePath X) (t : ℝ≥0) :
    γ.toBoundedContinuousFunction t = γ t :=
  (rfl)

@[simp]
theorem toContinuousMap_toBoundedContinuousFunction (γ : MoorePath X) :
    γ.toBoundedContinuousFunction.toContinuousMap = γ.toContinuousMap :=
  (rfl)

/-- A Moore path, as a bounded continuous function, depends continuously on the Moore path for
the uniform topology on `[0, ∞)`: near a given path all lengths are bounded by a common time, past
which all the paths are constant. -/
@[fun_prop]
theorem continuous_toBoundedContinuousFunction :
    Continuous (toBoundedContinuousFunction : MoorePath X → ℝ≥0 →ᵇ X) := by
  refine Metric.continuous_iff'.2 fun γ ε hε ↦ ?_
  have hU : ∀ᶠ δ in 𝓝 γ, ∀ t ∈ Icc 0 (γ.length + 1), dist (γ t) (δ t) < ε / 2 :=
    Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (continuous_toContinuousMap.tendsto γ) _ isCompact_Icc) _ (half_pos hε)
  have hL : ∀ᶠ δ in 𝓝 γ, δ.length < γ.length + 1 :=
    continuous_length.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [hU, hL] with δ hδ hδL
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t ↦ ?_)
    (half_lt_self hε)
  rw [toBoundedContinuousFunction_apply, toBoundedContinuousFunction_apply,
    ← δ.apply_min_of_length_le hδL.le, ← γ.apply_min_of_length_le (le_add_of_nonneg_right
      zero_le_one), dist_comm]
  exact (hδ _ ⟨zero_le, min_le_right _ _⟩).le

/-- Forgetting boundedness, from the uniform to the compact-open topology, is continuous on pairs
of a length and a path. -/
private theorem continuous_prodMap_toContinuousMap :
    Continuous fun p : ℝ≥0 × (ℝ≥0 →ᵇ X) ↦ (p.1, p.2.toContinuousMap) :=
  continuous_fst.prodMk (BoundedContinuousFunction.continuous_toContinuousMap.comp continuous_snd)

/-- Forgetting boundedness is injective on pairs of a length and a path. -/
private theorem injective_prodMap_toContinuousMap :
    Function.Injective fun p : ℝ≥0 × (ℝ≥0 →ᵇ X) ↦ (p.1, p.2.toContinuousMap) :=
  Function.injective_id.prodMap BoundedContinuousFunction.toContinuousMap_injective

/-- The compact-open path of a Moore path factors through its bounded continuous path. -/
private theorem comp_length_toBoundedContinuousFunction :
    ((fun p : ℝ≥0 × (ℝ≥0 →ᵇ X) ↦ (p.1, p.2.toContinuousMap)) ∘
      fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction)) =
      fun γ ↦ (γ.length, γ.toContinuousMap) := by
  ext γ <;> simp

/-- The length and the bounded continuous path induce the topology of Moore paths. -/
theorem isEmbedding_length_toBoundedContinuousFunction :
    IsEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction) := by
  refine .of_comp (continuous_length.prodMk continuous_toBoundedContinuousFunction)
    continuous_prodMap_toContinuousMap ?_
  rw [comp_length_toBoundedContinuousFunction]
  exact isEmbedding_length_toContinuousMap

/-- The stopped-path pseudometric on Moore paths: the difference of the lengths plus the uniform
distance on `[0, ∞)` (`TauCeti.MoorePath.dist_eq`). Its topology is the existing topology of Moore
paths. -/
instance : PseudoMetricSpace (MoorePath X) :=
  ((WithLp.homeomorphProd 1 ℝ≥0 (ℝ≥0 →ᵇ X)).symm.isInducing.comp
    isEmbedding_length_toBoundedContinuousFunction.isInducing).comapPseudoMetricSpace

/-- The stopped-path distance is induced by the `L¹` product of the length and the bounded
continuous path. -/
private theorem isometry_toLp :
    Isometry fun γ : MoorePath X ↦ WithLp.toLp 1 (γ.length, γ.toBoundedContinuousFunction) :=
  -- The distance on Moore paths is, by construction, the distance of these images.
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The two contributions to the stopped-path distance are the distance of the lengths
and the uniform distance of the trajectories. -/
theorem dist_eq_add_dist (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length +
      dist γ.toBoundedContinuousFunction δ.toBoundedContinuousFunction := by
  rw [← isometry_toLp.dist_eq, WithLp.prod_dist_eq_add (by simp)]
  simp

/-- The **stopped-path distance**: the difference of the lengths plus the uniform distance of the
paths on `[0, ∞)`. -/
theorem dist_eq (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length + ⨆ t, dist (γ t) (δ t) := by
  simp only [dist_eq_add_dist, BoundedContinuousFunction.dist_eq_iSup,
    toBoundedContinuousFunction_apply]

/-- A bound on the stopped-path distance is equivalent to a simultaneous bound at
each spatial time, including the difference in lengths. -/
theorem dist_le_iff {γ δ : MoorePath X} {r : ℝ} :
    dist γ δ ≤ r ↔ ∀ t, dist γ.length δ.length + dist (γ t) (δ t) ≤ r := by
  rw [dist_eq_add_dist, ← le_sub_iff_add_le', BoundedContinuousFunction.dist_le_iff_of_nonempty]
  simp only [toBoundedContinuousFunction_apply, ← le_sub_iff_add_le']

/-- The lengths of two Moore paths differ by at most their distance. -/
theorem dist_length_le_dist (γ δ : MoorePath X) : dist γ.length δ.length ≤ dist γ δ := by
  simp [dist_eq_add_dist]

/-- At each time, two Moore paths differ by at most their distance. -/
theorem dist_apply_le_dist (γ δ : MoorePath X) (t : ℝ≥0) : dist (γ t) (δ t) ≤ dist γ δ := by
  rw [dist_eq_add_dist]
  simpa using (BoundedContinuousFunction.dist_coe_le_dist (f := γ.toBoundedContinuousFunction)
    (g := δ.toBoundedContinuousFunction) t).trans
    (le_add_of_nonneg_left dist_nonneg)

/-- Constant paths at the same point are at the distance of their lengths. -/
@[simp]
theorem dist_constOfLength (x : X) (L L' : ℝ≥0) :
    dist (constOfLength x L) (constOfLength x L') = dist L L' := by
  simp [dist_eq]

/-- The stopped-path pseudometric on Moore paths is complete whenever the target
pseudometric space is complete. -/
instance [CompleteSpace X] : CompleteSpace (MoorePath X) := by
  refine CompleteSpace.of_comp_eq_id
    (fun p : WithLp 1 (ℝ≥0 × (ℝ≥0 →ᵇ X)) ↦ p.snd.toContinuousMap.toMoorePath p.fst)
    _ ?_ ?_ isometry_toLp.uniformContinuous
  · funext γ
    simp
  · exact Continuous.continuousMap_toMoorePath
      (BoundedContinuousFunction.continuous_toContinuousMap.comp (WithLp.continuous_snd ..))
      (WithLp.continuous_fst ..)

/-- For compact `K`, a family in `C(K, MoorePath X)` converges along a filter precisely when
the supremum over `K` of the stopped-path distances to the limit tends to zero. -/
theorem tendsto_iff_iSup_tendsto_zero {K ι : Type*} [TopologicalSpace K] [CompactSpace K]
    {l : Filter ι} {W : ι → C(K, MoorePath X)} {w : C(K, MoorePath X)} :
    Tendsto W l (𝓝 w) ↔ Tendsto (fun i ↦ ⨆ s : K,
      (dist (W i s).length (w s).length + ⨆ t : ℝ≥0, dist (W i s t) (w s t))) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [ContinuousMap.dist_eq_iSup, dist_eq]

/-- The pairs representing Moore paths in the uniform coordinates are exactly those
whose trajectory is constant after the prescribed length. -/
theorem range_length_toBoundedContinuousFunction :
    range (fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction)) =
      {p : ℝ≥0 × (ℝ≥0 →ᵇ X) | ∀ t, p.2 t = p.2 (min t p.1)} := by
  rw [← injective_prodMap_toContinuousMap.preimage_image (range _), ← range_comp,
    comp_length_toBoundedContinuousFunction, range_length_toContinuousMap]
  rfl

/-- For Hausdorff targets the length and the bounded trajectory give a closed embedding
into the product with the uniform topology on trajectories. -/
theorem isClosedEmbedding_length_toBoundedContinuousFunction [T2Space X] :
    IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction) := by
  refine ⟨isEmbedding_length_toBoundedContinuousFunction, ?_⟩
  rw [range_length_toBoundedContinuousFunction]
  simpa only [range_length_toContinuousMap, preimage_ofPred_eq,
    BoundedContinuousFunction.coe_toContinuousMap] using
    isClosedEmbedding_length_toContinuousMap.isClosed_range.preimage
      (continuous_prodMap_toContinuousMap (X := X))

end PseudoMetric

section Metric

variable [MetricSpace X]

/-- The stopped-path metric on Moore paths in a metric space. -/
instance : MetricSpace (MoorePath X) :=
  .ofT0PseudoMetricSpace _

end Metric

/-- Moore paths in a completely metrizable space form a completely metrizable space. -/
instance [TopologicalSpace X] [IsCompletelyMetrizableSpace X] :
    IsCompletelyMetrizableSpace (MoorePath X) := by
  let := upgradeIsCompletelyMetrizable X
  infer_instance

/-- Moore paths in a Polish space form a Polish space. -/
instance [TopologicalSpace X] [PolishSpace X] : PolishSpace (MoorePath X) where

end MoorePath

end TauCeti
