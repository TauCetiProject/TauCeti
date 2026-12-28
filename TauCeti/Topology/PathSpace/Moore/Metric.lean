/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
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
length and the path (`TauCeti.MoorePath.isClosedEmbedding_length_toContinuousMap`), and the same
holds with bounded continuous functions and the uniform topology. Consequently the stopped-path
metric is complete when `X` is complete, Moore paths in a completely metrizable space are
completely metrizable, and Moore paths in a Polish space form a Polish space. This is the state
space of path-valued processes such as the Brownian snake, where a path of variable length is
erased and regrown along a lifetime process.

## Main declarations

* `TauCeti.MoorePath.toBoundedContinuousFunction`: a Moore path as a bounded continuous function.
* `TauCeti.MoorePath.dist_eq`: the stopped-path distance.
* `TauCeti.MoorePath.isClosedEmbedding_length_toContinuousMap`: the stopped paths form a closed
  subspace of `[0, ∞) × C([0, ∞), X)`.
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

section Topological

variable [TopologicalSpace X]

/-- The range of a Moore path is the image of the compact interval up to its length. -/
theorem image_Icc_length (γ : MoorePath X) : γ '' Icc 0 γ.length = range γ :=
  (image_subset_range _ _).antisymm <| range_subset_iff.2 fun t ↦
    ⟨min t γ.length, ⟨zero_le, min_le_right _ _⟩, γ.apply_min_length t⟩

/-- A Moore path has compact range, since it is stopped at its length. -/
theorem isCompact_range (γ : MoorePath X) : IsCompact (range γ) :=
  γ.image_Icc_length ▸ isCompact_Icc.image γ.continuous

/-- A Moore path of length at most `T` is constant from time `T` on. -/
theorem apply_min_of_length_le (γ : MoorePath X) {T : ℝ≥0} (hT : γ.length ≤ T) (t : ℝ≥0) :
    γ (min t T) = γ t := by
  rcases le_total t T with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.apply_of_length_le hT, γ.apply_of_length_le (hT.trans ht)]

/-- The pairs of a length and a path on `[0, ∞)` that come from Moore paths are those whose path
is stopped at the length. -/
theorem range_length_toContinuousMap :
    range (fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap)) =
      {p : ℝ≥0 × C(ℝ≥0, X) | ∀ t, p.2 t = p.2 (min t p.1)} := by
  ext ⟨L, f⟩
  refine ⟨?_, fun h ↦ ⟨⟨f, L, fun t ht ↦ by simpa [min_eq_right ht] using h t⟩, rfl⟩⟩
  rintro ⟨γ, hγ⟩ t
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hγ
  exact (γ.apply_min_length t).symm

/-- For a Hausdorff target, the Moore paths form a closed subspace of the product of the length
and the compact-open space of paths on `[0, ∞)`. -/
theorem isClosedEmbedding_length_toContinuousMap [T2Space X] :
    IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) := by
  refine ⟨isEmbedding_length_toContinuousMap, ?_⟩
  rw [range_length_toContinuousMap, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- Moore paths in a second-countable space form a second-countable space. -/
instance [SecondCountableTopology X] : SecondCountableTopology (MoorePath X) :=
  isEmbedding_length_toContinuousMap.secondCountableTopology

end Topological

/-! ### The stopped-path distance -/

section PseudoMetric

variable [PseudoMetricSpace X]

/-- A Moore path in a pseudometric space, as a bounded continuous function on `[0, ∞)`. It is
bounded because its range is compact. -/
def toBoundedContinuousFunction (γ : MoorePath X) : ℝ≥0 →ᵇ X :=
  .mkOfBound γ.toContinuousMap _
    (Metric.isBounded_range_iff.1 γ.isCompact_range.isBounded).choose_spec

@[simp]
theorem toBoundedContinuousFunction_apply (γ : MoorePath X) (t : ℝ≥0) :
    γ.toBoundedContinuousFunction t = γ t :=
  (rfl)

/-- A Moore path, as a bounded continuous function, depends continuously on the Moore path for
the uniform topology on `[0, ∞)`: near a given path all lengths are bounded by a common time, past
which all the paths are constant. -/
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

/-- The length and the bounded continuous path induce the topology of Moore paths. -/
theorem isEmbedding_length_toBoundedContinuousFunction :
    IsEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction) := by
  have hg : Continuous fun p : ℝ≥0 × (ℝ≥0 →ᵇ X) ↦ (p.1, p.2.toContinuousMap) :=
    continuous_fst.prodMk ((ContinuousMap.continuous_of_continuous_uncurry _
      ContinuousEval.continuous_eval).comp continuous_snd)
  exact .of_comp (continuous_length.prodMk continuous_toBoundedContinuousFunction) hg
    isEmbedding_length_toContinuousMap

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

/-- The **stopped-path distance**: the difference of the lengths plus the uniform distance of the
paths on `[0, ∞)`. -/
theorem dist_eq (γ δ : MoorePath X) :
    dist γ δ = dist γ.length δ.length + ⨆ t, dist (γ t) (δ t) := by
  rw [← isometry_toLp.dist_eq, WithLp.prod_dist_eq_add (by simp),
    BoundedContinuousFunction.dist_eq_iSup]
  simp

/-- The lengths of two Moore paths differ by at most their distance. -/
theorem dist_length_le_dist (γ δ : MoorePath X) : dist γ.length δ.length ≤ dist γ δ := by
  rw [← isometry_toLp.dist_eq, WithLp.prod_dist_eq_add (by simp)]
  simp

/-- At each time, two Moore paths differ by at most their distance. -/
theorem dist_apply_le_dist (γ δ : MoorePath X) (t : ℝ≥0) : dist (γ t) (δ t) ≤ dist γ δ := by
  rw [← isometry_toLp.dist_eq, WithLp.prod_dist_eq_add (by simp)]
  simpa using (BoundedContinuousFunction.dist_coe_le_dist (f := γ.toBoundedContinuousFunction)
    (g := δ.toBoundedContinuousFunction) t).trans
    (le_add_of_nonneg_left dist_nonneg)

/-- Constant paths at the same point are at the distance of their lengths. -/
@[simp]
theorem dist_constOfLength (x : X) (L L' : ℝ≥0) :
    dist (constOfLength x L) (constOfLength x L') = dist L L' := by
  simp [dist_eq]

end PseudoMetric

section Metric

variable [MetricSpace X]

/-- The stopped-path metric on Moore paths in a metric space. -/
instance : MetricSpace (MoorePath X) :=
  .ofT0PseudoMetricSpace _

/-- In a metric space, the Moore paths form a closed subspace of the product of the length and the
bounded continuous functions on `[0, ∞)` with the uniform topology. -/
theorem isClosedEmbedding_length_toBoundedContinuousFunction :
    IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction) := by
  refine ⟨isEmbedding_length_toBoundedContinuousFunction, ?_⟩
  have : range (fun γ : MoorePath X ↦ (γ.length, γ.toBoundedContinuousFunction)) =
      {p : ℝ≥0 × (ℝ≥0 →ᵇ X) | ∀ t, p.2 t = p.2 (min t p.1)} := by
    ext ⟨L, f⟩
    refine ⟨?_, fun h ↦ ⟨⟨f.toContinuousMap, L, fun t ht ↦ ?_⟩, ?_⟩⟩
    · rintro ⟨γ, hγ⟩ t
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hγ
      simp [γ.apply_min_length t]
    · simpa [min_eq_right ht] using h t
    · ext <;> rfl
  rw [this, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- The stopped-path metric is complete for Moore paths in a complete metric space. -/
instance [CompleteSpace X] : CompleteSpace (MoorePath X) := by
  rw [completeSpace_iff_isComplete_range isometry_toLp.isUniformInducing]
  exact ((WithLp.homeomorphProd 1 ℝ≥0 (ℝ≥0 →ᵇ X)).symm.isClosedEmbedding.comp
    isClosedEmbedding_length_toBoundedContinuousFunction).isClosed_range.isComplete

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
