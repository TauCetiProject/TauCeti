/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.PerronRoot
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.HausdorffDimension

/-!
# The theorem of Mauldin and Williams

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system with finitely many vertices and edges,
`K` an attractor of `G`, and `s` the exponent at which the Perron root `G.perronRoot s` is `1`. This
exponent is unique (`TauCeti.GraphIFS.existsUnique_perronRoot_eq_one`) and generalizes the
similarity dimension of an iterated function system.

* If `G` is strongly connected, then every set `K v` has finite `s`-dimensional Hausdorff measure
  (`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_lt_top_of_perronRoot_le_one`).
* If moreover the maps are similarities of a finite-dimensional real normed space and satisfy the
  open set condition, then every set `K v` has positive `s`-dimensional Hausdorff measure
  (`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_pos_of_one_le_perronRoot`) and Hausdorff dimension
  `s` (`TauCeti.GraphIFS.IsAttractor.dimH_eq_of_perronRoot_eq_one`).

Some of this remains true for graphs which are not strongly connected. Every set `K v` still has
Hausdorff dimension at most `s` (`TauCeti.GraphIFS.IsAttractor.dimH_le_of_perronRoot_le_one`). For
similarities with the open set condition the union of the sets `K v` still has positive
`s`-dimensional Hausdorff measure
(`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_iUnion_pos_of_one_le_perronRoot`) and Hausdorff
dimension `s` (`TauCeti.GraphIFS.IsAttractor.dimH_iUnion_eq_of_perronRoot_eq_one`). But a single set
`K v` may have a smaller dimension, and its `s`-dimensional measure may be infinite.

The proofs apply the bounds of `GraphDirected/DimensionUpperBound.lean` and
`GraphDirected/HausdorffDimension.lean`, which are stated for weights `h` on the vertices. Let `A`
be the weighted incidence matrix at the exponent `s`. Finite measure needs positive weights with
`A h ≤ h`, and positive measure at `v` needs weights with `h ≤ A h` and `h v ≠ 0`. An eigenvector of
`A` for the Perron root provides them: it has positive entries if the graph is strongly connected,
and can be chosen nonzero with nonnegative entries for every graph. For the upper bound of the
dimension, positive weights with `A h < h` exist for every graph as soon as the Perron root is less
than `1`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, Theorem 3, and Theorem 4 for graphs which are not strongly
  connected.
-/

public section

open Function Matrix MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.GraphIFS.IsAttractor

section Weights

variable {V ι X : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [MetricSpace X]
  {G : GraphIFS V ι X} {s : ℝ}

/-- The sums over the edges leaving a vertex in the bounds for weighted systems are the entries of
the product of the weighted incidence matrix with the vector of weights. -/
private theorem coe_sum_ratio_rpow_mul (h : V → ℝ≥0) (v : V) :
    ((∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) : ℝ≥0) : ℝ) =
      (G.weightMatrix s *ᵥ fun w ↦ (h w : ℝ)) v := by
  simp [weightMatrix_mulVec_apply]

/-- A strongly connected graph has positive weights which are an eigenvector for the Perron root. -/
private theorem exists_pos_weights (hG : G.IsSStronglyConnected) (s : ℝ) :
    ∃ h : V → ℝ≥0, (∀ v, 0 < h v) ∧ ∀ v,
      ((∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) : ℝ≥0) : ℝ) = G.perronRoot s * h v := by
  obtain ⟨x, hx, h⟩ := exists_pos_mulVec_eq_perronRoot_smul hG s
  lift x to V → ℝ≥0 using fun v ↦ (hx v).le
  exact ⟨x, hx, fun v ↦ by rw [coe_sum_ratio_rpow_mul, h, Pi.smul_apply, smul_eq_mul]⟩

variable {K : V → Set X}

/-- **Finite measure in the theorem of Mauldin and Williams.** Let `K` be an attractor of a strongly
connected graph-directed system with finitely many vertices and edges. If the Perron root at the
exponent `s` is at most `1`, then every set `K v` has finite `s`-dimensional Hausdorff measure
(Mauldin and Williams 1988, Theorem 3, for similarities and the Perron root `1`). -/
theorem hausdorffMeasure_lt_top_of_perronRoot_le_one [MeasurableSpace X] [BorelSpace X]
    (hK : G.IsAttractor K) (hG : G.IsSStronglyConnected) (hs : G.perronRoot s ≤ 1) (v : V) :
    μH[s] (K v) < ∞ := by
  obtain ⟨h, hpos, heq⟩ := exists_pos_weights hG s
  exact hK.hausdorffMeasure_lt_top hpos
    (fun v ↦ NNReal.coe_le_coe.1 ((heq v).trans_le (mul_le_of_le_one_left (h v).coe_nonneg hs))) v

/-- Let `K` be an attractor of a strongly connected graph-directed system with finitely many
vertices and edges. If the Perron root at the exponent `s` is at most `1`, then the union of the
sets `K v` has finite `s`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_iUnion_lt_top_of_perronRoot_le_one [MeasurableSpace X] [BorelSpace X]
    (hK : G.IsAttractor K) (hG : G.IsSStronglyConnected) (hs : G.perronRoot s ≤ 1) :
    μH[s] (⋃ v, K v) < ∞ :=
  (measure_iUnion_fintype_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun v _ ↦ hK.hausdorffMeasure_lt_top_of_perronRoot_le_one hG hs v)

/-- Let `K` be an attractor of a graph-directed system with finitely many vertices and edges. If the
Perron root at the exponent `s` is at most `1`, then every set `K v` has Hausdorff dimension at most
`s`. The graph need not be strongly connected. -/
theorem dimH_le_of_perronRoot_le_one (hK : G.IsAttractor K) (hs : G.perronRoot s ≤ 1) (v : V) :
    dimH (K v) ≤ ENNReal.ofReal s := by
  have : Nonempty V := ⟨v⟩
  -- At every larger exponent `t` the Perron root is less than `1`, and there are positive weights.
  refine ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin (s := Ioi s) |>.mono fun t ht ↦ ?_)
  have hρ : spectralRadius ℂ ((G.weightMatrix t).map (↑) : Matrix V V ℂ) < ENNReal.ofReal 1 := by
    rw [spectralRadius_weightMatrix, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact (strictAnti_perronRoot hK.surjective_src ht).trans_le hs
  obtain ⟨x, hx, h⟩ := exists_pos_mulVec_lt_of_spectralRadius_lt (G.weightMatrix_nonneg t) hρ
  lift x to V → ℝ≥0 using fun v ↦ (hx v).le
  refine hK.dimH_le hx (fun v ↦ NNReal.coe_le_coe.1 ?_) v
  rw [coe_sum_ratio_rpow_mul]
  exact (h v).le.trans_eq (one_mul _)

end Weights

variable {V ι E : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : GraphIFS V ι E} {K : V → Set E} {s : ℝ}

section Borel

variable [MeasurableSpace E] [BorelSpace E]

/-- **Positive measure in the theorem of Mauldin and Williams.** Let `G` be a strongly connected
graph-directed system of similarities with finitely many vertices and edges on a finite-dimensional
real normed space, satisfying the open set condition, and `K` an attractor of `G`. If the Perron
root at the exponent `s` is at least `1`, then every set `K v` has positive `s`-dimensional
Hausdorff measure (Mauldin and Williams 1988, Theorem 3 and Lemma V, for the Perron root `1`). -/
theorem hausdorffMeasure_pos_of_one_le_perronRoot (hK : G.IsAttractor K) (hG : G.IsSimilarity)
    (hO : G.OpenSetCondition) (hconn : G.IsSStronglyConnected) (hs : 1 ≤ G.perronRoot s) (v : V) :
    0 < μH[s] (K v) := by
  obtain ⟨h, hpos, heq⟩ := exists_pos_weights hconn s
  refine hK.hausdorffMeasure_pos_of_openSetCondition hG hO (fun v ↦ NNReal.coe_le_coe.1 ?_)
    (hpos v).ne'
  exact (le_mul_of_one_le_left (h v).coe_nonneg hs).trans_eq (heq v).symm

/-- Let `G` be a graph-directed system of similarities with finitely many vertices and edges on a
finite-dimensional real normed space, satisfying the open set condition, and `K` an attractor of
`G`. If the Perron root at the exponent `s` is at least `1`, then the union of the sets `K v` has
positive `s`-dimensional Hausdorff measure. The graph need not be strongly connected. -/
theorem hausdorffMeasure_iUnion_pos_of_one_le_perronRoot (hK : G.IsAttractor K)
    (hG : G.IsSimilarity) (hO : G.OpenSetCondition) (hs : 1 ≤ G.perronRoot s) :
    0 < μH[s] (⋃ v, K v) := by
  have : Nonempty V := by
    by_contra! h
    simp [not_le.2 one_pos] at hs
  -- The set of a vertex where an eigenvector for the Perron root is not zero has positive measure.
  obtain ⟨x, hx, hx₀, h⟩ := G.exists_mulVec_eq_perronRoot_smul s
  lift x to V → ℝ≥0 using hx
  obtain ⟨v, hv⟩ := ne_iff.1 hx₀
  refine (hK.hausdorffMeasure_pos_of_openSetCondition hG hO (h := x)
    (fun v ↦ NNReal.coe_le_coe.1 ?_) (v := v) (by simpa using hv)).trans_le
    (measure_mono (subset_iUnion K v))
  rw [coe_sum_ratio_rpow_mul, h]
  exact le_mul_of_one_le_left (x v).coe_nonneg hs

end Borel

/-- **The theorem of Mauldin and Williams.** Let `G` be a strongly connected graph-directed system
of similarities with finitely many vertices and edges on a finite-dimensional real normed space,
satisfying the open set condition, and `K` an attractor of `G`. Then every set `K v` has Hausdorff
dimension `s`, where `s` is the exponent at which the Perron root is `1` (Mauldin and Williams 1988,
Theorem 3, for the union of the sets `K v`). -/
theorem dimH_eq_of_perronRoot_eq_one (hK : G.IsAttractor K) (hG : G.IsSimilarity)
    (hO : G.OpenSetCondition) (hconn : G.IsSStronglyConnected) (hs : G.perronRoot s = 1) (v : V) :
    dimH (K v) = ENNReal.ofReal s := by
  borelize E
  refine (hK.dimH_le_of_perronRoot_le_one hs.le v).antisymm (le_dimH_of_hausdorffMeasure_ne_zero ?_)
  rw [Real.coe_toNNReal _ (nonneg_of_perronRoot_eq_one hs)]
  exact (hK.hausdorffMeasure_pos_of_one_le_perronRoot hG hO hconn hs.ge v).ne'

/-- Let `G` be a graph-directed system of similarities with finitely many vertices and edges on a
finite-dimensional real normed space, satisfying the open set condition, and `K` an attractor of
`G`. Then the union of the sets `K v` has Hausdorff dimension `s`, where `s` is the exponent at
which the Perron root is `1`. The graph need not be strongly connected (Mauldin and Williams 1988,
Theorem 3 for strongly connected graphs, and Theorem 4 for the general case). -/
theorem dimH_iUnion_eq_of_perronRoot_eq_one (hK : G.IsAttractor K) (hG : G.IsSimilarity)
    (hO : G.OpenSetCondition) (hs : G.perronRoot s = 1) :
    dimH (⋃ v, K v) = ENNReal.ofReal s := by
  borelize E
  refine le_antisymm ?_ (le_dimH_of_hausdorffMeasure_ne_zero ?_)
  · rw [dimH_iUnion]
    exact iSup_le (hK.dimH_le_of_perronRoot_le_one hs.le)
  · rw [Real.coe_toNNReal _ (nonneg_of_perronRoot_eq_one hs)]
    exact (hK.hausdorffMeasure_iUnion_pos_of_one_le_perronRoot hG hO hs.ge).ne'

end TauCeti.GraphIFS.IsAttractor
