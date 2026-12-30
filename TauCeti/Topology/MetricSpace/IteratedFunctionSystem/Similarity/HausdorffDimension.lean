/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.HausdorffDimension

/-!
# The theorem of Moran and Hutchinson

Let `F : TauCeti.IFS ι E` be a similarity system (`TauCeti.IFS.IsSimilarity`) with finitely many
maps on a finite-dimensional real normed space `E`, satisfying the open set condition
(`TauCeti.IFS.OpenSetCondition`), let `K` be an attractor of `F`, and let `s` be a real number with
`∑ i, F.ratio i ^ s = 1`. Then `K` has positive `s`-dimensional Hausdorff measure
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_pos_of_openSetCondition`, where `1 ≤ ∑ i, F.ratio i ^ s`
is enough), and its Hausdorff dimension and both box-counting dimensions equal `s`
(`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`,
`TauCeti.IFS.IsAttractor.lowerBoxDim_eq_of_openSetCondition`,
`TauCeti.IFS.IsAttractor.upperBoxDim_eq_of_openSetCondition`). The upper bounds hold for every
system (`TauCeti.IFS.IsAttractor.upperBoxDim_le`); this file supplies the lower bound.

The positivity of the measure is the case of a graph with one vertex, of weight `1`, in the theorem
of Mauldin and Williams for graph-directed systems
(`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_pos_of_openSetCondition`), whose proof counts
stopping words by volume as Bishop and Peres do.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.2.2 and
  Lemma 2.2.5.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : IFS ι E} {K : Set E}

namespace IsAttractor

variable [Fintype ι] {s : ℝ}

/-- **The theorem of Moran and Hutchinson: positive measure.** Let `F` be a similarity system with
finitely many maps on a finite-dimensional real normed space, satisfying the open set condition,
`K` an attractor of `F` and `s` a real number with `1 ≤ ∑ i, F.ratio i ^ s`. Then the
`s`-dimensional Hausdorff measure of `K` is positive (Hutchinson 1981, 5.3(1)(ii); Bishop and Peres,
Theorem 2.2.2, both with equality). -/
theorem hausdorffMeasure_pos_of_openSetCondition [MeasurableSpace E] [BorelSpace E]
    (hK : F.IsAttractor K) (hF : F.IsSimilarity) (h : F.OpenSetCondition)
    (hs : 1 ≤ ∑ i, F.ratio i ^ s) : 0 < μH[s] K := by
  -- View `F` as a system over the graph with one vertex, and give the vertex the weight `1`.
  let G : GraphIFS Unit ι E := { F with src := fun _ ↦ (), tgt := fun _ ↦ () }
  have hG : G.IsAttractor fun _ ↦ K := (GraphIFS.isAttractor_iff_isAttractor_toIFS ()).2 hK
  have hE (v : Unit) : G.outEdges v = Finset.univ :=
    Finset.eq_univ_of_forall fun _ ↦ G.mem_outEdges.2 rfl
  exact hG.hausdorffMeasure_pos_of_openSetCondition (h := 1) (v := ()) hF
    (GraphIFS.openSetCondition_iff_toIFS.2 h) (fun v ↦ by simpa [hE] using hs) one_ne_zero

/-- **The theorem of Moran and Hutchinson: Hausdorff dimension.** Under the open set condition, the
attractor of a similarity system with finitely many maps on a finite-dimensional real normed space
has Hausdorff dimension `s`, where `∑ i, F.ratio i ^ s = 1` (Hutchinson 1981, 5.3(1)(ii); Bishop and
Peres, Theorem 2.2.2). -/
theorem dimH_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) : dimH K = ENNReal.ofReal s := by
  borelize E
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  refine (hK.dimH_le hs).antisymm (le_dimH_of_hausdorffMeasure_ne_zero ?_)
  rw [Real.coe_toNNReal _ hs₀]
  exact (hK.hausdorffMeasure_pos_of_openSetCondition hF h hs.ge).ne'

/-- Under the open set condition, the upper box-counting dimension of the attractor of a similarity
system with finitely many maps on a finite-dimensional real normed space is `s`, where
`∑ i, F.ratio i ^ s = 1`. -/
theorem upperBoxDim_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) :
    upperBoxDim K = ENNReal.ofReal s :=
  (hK.upperBoxDim_le hs).antisymm
    ((hK.dimH_eq_of_openSetCondition hF h hs).symm.trans_le (dimH_le_upperBoxDim K))

/-- Under the open set condition, the lower box-counting dimension of the attractor of a similarity
system with finitely many maps on a finite-dimensional real normed space is `s`, where
`∑ i, F.ratio i ^ s = 1`. -/
theorem lowerBoxDim_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) :
    lowerBoxDim K = ENNReal.ofReal s :=
  (lowerBoxDim_le_upperBoxDim.trans (hK.upperBoxDim_le hs)).antisymm
    ((hK.dimH_eq_of_openSetCondition hF h hs).symm.trans_le (dimH_le_lowerBoxDim K))

end IsAttractor

end TauCeti.IFS
