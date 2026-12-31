/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic

import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Similarity iterated function systems

A `TauCeti.IFS` is a similarity system (`TauCeti.IFS.IsSimilarity`) if each map
scales distances by its prescribed contraction ratio (`TauCeti.IFS.IsSimilarity.dist_image`).
On a nontrivial metric space, `TauCeti.IFS.IsSimilarity.lipschitzWith_iff` identifies that
ratio as the least Lipschitz constant, refining the upper bound `TauCeti.IFS.lipschitz` and
specializing `TauCeti.lipschitzWith_iff_of_dist_eq_mul`.

Each map `F i` multiplies the extended diameter of every set by `F.ratio i`
(`TauCeti.IFS.IsSimilarity.ediam_image`).
The composite `F.wordMap w` of a word multiplies distances by the ratio `F.wordRatio w` of the word
(`TauCeti.IFS.IsSimilarity.dist_wordMap`), and the `d`-dimensional Hausdorff measure of every set
by `F.wordRatio w ^ d`, for `d ≥ 0` (`TauCeti.IFS.IsSimilarity.hausdorffMeasure_wordMap_image`).
The maps of a similarity system are injective, so their composites along words are injective too
(`TauCeti.IFS.wordMap_injective`), and restricting the system to an invariant set gives a
similarity system.

The similarity dimension of a system, which equals the Hausdorff dimension of the attractor of a
similarity system under the open set condition, is treated in
`TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Dimension`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Definition 2.1.2.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  sections 2.3 and 5.1.
-/

public section

open Function Set
open scoped NNReal ENNReal MeasureTheory

namespace TauCeti.IFS
variable {ι X : Type*} [MetricSpace X]

/-- An iterated function system `F` is a similarity system if each map scales every distance
by its prescribed contraction ratio `F.ratio i` (Bishop and Peres, Definition 2.1.2). -/
structure IsSimilarity (F : IFS ι X) : Prop where
  /-- The distance between the images under `F i` is the original distance scaled by `F.ratio i`. -/
  dist_image (i : ι) (x y : X) : dist (F i x) (F i y) = (F.ratio i : ℝ) * dist x y

attribute [simp] IsSimilarity.dist_image

variable {F : IFS ι X}

/-- On a nontrivial metric space, a Lipschitz constant `K` for a map of a similarity system
must be at least its prescribed ratio `F.ratio i`, and every such constant works. -/
@[simp]
theorem IsSimilarity.lipschitzWith_iff [Nontrivial X] (hF : F.IsSimilarity) (i : ι) {K : ℝ≥0} :
    LipschitzWith K (F i) ↔ F.ratio i ≤ K :=
  TauCeti.lipschitzWith_iff_of_dist_eq_mul (hF.dist_image i)

namespace IsSimilarity

variable (hF : F.IsSimilarity)
include hF

@[simp]
theorem nnDist_image (i : ι) (x y : X) : nnDist (F i x) (F i y) = F.ratio i * nnDist x y :=
  NNReal.eq <| by simpa using hF.dist_image i x y

@[simp]
theorem edist_image (i : ι) (x y : X) : edist (F i x) (F i y) = F.ratio i * edist x y := by
  rw [eDist_nnDist, eDist_nnDist, hF.nnDist_image, ENNReal.coe_mul]

/-- A map of a similarity system multiplies the extended diameter of every set by its ratio. -/
@[simp]
theorem ediam_image (i : ι) (s : Set X) :
    Metric.ediam (F i '' s) = F.ratio i * Metric.ediam s := by
  have h0 : (F.ratio i : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (F.ratio_ne_zero i)
  refine le_antisymm ((F.lipschitz i).ediam_image_le s) ?_
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_comm,
    ← hF.edist_image]
  exact Metric.edist_le_ediam_of_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- The composite of the maps along a word multiplies all distances by the ratio of the word. -/
@[simp]
theorem dist_wordMap (w : List ι) (x y : X) :
    dist (F.wordMap w x) (F.wordMap w y) = F.wordRatio w * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih => simp [hF.dist_image, ih, mul_assoc]

@[simp]
theorem edist_wordMap (w : List ι) (x y : X) :
    edist (F.wordMap w x) (F.wordMap w y) = F.wordRatio w * edist x y := by
  induction w with
  | nil => simp
  | cons i w ih => simp [hF.edist_image, ih, mul_assoc]

/-- The composites of nonempty words in a similarity system form a similarity system. -/
protected theorem wordSystem {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) :
    (F.wordSystem u hu).IsSimilarity :=
  ⟨fun k x y ↦ by rw [wordSystem_apply, wordSystem_ratio, hF.dist_wordMap]⟩

/-- The maps of a similarity system are injective, since their ratios are positive. -/
protected theorem injective (i : ι) : Injective (F i) := fun x y h ↦ by
  simpa [h, F.ratio_ne_zero i] using hF.dist_image i x y

/-- The restriction of a similarity system to an invariant set is a similarity system. -/
protected theorem restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) :
    (F.restrict s hs).IsSimilarity :=
  ⟨fun i x y ↦ by simpa [Subtype.dist_eq] using hF.dist_image i x y⟩

variable [MeasurableSpace X] [BorelSpace X] {d : ℝ}

/-- A map of a similarity system multiplies the `d`-dimensional Hausdorff measure of every set by
the `d`-th power of its ratio, for `d ≥ 0`. -/
theorem hausdorffMeasure_image (hd : 0 ≤ d) (i : ι) (s : Set X) :
    μH[d] (F i '' s) = (F.ratio i : ℝ≥0∞) ^ d * μH[d] s :=
  hausdorffMeasure_image_of_edist_eq (F.ratio_ne_zero i) (hF.edist_image i) hd s

/-- The composite of the maps of a similarity system along a word multiplies the `d`-dimensional
Hausdorff measure of every set by the `d`-th power of the ratio of the word, for `d ≥ 0`. -/
theorem hausdorffMeasure_wordMap_image (hd : 0 ≤ d) (w : List ι) (s : Set X) :
    μH[d] (F.wordMap w '' s) = (F.wordRatio w : ℝ≥0∞) ^ d * μH[d] s :=
  hausdorffMeasure_image_of_edist_eq (F.wordRatio_pos w).ne' (hF.edist_wordMap w) hd s

end IsSimilarity

end TauCeti.IFS
