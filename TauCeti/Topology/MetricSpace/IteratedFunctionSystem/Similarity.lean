/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic

import TauCeti.InformationTheory.Coding.KraftEquality
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Similarity systems and the similarity dimension

An iterated function system `F : TauCeti.IFS ι X` is a *similarity system*
(`TauCeti.IFS.IsSimilarity`) when each map multiplies all distances by exactly its ratio:
`dist (F i x) (F i y) = F.ratio i * dist x y`. Then the composite `F.wordMap w` of a word multiplies
distances by the ratio `F.wordRatio w` of the word (`TauCeti.IFS.IsSimilarity.dist_wordMap`), and
the `d`-dimensional Hausdorff measure of every set by `F.wordRatio w ^ d`, for `d ≥ 0`
(`TauCeti.IFS.IsSimilarity.hausdorffMeasure_wordMap_image`). The maps of a similarity system are
injective, and restricting the system to an invariant set gives a similarity system.

The *similarity dimension* of a system with finitely many maps is the real number `s` with
`∑ i, F.ratio i ^ s = 1`. Since the ratios lie in `(0, 1)`, it exists and is unique for a nonempty
index type, and it is nonnegative (`NNReal.existsUnique_sum_rpow_eq_one` and
`NNReal.nonneg_of_sum_rpow_eq_one`, applied to `F.ratio_pos` and `F.ratio_lt_one`). Its defining
equation propagates to words: the `s`-th powers of the ratios of the words of length `n` sum to
`(∑ i, F.ratio i ^ s) ^ n` (`TauCeti.IFS.sum_wordRatio_ofFn_rpow`), hence to `1`, and they sum to
`1` over every finite set of words such that each sequence of indices has exactly one of them as a
prefix (`TauCeti.IFS.sum_wordRatio_rpow_eq_one`). Such sets of words, for instance the words whose
ratio is at most `ρ` but whose longest proper prefix has ratio greater than `ρ`, index the covers of
the attractor by images of comparable size.
The similarity dimension bounds the dimensions of the attractor from above for every system, and
equals its Hausdorff dimension for a similarity system under the open set condition.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  sections 2.3 and 5.1.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Definition 2.1.2 and
  Lemma 2.2.4.
-/

public section

open Function Set
open scoped NNReal ENNReal MeasureTheory

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X)

/-! ### The similarity dimension -/

/-- The `s`-th powers of the ratios of the words of length `n` sum to the `n`-th power of the sum of
the `s`-th powers of the ratios. In particular they sum to `1` when `s` is the similarity dimension
(Bishop and Peres, Lemma 2.2.4(i)). -/
theorem sum_wordRatio_ofFn_rpow [Fintype ι] (n : ℕ) (s : ℝ) :
    ∑ v : Fin n → ι, F.wordRatio (List.ofFn v) ^ s = (∑ i, F.ratio i ^ s) ^ n := by
  simp [Fintype.sum_pow, wordRatio_ofFn, NNReal.finsetProd_rpow]

/-- The `s`-th power of the ratio of a word is the product of the `s`-th powers of the ratios of its
letters. -/
theorem wordRatio_rpow (w : List ι) (s : ℝ) :
    F.wordRatio w ^ s = (w.map fun i ↦ F.ratio i ^ s).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [NNReal.mul_rpow, ih]

/-- Let `s` satisfy `∑ i, F.ratio i ^ s = 1`, and let `P` be a finite set of words such that every
sequence of indices has exactly one prefix in `P`. Then the `s`-th powers of the ratios of the words
of `P` sum to `1` (Bishop and Peres, Lemma 2.2.4(i)). -/
theorem sum_wordRatio_rpow_eq_one [Fintype ι] {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1)
    {P : Finset (List ι)}
    (hP : ∀ ω : ℕ → ι, ∃! w, w ∈ P ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w) :
    ∑ w ∈ P, F.wordRatio w ^ s = 1 := by
  simpa [wordRatio_rpow] using sum_prod_map_eq_one_of_existsUnique_prefix hs hP

/-! ### Similarity systems -/

/-- An iterated function system is a *similarity system* if each of its maps multiplies all
distances by exactly its ratio. -/
structure IsSimilarity : Prop where
  /-- Each map multiplies all distances by its ratio. -/
  dist_eq : ∀ i x y, dist (F i x) (F i y) = F.ratio i * dist x y

variable {F}

theorem isSimilarity_iff :
    F.IsSimilarity ↔ ∀ i x y, dist (F i x) (F i y) = F.ratio i * dist x y :=
  ⟨fun h ↦ h.dist_eq, fun h ↦ ⟨h⟩⟩

namespace IsSimilarity

variable (hF : F.IsSimilarity)
include hF

theorem nndist_eq (i : ι) (x y : X) : nndist (F i x) (F i y) = F.ratio i * nndist x y :=
  NNReal.eq <| by simpa using hF.dist_eq i x y

theorem edist_eq (i : ι) (x y : X) : edist (F i x) (F i y) = F.ratio i * edist x y := by
  rw [edist_nndist, edist_nndist, hF.nndist_eq, ENNReal.coe_mul]

/-- The composite of the maps along a word multiplies all distances by the ratio of the word. -/
theorem dist_wordMap (w : List ι) (x y : X) :
    dist (F.wordMap w x) (F.wordMap w y) = F.wordRatio w * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih => simp [hF.dist_eq, ih, mul_assoc]

theorem edist_wordMap (w : List ι) (x y : X) :
    edist (F.wordMap w x) (F.wordMap w y) = F.wordRatio w * edist x y := by
  induction w with
  | nil => simp
  | cons i w ih => simp [hF.edist_eq, ih, mul_assoc]

/-- The maps of a similarity system are injective, since their ratios are positive. -/
protected theorem injective (i : ι) : Injective (F i) := fun x y h ↦ by
  simpa [h, F.ratio_ne_zero i] using hF.dist_eq i x y

/-- The restriction of a similarity system to an invariant set is a similarity system. -/
protected theorem restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) :
    (F.restrict s hs).IsSimilarity :=
  ⟨fun i x y ↦ by simpa [Subtype.dist_eq] using hF.dist_eq i x y⟩

variable [MeasurableSpace X] [BorelSpace X] {d : ℝ}

/-- A map of a similarity system multiplies the `d`-dimensional Hausdorff measure of every set by
the `d`-th power of its ratio, for `d ≥ 0`. -/
theorem hausdorffMeasure_image (hd : 0 ≤ d) (i : ι) (s : Set X) :
    μH[d] (F i '' s) = (F.ratio i : ℝ≥0∞) ^ d * μH[d] s :=
  hausdorffMeasure_image_of_edist_eq (F.ratio_ne_zero i) (hF.edist_eq i) hd s

/-- The composite of the maps of a similarity system along a word multiplies the `d`-dimensional
Hausdorff measure of every set by the `d`-th power of the ratio of the word, for `d ≥ 0`. -/
theorem hausdorffMeasure_wordMap_image (hd : 0 ≤ d) (w : List ι) (s : Set X) :
    μH[d] (F.wordMap w '' s) = (F.wordRatio w : ℝ≥0∞) ^ d * μH[d] s :=
  hausdorffMeasure_image_of_edist_eq (F.wordRatio_pos w).ne' (hF.edist_wordMap w) hd s

end IsSimilarity

end TauCeti.IFS
