/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import TauCeti.Data.List.Zip

/-!
# The distance between the ends of a list

For a map `f` from the entries of a list into a pseudometric space, the distance between the images
of the two ends of the list is at most the sum of the distances along its consecutive pairs. For a
real exponent `p ≥ 1`, the `p`-th power of that distance is at most `n ^ (p - 1)` times the sum of
the `p`-th powers along the consecutive pairs, where `n` is their number. Repeated pairs are
counted with multiplicity.

The version of the second bound for the squared difference of a function with values in an ordered
ring is `List.sub_sq_le_length_consecutivePairs_mul_sum`.

## Main results

* `List.dist_le_sum_map_dist_consecutivePairs`: the triangle inequality along a list.
* `List.dist_rpow_le_length_consecutivePairs_rpow_mul_sum`: the bound for `p`-th powers.
-/

public section

namespace List

variable {α X : Type*} [PseudoMetricSpace X]

/-- The triangle inequality along a list: the distance between the images of its two ends is at most
the sum of the distances between the images of its consecutive entries. -/
theorem dist_le_sum_map_dist_consecutivePairs (f : α → X) {l : List α} {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    dist (f a) (f b) ≤ (l.consecutivePairs.map fun e => dist (f e.1) (f e.2)).sum := by
  induction l generalizing a with
  | nil => simp at ha
  | cons c t ih =>
    obtain rfl : c = a := by simpa using ha
    cases t with
    | nil =>
      obtain rfl : c = b := by simpa using hb
      simp [consecutivePairs]
    | cons d t =>
      rw [consecutivePairs_cons_cons, map_cons, sum_cons]
      exact (dist_triangle _ (f d) _).trans (by gcongr; exact ih rfl (by simpa using hb))

/-- For `1 ≤ p`, the `p`-th power of the distance between the images of the two ends of a list with
`n` consecutive pairs is at most `n ^ (p - 1)` times the sum of the `p`-th powers of the distances
between the images of its consecutive entries. -/
theorem dist_rpow_le_length_consecutivePairs_rpow_mul_sum (f : α → X) {l : List α} {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) {p : ℝ} (hp : 1 ≤ p) :
    dist (f a) (f b) ^ p ≤ (l.consecutivePairs.length : ℝ) ^ (p - 1) *
      (l.consecutivePairs.map fun e => dist (f e.1) (f e.2) ^ p).sum := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (Finset.univ : Finset (Fin l.consecutivePairs.length))
    (f := fun i => dist (f l.consecutivePairs[i].1) (f l.consecutivePairs[i].2)) hp
    fun _ _ => dist_nonneg
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine (Real.rpow_le_rpow dist_nonneg (dist_le_sum_map_dist_consecutivePairs f ha hb)
    (by positivity)).trans ?_
  simpa [← Fin.sum_univ_fun_getElem] using h

end List
