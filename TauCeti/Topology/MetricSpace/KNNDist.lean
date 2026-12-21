/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Nearest-neighbour distances to a finite sample

Let `X 0, …, X (n - 1)` be a sample of points of a pseudometric space and `x` a point. The
distances from `x` to the sample points, sorted increasingly with repetitions, are the
*nearest-neighbour distances* `TauCeti.kNNDist X x i`, counted from `i = 0`; they are the order
statistics of the tuple of distances.

## Main definitions

* `TauCeti.kNNDist`: the `i`-th smallest distance from a point to a finite sample.

## Main results

* `TauCeti.kNNDist_le_iff`: the `i`-th smallest distance is at most `r` exactly when more than `i`
  sample points are within distance `r`.
* `TauCeti.monotoneOn_kNNDist`, `TauCeti.kNNDist_comp_perm`, `TauCeti.kNNDist_self_zero`: the
  distances increase with the index, do not depend on the order of the sample, and the smallest
  distance from a sample point to the sample is `0`.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {E : Type*} [PseudoMetricSpace E] {n : ℕ} {X : Fin n → E} {x : E} {i : ℕ}

/-- The `i`-th **nearest-neighbour distance** from `x` to the sample `X`, counted from `i = 0`: the
`i`-th smallest of the distances `dist x (X j)`, repeated values kept with their multiplicity. For
`i ≥ n` it takes the junk value `0`. -/
def kNNDist (X : Fin n → E) (x : E) (i : ℕ) : ℝ :=
  if h : i < n then orderStatistic ⟨i, h⟩ fun j ↦ dist x (X j) else 0

/-- For `i < n` the `i`-th nearest-neighbour distance is an order statistic of the distances. -/
theorem kNNDist_of_lt (X : Fin n → E) (x : E) (hi : i < n) :
    kNNDist X x i = orderStatistic ⟨i, hi⟩ fun j ↦ dist x (X j) :=
  dite_eq_left hi

/-- Beyond the size of the sample the nearest-neighbour distance takes the junk value `0`. -/
@[simp]
theorem kNNDist_of_le (X : Fin n → E) (x : E) (hi : n ≤ i) : kNNDist X x i = 0 :=
  dite_eq_right hi.not_gt

/-- Nearest-neighbour distances are nonnegative. -/
@[simp]
theorem kNNDist_nonneg (X : Fin n → E) (x : E) (i : ℕ) : 0 ≤ kNNDist X x i := by
  rcases lt_or_ge i n with hi | hi
  · rw [kNNDist_of_lt X x hi, orderStatistic_def]
    exact dist_nonneg
  · rw [kNNDist_of_le X x hi]

/-- For `i < n`, the `i`-th nearest-neighbour distance is at most `r` exactly when more than `i`
points of the sample are within distance `r` of `x`. -/
theorem kNNDist_le_iff (hi : i < n) {r : ℝ} :
    kNNDist X x i ≤ r ↔ i < (Finset.univ.filter fun j ↦ dist x (X j) ≤ r).card := by
  rw [kNNDist_of_lt X x hi, orderStatistic_le_iff]

/-- The nearest-neighbour distances increase with the index, up to the size of the sample. -/
theorem monotoneOn_kNNDist (X : Fin n → E) (x : E) : MonotoneOn (kNNDist X x) (Iio n) :=
  fun _ hi _ hj hij ↦ (kNNDist_le_iff hi).2 (hij.trans_lt ((kNNDist_le_iff hj).1 le_rfl))

/-- The nearest-neighbour distances do not depend on the order in which the sample is listed. -/
@[simp]
theorem kNNDist_comp_perm (X : Fin n → E) (σ : Equiv.Perm (Fin n)) (x : E) (i : ℕ) :
    kNNDist (X ∘ σ) x i = kNNDist X x i := by
  rcases lt_or_ge i n with hi | hi
  · rw [kNNDist_of_lt _ x hi, kNNDist_of_lt X x hi]
    exact orderStatistic_comp_perm ⟨i, hi⟩ (fun j ↦ dist x (X j)) σ
  · rw [kNNDist_of_le _ x hi, kNNDist_of_le X x hi]

/-- The smallest distance from a point of the sample to the sample is `0`. -/
@[simp]
theorem kNNDist_self_zero (X : Fin n → E) (j : Fin n) : kNNDist X (X j) 0 = 0 :=
  le_antisymm ((kNNDist_le_iff j.pos).2 (Finset.card_pos.2 ⟨j, by simp⟩)) (kNNDist_nonneg _ _ _)

end TauCeti
