/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Plump sets

A set `s` in a metric space is *plump* up to the scale `R` with ratio `δ` if around each of its
points `x`, and at each scale `0 < r ≤ R`, the part of `s` in the ball `B(x, r)` contains a ball of
radius `δ r`. The smaller ball need not be centred at `x`, so the condition allows points on or near
the boundary. It excludes outward cusps, but no regularity of the boundary is asked for.

Plump domains are a natural setting for pointwise estimates of functions by integrals over the
domain: averages over the smaller balls stay in `s` and converge to the value at `x`.

The definition is meaningful for `0 < R` and `0 < δ`. For `R ≤ 0` or `δ ≤ 0` every set satisfies
it.

## Main definitions

* `TauCeti.IsPlump s R δ`: the set `s` is plump up to the scale `R` with ratio `δ`.

## Main statements

* `TauCeti.IsPlump.mono`: plumpness passes to smaller scales and ratios.
* `TauCeti.isPlump_univ`: the whole space is plump at every scale, with ratio one.
* `TauCeti.IsPlump.union`: a union of two plump sets is plump.

## References

* J. Väisälä, *Uniform domains*, Tohoku Math. J. **40** (1988), 101–118.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II*,
  Springer, 2017, §8.5.
-/

public section

open Metric Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {s t : Set X} {R R' δ δ' : ℝ}

/-- A set `s` is *plump* up to the scale `R` with ratio `δ` if for all `x ∈ s` and `0 < r ≤ R` some
ball of radius `δ r` is contained in `B(x, r) ∩ s`. -/
def IsPlump (s : Set X) (R δ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ r ∈ Ioc 0 R, ∃ y, ball y (δ * r) ⊆ ball x r ∩ s

/-- The defining condition of plump sets. -/
theorem isPlump_iff : IsPlump s R δ ↔ ∀ x ∈ s, ∀ r ∈ Ioc 0 R, ∃ y, ball y (δ * r) ⊆ ball x r ∩ s :=
  Iff.rfl

/-- In a plump set, the part of a small ball around a point of the set contains a ball of
comparable radius. -/
theorem IsPlump.exists_ball_subset (hs : IsPlump s R δ) {x : X} (hx : x ∈ s) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) : ∃ y, ball y (δ * r) ⊆ ball x r ∩ s :=
  isPlump_iff.1 hs x hx r ⟨hr, hrR⟩

/-- A plump set stays plump when the largest scale and the ratio are decreased. -/
theorem IsPlump.mono (hs : IsPlump s R δ) (hR : R' ≤ R) (hδ : δ' ≤ δ) : IsPlump s R' δ' := by
  refine isPlump_iff.2 fun x hx r hr ↦ ?_
  obtain ⟨y, hy⟩ := hs.exists_ball_subset hx hr.1 (hr.2.trans hR)
  exact ⟨y, (ball_subset_ball (mul_le_mul_of_nonneg_right hδ hr.1.le)).trans hy⟩

/-- The empty set is plump. -/
@[simp]
theorem isPlump_empty : IsPlump (∅ : Set X) R δ := by
  simp [isPlump_iff]

/-- The whole space is plump at every scale, with ratio one. -/
theorem isPlump_univ : IsPlump (univ : Set X) R 1 :=
  isPlump_iff.2 fun x _ r _ ↦ ⟨x, by simp⟩

/-- The union of two sets that are plump with the same scale and ratio is plump. -/
theorem IsPlump.union (hs : IsPlump s R δ) (ht : IsPlump t R δ) : IsPlump (s ∪ t) R δ := by
  refine isPlump_iff.2 fun x hx r hr ↦ ?_
  rcases hx with hx | hx
  · obtain ⟨y, hy⟩ := hs.exists_ball_subset hx hr.1 hr.2
    exact ⟨y, hy.trans (inter_subset_inter_right _ subset_union_left)⟩
  · obtain ⟨y, hy⟩ := ht.exists_ball_subset hx hr.1 hr.2
    exact ⟨y, hy.trans (inter_subset_inter_right _ subset_union_right)⟩

end TauCeti
