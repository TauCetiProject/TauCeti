/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest points and the reach of a set

For a subset `K` of a pseudometric space and a point `x`, the nearest points of `K` to `x` are the
points of `K` at distance `Metric.infDist x K` from `x`. The reach of `K` is the supremum, in
`ℝ≥0∞`, of the radii `r` such that every point `x` with `Metric.infDist x K < r` has exactly one
nearest point (H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. 93, 1959, Definition 4.1;
S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, AMS Mathematical
Surveys and Monographs 209, 2015, Chapter 4, p. 72).

## Main definitions

* `TauCeti.nearestPoints K x`: the set of nearest points of `K` to `x`.
* `TauCeti.reach K`: the reach of `K`, in `ℝ≥0∞`.

## Main results

* `TauCeti.mem_nearestPoints_iff_forall_dist_le`: a point of `K` is nearest to `x` if and only if
  no point of `K` is closer to `x`.
* `IsCompact.nearestPoints_nonempty`: a nonempty compact set has a nearest point to every point.
* `TauCeti.existsUnique_mem_nearestPoints_of_lt_reach`: a point at distance less than the reach
  has exactly one nearest point.
* `Set.Nontrivial.reach_le_ofReal_infDist`: a point with two distinct nearest points lies
  at distance at least the reach.
* `TauCeti.reach_empty`, `TauCeti.reach_singleton`: the reach of the empty set of a nonempty space
  is `0`, and the reach of a singleton is `⊤`.

The definition of the reach is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Geometry/Reach.lean`.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [PseudoMetricSpace E] {K : Set E} {x y : E}

/-- The nearest points of `K` to `x`: the points of `K` at distance `Metric.infDist x K` from
`x`. -/
def nearestPoints (K : Set E) (x : E) : Set E :=
  {y | y ∈ K ∧ dist x y = infDist x K}

/-- Unfolding `nearestPoints`. -/
theorem nearestPoints_def (K : Set E) (x : E) :
    nearestPoints K x = {y | y ∈ K ∧ dist x y = infDist x K} :=
  (rfl)

/-- A point is nearest to `x` in `K` if and only if it lies in `K` at distance
`Metric.infDist x K` from `x`. -/
@[simp]
theorem mem_nearestPoints_iff : y ∈ nearestPoints K x ↔ y ∈ K ∧ dist x y = infDist x K := by
  rw [nearestPoints_def, mem_ofPred_eq]

/-- The nearest points of `K` lie in `K`. -/
theorem nearestPoints_subset (K : Set E) (x : E) : nearestPoints K x ⊆ K :=
  fun _ hy ↦ (mem_nearestPoints_iff.1 hy).1

/-- A nearest point realizes the extended distance from `x` to `K`. -/
theorem infEDist_eq_ofReal_dist_of_mem_nearestPoints (hy : y ∈ nearestPoints K x) :
    infEDist x K = ENNReal.ofReal (dist x y) := by
  obtain ⟨hyK, hdist⟩ := mem_nearestPoints_iff.1 hy
  exact (infEDist_eq_ofReal_iff ⟨y, hyK⟩ dist_nonneg).2 hdist.symm

/-- A point of `K` is nearest to `x` if and only if no point of `K` is closer to `x`. -/
theorem mem_nearestPoints_iff_forall_dist_le :
    y ∈ nearestPoints K x ↔ y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z := by
  rw [mem_nearestPoints_iff]
  refine and_congr_right fun hy ↦ ⟨fun h z hz ↦ h ▸ infDist_le_dist_of_mem hz, fun h ↦ ?_⟩
  exact le_antisymm (infDist_le_dist_of_mem hy) ((le_infDist ⟨y, hy⟩).2 h) |>.symm

/-- A point of `K` is a nearest point of `K` to itself. -/
theorem self_mem_nearestPoints (hx : x ∈ K) : x ∈ nearestPoints K x :=
  mem_nearestPoints_iff.2 ⟨hx, by rw [dist_self, infDist_zero_of_mem hx]⟩

/-- In a metric space, the only nearest point to a point of `K` is itself. -/
@[simp]
theorem nearestPoints_of_mem {E : Type*} [MetricSpace E] {K : Set E} {x : E} (hx : x ∈ K) :
    nearestPoints K x = {x} := by
  ext y
  simp only [mem_nearestPoints_iff, infDist_zero_of_mem hx, dist_eq_zero, mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hx, h.symm⟩⟩

/-- The empty set has no nearest points. -/
@[simp]
theorem nearestPoints_empty (x : E) : nearestPoints (∅ : Set E) x = ∅ :=
  subset_empty_iff.1 (nearestPoints_subset ∅ x)

/-- The only nearest point of a singleton is its element. -/
@[simp]
theorem nearestPoints_singleton (a x : E) : nearestPoints {a} x = {a} :=
  Subset.antisymm (nearestPoints_subset {a} x) <| singleton_subset_iff.2 <|
    mem_nearestPoints_iff.2 ⟨mem_singleton a, infDist_singleton.symm⟩

/-- A nonempty compact set has a nearest point to every point. -/
theorem _root_.IsCompact.nearestPoints_nonempty (hK : IsCompact K) (hne : K.Nonempty) (x : E) :
    (nearestPoints K x).Nonempty :=
  let ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
  ⟨y, mem_nearestPoints_iff.2 ⟨hy, hxy.symm⟩⟩

/-- The reach of `K`: the supremum, in `ℝ≥0∞`, of the radii `r` such that every point `x` with
`Metric.infDist x K < r` has exactly one nearest point in `K`. -/
def reach (K : Set E) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x), (r : ℝ≥0∞)

/-- Unfolding `reach`. -/
theorem reach_def (K : Set E) :
    reach K = ⨆ (r : ℝ≥0) (_ : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x), (r : ℝ≥0∞) :=
  (rfl)

/-- A radius below which nearest points are unique is at most the reach. -/
theorem le_reach {r : ℝ≥0} (h : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x) :
    (r : ℝ≥0∞) ≤ reach K := by
  rw [reach_def]
  exact le_iSup₂ (f := fun (r : ℝ≥0) _ ↦ (r : ℝ≥0∞)) r h

/-- The reach is at most `c` if and only if every radius below which nearest points are unique is
at most `c`. -/
theorem reach_le_iff {c : ℝ≥0∞} :
    reach K ≤ c ↔
      ∀ r : ℝ≥0, (∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x) → (r : ℝ≥0∞) ≤ c := by
  rw [reach_def, iSup₂_le_iff]

/-- A point at distance less than the reach of `K` has exactly one nearest point in `K`. -/
theorem existsUnique_mem_nearestPoints_of_lt_reach (h : ENNReal.ofReal (infDist x K) < reach K) :
    ∃! y, y ∈ nearestPoints K x := by
  rw [reach_def, lt_iSup_iff] at h
  obtain ⟨r, hr⟩ := h
  obtain ⟨hr, hxr⟩ := lt_iSup_iff.1 hr
  exact hr x ((ENNReal.ofReal_lt_coe_iff infDist_nonneg).1 hxr)

/-- A point with two distinct nearest points in `K` lies at distance at least the reach of `K`. -/
theorem _root_.Set.Nontrivial.reach_le_ofReal_infDist (h : (nearestPoints K x).Nontrivial) :
    reach K ≤ ENNReal.ofReal (infDist x K) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  exact hyz ((existsUnique_mem_nearestPoints_of_lt_reach hlt).unique hy hz)

/-- The reach of the empty subset of a nonempty space is `0`: no point has a nearest point. -/
@[simp]
theorem reach_empty [Nonempty E] : reach (∅ : Set E) = 0 := by
  refine nonpos_iff_eq_zero.1 (reach_le_iff.2 fun r hr ↦ ?_)
  obtain ⟨x⟩ := ‹Nonempty E›
  refine le_of_not_gt fun hpos ↦ ?_
  obtain ⟨y, hy, -⟩ := hr x (by rw [infDist_empty]; exact_mod_cast hpos)
  rw [nearestPoints_empty] at hy
  exact hy

/-- The reach of a singleton is `⊤`. -/
@[simp]
theorem reach_singleton (a : E) : reach ({a} : Set E) = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun _ ↦ le_reach fun x _ ↦
    ⟨a, by rw [nearestPoints_singleton]; exact mem_singleton a,
      fun y hy ↦ by rwa [nearestPoints_singleton] at hy⟩

end TauCeti
