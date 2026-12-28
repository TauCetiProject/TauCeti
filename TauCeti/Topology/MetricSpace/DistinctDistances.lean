/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Sym.Card
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Distinct distances and equal-distance quadruples

For a finite set `P` of `N` points, `P.distinctDistances` records the distances between
distinct points. It is empty exactly when `N ≤ 1`, has at most `N choose 2` elements, grows
with `P`, and is preserved by isometries. The ordered quadruples `(p, q, r, s)` in
`P.distanceQuadruples` satisfy `p ≠ q` and `dist p q = dist r s`. In a metric space the
common distance is nonzero, so `r ≠ s` follows.

`Finset.sq_le_card_distinctDistances_mul_card_distanceQuadruples` bounds `(N² − N)²`
by the product of the two cardinalities for any distance function. For `N ≥ 2`, an upper
bound on the number of quadruples thus gives a lower bound on the number of distances.

For a map `g`, `P.motionCount g` is the number of points of `P` that `g` maps into `P`. If `g` is an
isometry and this number is `m`, then `g` carries `(p, q)` to `(r, s)` for exactly `m (m - 1)` of
the quadruples (`Finset.card_filter_isometry_eq`).

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, Lemmas 2.1 and 2.4.
-/

public section

namespace Finset

section Dist

variable {α : Type*} [Dist α]

/-- The distances attained by ordered pairs of distinct points of `P`. -/
noncomputable def distinctDistances (P : Finset α) : Finset ℝ :=
  P.offDiag.image (Function.uncurry dist)

/-- The set of distances is the image of the off-diagonal under `dist`. -/
theorem distinctDistances_def (P : Finset α) :
    P.distinctDistances = P.offDiag.image (Function.uncurry dist) := (rfl)

/-- A distance belongs to `P.distinctDistances` exactly when two distinct points realize it. -/
@[simp, grind =]
theorem mem_distinctDistances {P : Finset α} {d : ℝ} :
    d ∈ P.distinctDistances ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q = d := by
  simp [distinctDistances_def, and_assoc]

/-- The distance between two distinct points of `P` belongs to `P.distinctDistances`. -/
theorem dist_mem_distinctDistances {P : Finset α} {p q : α} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) : dist p q ∈ P.distinctDistances :=
  mem_distinctDistances.2 ⟨p, hp, q, hq, hpq, rfl⟩

/-- The empty set determines no distances. -/
@[simp]
theorem distinctDistances_empty : (∅ : Finset α).distinctDistances = ∅ := by
  simp [distinctDistances_def]

/-- A single point determines no distances. -/
@[simp]
theorem distinctDistances_singleton (a : α) : ({a} : Finset α).distinctDistances = ∅ := by
  simp [distinctDistances_def]

/-- A finite set has no distances between distinct points exactly when it has at most one
point. -/
@[simp]
theorem distinctDistances_eq_empty_iff {P : Finset α} :
    P.distinctDistances = ∅ ↔ P.card ≤ 1 := by
  simp only [eq_empty_iff_forall_notMem, mem_distinctDistances, card_le_one]
  grind

/-- A finite set has a distance between distinct points exactly when it has at least two
points. -/
@[simp]
theorem distinctDistances_nonempty_iff {P : Finset α} :
    P.distinctDistances.Nonempty ↔ 1 < P.card := by
  rw [← not_le, ← distinctDistances_eq_empty_iff, ← ne_eq, ne_empty_iff_nonempty]

/-- Adding points can only add distances. -/
@[gcongr, mono]
theorem distinctDistances_mono : Monotone (distinctDistances : Finset α → Finset ℝ) :=
  fun _ _ h ↦ image_subset_image (offDiag_mono h)

open scoped Classical in
/-- Ordered quadruples `(p, q, r, s)` in `P` with `p ≠ q` and `dist p q = dist r s`. -/
noncomputable def distanceQuadruples (P : Finset α) : Finset (α × α × α × α) :=
  {x ∈ P ×ˢ P ×ˢ P ×ˢ P | x.1 ≠ x.2.1 ∧ dist x.1 x.2.1 = dist x.2.2.1 x.2.2.2}

open scoped Classical in
/-- The quadruples as a filter of the fourth Cartesian power of `P`. -/
theorem distanceQuadruples_def (P : Finset α) :
    P.distanceQuadruples =
      {x ∈ P ×ˢ P ×ˢ P ×ˢ P | x.1 ≠ x.2.1 ∧ dist x.1 x.2.1 = dist x.2.2.1 x.2.2.2} := (rfl)

/-- Membership in the set of equal-distance quadruples, in terms of the four points. -/
@[simp, grind =]
theorem mem_distanceQuadruples {P : Finset α} {x : α × α × α × α} :
    x ∈ P.distanceQuadruples ↔
      x.1 ∈ P ∧ x.2.1 ∈ P ∧ x.2.2.1 ∈ P ∧ x.2.2.2 ∈ P ∧
      x.1 ≠ x.2.1 ∧ dist x.1 x.2.1 = dist x.2.2.1 x.2.2.2 := by
  simp [distanceQuadruples_def, and_assoc]

/-- **Guth–Katz inequality**. The square of the number of ordered pairs of distinct points
is at most the number of distinct distances times the number of equal-distance quadruples. -/
theorem sq_le_card_distinctDistances_mul_card_distanceQuadruples (P : Finset α) :
    (P.card ^ 2 - P.card) ^ 2 ≤ P.distinctDistances.card * P.distanceQuadruples.card := by
  rw [sq P.card, ← offDiag_card, distinctDistances_def]
  refine (P.offDiag.card_sq_le_card_mul_card_filter_eq (Function.uncurry dist)
    (fun _ ↦ mem_image_of_mem _)).trans (Nat.mul_le_mul_left _ ?_)
  -- Reassociate the two ordered pairs. The second pair may be diagonal in the target.
  refine card_le_card_of_injOn (Equiv.prodAssoc α α (α × α)) ?_ (Equiv.injective _).injOn
  grind [Set.MapsTo, Function.uncurry_def]

end Dist

section MotionCount

variable {α : Type*}

/-- The number of points of `P` that `g` maps into `P`. -/
noncomputable def motionCount (P : Finset α) (g : α → α) : ℕ :=
  {p | p ∈ P ∧ g p ∈ P}.ncard

/-- `motionCount P g` is the size of the filter of `P` by `g p ∈ P`, for any decidability. -/
theorem motionCount_eq_card_filter (P : Finset α) (g : α → α) [DecidablePred fun p ↦ g p ∈ P] :
    P.motionCount g = #{p ∈ P | g p ∈ P} := by
  rw [motionCount, ← Set.ncard_coe_finset, coe_filter]

/-- A map carries at most `#P` points of `P` into `P`. -/
theorem motionCount_le_card (P : Finset α) (g : α → α) : P.motionCount g ≤ #P := by
  classical
  exact (motionCount_eq_card_filter P g).trans_le (card_filter_le _ _)

/-- The identity carries all points of `P` into `P`. -/
@[simp]
theorem motionCount_id (P : Finset α) : P.motionCount id = #P := by
  classical
  simp [motionCount_eq_card_filter]

end MotionCount

section PseudoMetric

variable {α : Type*} [PseudoMetricSpace α]

/-- A set of `N` points determines at most `N choose 2` distances, one for each unordered pair
of distinct points. -/
theorem card_distinctDistances_le (P : Finset α) :
    P.distinctDistances.card ≤ P.card.choose 2 := by
  classical
  -- The distance of an ordered pair only depends on the underlying unordered pair.
  have h : P.distinctDistances = (P.offDiag.image Sym2.mk.uncurry).image
      (Sym2.lift ⟨dist, fun _ _ ↦ dist_comm _ _⟩) := by
    rw [distinctDistances_def, image_image]
    exact image_congr fun x _ ↦ by simp [Function.uncurry_def]
  rw [h, ← Sym2.card_image_offDiag P]
  exact card_image_le

/-- **Guth–Katz, Lemma 2.4**, for any isometry. An isometry that maps `m` points of `P` into `P`
carries the first pair to the second pair of exactly `m (m - 1)` equal-distance quadruples. -/
theorem card_filter_isometry_eq (P : Finset α) {g : α → α} (hg : Isometry g)
    [DecidablePred fun x : α × α × α × α ↦ g x.1 = x.2.2.1 ∧ g x.2.1 = x.2.2.2] :
    #{x ∈ P.distanceQuadruples | g x.1 = x.2.2.1 ∧ g x.2.1 = x.2.2.2} =
      P.motionCount g * (P.motionCount g - 1) := by
  classical
  rw [motionCount_eq_card_filter, Nat.mul_sub_one, ← offDiag_card]
  symm
  refine card_bij (fun x _ ↦ (x.1, x.2, g x.1, g x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_offDiag, mem_filter] at hx
    simp only [mem_filter, mem_distanceQuadruples, hg.dist_eq, and_true]
    exact ⟨hx.1.1, hx.2.1.1, hx.1.2, hx.2.1.2, hx.2.2⟩
  · rintro ⟨p, q⟩ - ⟨p', q'⟩ - h
    simp_all
  · rintro ⟨p, q, r, s⟩ hx
    simp only [mem_filter, mem_distanceQuadruples] at hx
    obtain ⟨⟨hp, hq, hr, hs, hpq, -⟩, rfl, rfl⟩ := hx
    exact ⟨(p, q), by simp only [mem_offDiag, mem_filter]; exact ⟨⟨hp, hr⟩, ⟨hq, hs⟩, hpq⟩, rfl⟩

end PseudoMetric

section Metric

variable {α : Type*} [MetricSpace α]

/-- In a metric space, every distance between distinct points is positive. -/
theorem pos_of_mem_distinctDistances {P : Finset α} {d : ℝ}
    (hd : d ∈ P.distinctDistances) : 0 < d := by
  obtain ⟨p, -, q, -, hpq, rfl⟩ := mem_distinctDistances.1 hd
  exact dist_pos.2 hpq

end Metric

end Finset

namespace Isometry

variable {α β : Type*} [MetricSpace α] [PseudoMetricSpace β] [DecidableEq β] {f : α → β}

/-- An isometry preserves the set of distances between distinct points of a finite set. -/
theorem distinctDistances_image (hf : Isometry f) (P : Finset α) :
    (P.image f).distinctDistances = P.distinctDistances := by
  ext d
  simp [hf.dist_eq, hf.injective.ne_iff]

end Isometry

