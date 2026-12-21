/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Distinct distances and equal-distance quadruples

For a finite set `P` of `N` points, `P.distinctDistances` records the distances between
distinct points. The ordered quadruples `(p, q, r, s)` in `P.distanceQuadruples` satisfy
`p ≠ q` and `dist p q = dist r s`. In a metric space the common distance is nonzero,
so `r ≠ s` follows.

`Finset.sq_le_card_distinctDistances_mul_card_distanceQuadruples` bounds `(N² − N)²`
by the product of the two cardinalities for any distance function. For `N ≥ 2`, an upper
bound on the number of quadruples thus gives a lower bound on the number of distances.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, Lemma 2.1.
-/

public section

namespace Finset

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

end Finset
