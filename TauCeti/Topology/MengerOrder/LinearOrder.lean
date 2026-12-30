/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.MengerOrder.Basic

/-!
# The order of a point of a linearly ordered space

In a linear order with the order topology every point has order at most `2` in the sense of Menger,
and a least or greatest element has order at most `1`. If the space is connected, for instance if
the order is dense and conditionally complete, there are no other points of order at most `1`. In
the unit interval, these are the two ends.

## Main results

* `TauCeti.hasMengerOrderLE_two`: every point of a linearly ordered space has order at most `2`.
* `IsMin.hasMengerOrderLE_one`, `IsMax.hasMengerOrderLE_one`: a least or greatest element of a
  linearly ordered space has order at most `1`.
* `TauCeti.HasMengerOrderLE.two_le`: in a preconnected linearly ordered space, if any other point
  has order at most `n`, then `2 ≤ n`.
* `TauCeti.hasMengerOrderLE_one_iff_isMin_or_isMax`: in such a space, the points of order at most
  `1` are the least and the greatest element.
* `TauCeti.hasMengerOrderLE_iff_two_le`: in such a space without a least and a greatest element, a
  point has order at most `n` if and only if `2 ≤ n`.
* `unitInterval.hasMengerOrderLE_one_iff`: the points of order at most `1` of the unit interval are
  `0` and `1`.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

section LinearOrder

variable [LinearOrder X] [OrderTopology X]

/-- In a linearly ordered space, a least element has order at most `1`. -/
@[to_dual /-- In a linearly ordered space, a greatest element has order at most `1`. -/]
theorem _root_.IsMin.hasMengerOrderLE_one (hx : IsMin x) : HasMengerOrderLE x 1 := by
  rw [hasMengerOrderLE_iff]
  intro w hw
  by_cases h : ∃ b, x < b
  · obtain ⟨b, hxb, hbw⟩ := exists_Ico_subset_of_mem_nhds hw h
    refine ⟨Iio b, fun y hy ↦ hbw ⟨hx.isBot y, hy⟩, isOpen_Iio, hxb, ?_⟩
    rw [← compl_Ici, frontier_compl, Nat.cast_one, ← encard_singleton b]
    exact encard_le_encard (frontier_Ici_subset b)
  · have hy (y : X) : y = x := (le_of_not_gt fun hy ↦ h ⟨y, hy⟩).antisymm (hx.isBot y)
    exact ⟨univ, fun y _ ↦ hy y ▸ mem_of_mem_nhds hw, isOpen_univ, mem_univ x, by simp⟩

/-- Every point of a linearly ordered space has order at most `2`. -/
@[simp]
theorem hasMengerOrderLE_two (x : X) : HasMengerOrderLE x 2 := by
  by_cases hmin : IsMin x
  · exact hmin.hasMengerOrderLE_one.mono one_le_two
  by_cases hmax : IsMax x
  · exact hmax.hasMengerOrderLE_one.mono one_le_two
  rw [(nhds_basis_Ioo' (not_isMin_iff.1 hmin) (not_isMax_iff.1 hmax)).hasMengerOrderLE_iff]
  rintro ⟨a, b⟩ ⟨hax, hxb⟩
  refine ⟨Ioo a b, Subset.rfl, isOpen_Ioo, ⟨hax, hxb⟩, ?_⟩
  have hab : a < b := hax.trans hxb
  rw [isOpen_Ioo.frontier_eq, Nat.cast_ofNat, ← encard_pair hab.ne, ← Icc_sdiff_Ioo_same hab.le]
  exact encard_le_encard
    (sdiff_subset_sdiff_left (closure_minimal Ioo_subset_Icc_self isClosed_Icc))

end LinearOrder

section PreconnectedSpace

variable [LinearOrder X] [PreconnectedSpace X]

/-- In a preconnected space with a closed linear order, if a point that is neither the least nor the
greatest element has order at most `n`, then `2 ≤ n`. -/
theorem HasMengerOrderLE.two_le [OrderClosedTopology X] (h : HasMengerOrderLE x n)
    (hmin : ¬ IsMin x) (hmax : ¬ IsMax x) : 2 ≤ n := by
  -- The two closed rays of `x` are retracts of the space, and they meet only in `x`.
  have hIci : IsPreconnected (Ici x) := by
    have hr : range (max x) = Ici x :=
      (range_subset_iff.2 (le_max_left x)).antisymm fun y hy ↦ ⟨y, max_eq_right hy⟩
    exact hr ▸ isPreconnected_range (continuous_const.max continuous_id)
  have hIic : IsPreconnected (Iic x) := by
    have hr : range (min x) = Iic x :=
      (range_subset_iff.2 (min_le_left x)).antisymm fun y hy ↦ ⟨y, min_eq_right hy⟩
    exact hr ▸ isPreconnected_range (continuous_const.min continuous_id)
  have hcard : ENat.card Bool ≤ n := by
    refine h.enatCard_le (c := fun i ↦ bif i then Iic x else Ici x) ?_ ?_ ?_ ?_
    · exact Bool.forall_bool.2 ⟨hIci, hIic⟩
    · exact fun i ↦ subset_closure (by cases i <;> simp)
    · obtain ⟨a, ha⟩ := not_isMin_iff.1 hmin
      obtain ⟨b, hb⟩ := not_isMax_iff.1 hmax
      exact Bool.forall_bool.2 ⟨⟨b, hb.le, hb.ne'⟩, ⟨a, ha.le, ha.ne⟩⟩
    · have hray : Ici x ∩ Iic x ⊆ {x} := by rw [Ici_inter_Iic, Icc_self]
      rintro (_ | _) (_ | _) hij
      exacts [absurd rfl hij, hray, inter_comm (Ici x) _ ▸ hray, absurd rfl hij]
  simpa using hcard

/-- In a preconnected linearly ordered space, the points of order at most `1` are the least and the
greatest element, if there are any. -/
theorem hasMengerOrderLE_one_iff_isMin_or_isMax [OrderTopology X] :
    HasMengerOrderLE x 1 ↔ IsMin x ∨ IsMax x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsMin.hasMengerOrderLE_one IsMax.hasMengerOrderLE_one⟩
  by_contra! hx
  exact absurd (h.two_le hx.1 hx.2) (by simp)

/-- In a preconnected linearly ordered space without a least and a greatest element, for instance in
`ℝ`, a point has order at most `n` if and only if `2 ≤ n`. -/
@[simp]
theorem hasMengerOrderLE_iff_two_le [OrderTopology X] [NoMinOrder X] [NoMaxOrder X] :
    HasMengerOrderLE x n ↔ 2 ≤ n :=
  ⟨fun h ↦ h.two_le (not_isMin x) (not_isMax x), (hasMengerOrderLE_two x).mono⟩

end PreconnectedSpace

/-- The points of order at most `1` of the unit interval are its ends. -/
@[simp]
theorem _root_.unitInterval.hasMengerOrderLE_one_iff {t : unitInterval} :
    HasMengerOrderLE t 1 ↔ t = 0 ∨ t = 1 := by
  rw [hasMengerOrderLE_one_iff_isMin_or_isMax, IsBot.isMin_iff fun _ ↦ unitInterval.nonneg',
    IsTop.isMax_iff fun _ ↦ unitInterval.le_one']

end TauCeti
