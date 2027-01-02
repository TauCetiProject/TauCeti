/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.MengerOrder.Basic
import TauCeti.Topology.MengerOrder.LinearOrder

/-!
# The order of a point of the circle

Every point of the circle has order at most `2` in the sense of Menger, and not at most `1`. The
complement of a point of the circle is connected, so the order of a point of a compact, connected,
locally connected metric space can be larger than the number of components of its complement.

## Main results

* `Circle.hasMengerOrderLE_iff`: a point of the circle has order at most `n` if and only if `2 ≤ n`.
-/

public section

namespace TauCeti

/-- A point of the circle has order at most `n` if and only if `2 ≤ n`. -/
@[simp]
theorem _root_.Circle.hasMengerOrderLE_iff {z : Circle} {n : ℕ} :
    HasMengerOrderLE z n ↔ 2 ≤ n := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [isLocalHomeomorph_circleExp.hasMengerOrderLE_iff, hasMengerOrderLE_iff_two_le]

end TauCeti
