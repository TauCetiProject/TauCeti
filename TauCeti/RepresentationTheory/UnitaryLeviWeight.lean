/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic

/-!
# Unitary Levi weight rows

Using integer lists, `unitaryLeviWeight` forms the unitary weight row from the rows
at a chosen embedding and its conjugate, as in Allen et al., *Potential automorphy
over CM fields*, §2.2.1, equation (2.2.2).
The entry and recovery formulas use the length of the conjugate row as the split
point, so they also apply when the input rows have different lengths.
-/

public section

namespace TauCeti

/-- The unitary row consists of the negated reverse of `conjugate`, followed by `chosen`. -/
def unitaryLeviWeight (chosen conjugate : List ℤ) : List ℤ :=
  (conjugate.reverse.map fun x => -x) ++ chosen

/-- The length of `unitaryLeviWeight` is the sum of the two Levi row lengths. -/
@[simp]
theorem length_unitaryLeviWeight (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).length = conjugate.length + chosen.length := by
  simp only [unitaryLeviWeight, List.length_append, List.length_map, List.length_reverse]

/-- The zero-based entry in the first block of `unitaryLeviWeight` is the negated
entry at the opposite end of the conjugate row. -/
@[simp]
theorem getElem_unitaryLeviWeight_left (chosen conjugate : List ℤ) {i : ℕ}
    (hi : i < conjugate.length) :
    (unitaryLeviWeight chosen conjugate)[i]'(by rw [length_unitaryLeviWeight]; lia) =
      -conjugate[conjugate.length - 1 - i]'(by lia) := by
  have h : i < (conjugate.reverse.map (fun x => -x)).length := by
    simpa only [List.length_map, List.length_reverse] using hi
  simp only [unitaryLeviWeight, List.getElem_append_left h, List.getElem_map,
    List.getElem_reverse]

/-- The entry at offset `i` in the second block of `unitaryLeviWeight` is entry `i`
of the chosen row. -/
@[simp]
theorem getElem_unitaryLeviWeight_right (chosen conjugate : List ℤ) {i : ℕ}
    (hi : i < chosen.length) :
    (unitaryLeviWeight chosen conjugate)[conjugate.length + i]'(by
      rw [length_unitaryLeviWeight]
      lia) = chosen[i] := by
  have h : (conjugate.reverse.map (fun x => -x)).length ≤ conjugate.length + i := by
    simpa only [List.length_map, List.length_reverse] using Nat.le_add_right conjugate.length i
  simp only [unitaryLeviWeight, List.getElem_append_right h, List.length_map,
    List.length_reverse, Nat.add_sub_cancel_left]

/-- Negating and reversing the first block of `unitaryLeviWeight` recovers the conjugate row. -/
@[simp]
theorem unitaryLeviWeight_recoverLeft (chosen conjugate : List ℤ) :
    (((unitaryLeviWeight chosen conjugate).map fun x => -x).take conjugate.length).reverse =
      conjugate := by
  simp only [unitaryLeviWeight, List.map_append, List.map_map, Function.comp_def, Int.neg_neg,
    List.map_id_fun', id_eq, List.take_left' List.length_reverse, List.reverse_reverse]

/-- Dropping the first block of `unitaryLeviWeight` recovers the chosen row. -/
@[simp]
theorem unitaryLeviWeight_recoverRight (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).drop conjugate.length = chosen := by
  have h : (conjugate.reverse.map (fun x => -x)).length = conjugate.length :=
    (List.length_map ..).trans List.length_reverse
  rw [unitaryLeviWeight, List.drop_left' h]

end TauCeti
