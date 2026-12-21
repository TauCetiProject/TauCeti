/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Family

/-!
# Suprema of families of ordinals

`Ordinal.lift` commutes with the supremum of a family of ordinals bounded above, as
`Cardinal.lift_iSup` does for cardinals. The supremum of a strictly increasing family without a
last index is a limit ordinal.

## Main results

* `TauCeti.Ordinal.lift_iSup`: the lift of a bounded supremum is the supremum of the lifts.
* `TauCeti.Ordinal.isSuccLimit_iSup_of_strictMono`: the supremum of a strictly increasing family
  without a last index is a limit.
-/

public section

universe u v w

namespace TauCeti

namespace Ordinal

/-- **`Ordinal.lift` commutes with a bounded supremum**: the lift of the supremum of a family of
ordinals bounded above is the supremum of the lifts. -/
theorem lift_iSup {β : Type w} {f : β → _root_.Ordinal.{u}} (hf : BddAbove (Set.range f)) :
    _root_.Ordinal.lift.{v} (⨆ i, f i) = ⨆ i, _root_.Ordinal.lift.{v} (f i) := by
  -- Normality of the lift gives this over a nonempty index type; over an empty one both sides
  -- are `0`.
  rcases isEmpty_or_nonempty β with _ | _
  · simp
  · exact _root_.Ordinal.liftInitialSeg.isNormal.leftOrdContinuous.map_ciSup hf

/-- **The supremum of a strictly increasing family of ordinals is a limit**, when the index type is
nonempty and has no maximal element. -/
theorem isSuccLimit_iSup_of_strictMono {ι : Type w} [Preorder ι] [NoMaxOrder ι] [Nonempty ι]
    [Small.{u} ι] {f : ι → _root_.Ordinal.{u}} (hf : StrictMono f) :
    Order.IsSuccLimit (⨆ i, f i) := by
  refine (isLUB_ciSup (f := f) _root_.Ordinal.bddAbove_of_small).isSuccLimit_of_notMem
    (Set.range_nonempty f) ?_
  -- the supremum is not attained: a later index has a larger value
  rintro ⟨i, hi⟩
  obtain ⟨j, hij⟩ := exists_gt i
  exact ((hf hij).trans_le (_root_.Ordinal.le_iSup f j)).ne hi

end Ordinal

end TauCeti
