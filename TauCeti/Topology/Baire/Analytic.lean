/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Baire.Envelope

/-!
# The Baire property of analytic and coanalytic sets

In any Hausdorff space — in particular, in any Polish space — every analytic set has the property
of Baire (`MeasureTheory.AnalyticSet.baireMeasurableSet`), and therefore so does every coanalytic
set (`MeasureTheory.AnalyticSet.baireMeasurableSet_of_compl`).

A nonempty analytic set is the range of a continuous map `f : (ℕ → ℕ) → X` from Baire space; the
range of `y ↦ (f y, y)` is closed in `X × (ℕ → ℕ)` as a continuous retract (with left inverse
`Prod.snd`), and its first projection is the range of `f`, to which
`IsClosed.baireMeasurableSet_image_fst` applies.

## Main results

* `MeasureTheory.AnalyticSet.baireMeasurableSet`: every analytic subset of a Hausdorff space has
  the Baire property.
* `MeasureTheory.AnalyticSet.baireMeasurableSet_of_compl`: every coanalytic subset of a Hausdorff
  space has the Baire property.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Theorem 2H.5.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 21.6.
-/

public section

open Set

namespace MeasureTheory

/-- **Lusin–Sierpiński / Nikodym theorem**: every analytic subset of a Hausdorff space has the
Baire property (Moschovakis DST 2H.5). -/
theorem AnalyticSet.baireMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    (hs : AnalyticSet s) : BaireMeasurableSet s := by
  by_cases hne : s.Nonempty
  · obtain ⟨f, hf, rfl⟩ := hs.exists_nat_nat_continuous_range_eq hne
    let g : (ℕ → ℕ) → X × (ℕ → ℕ) := fun y ↦ (f y, y)
    have hclosed : IsClosed (range g) :=
      Function.LeftInverse.isClosed_range (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
        (hf.prodMk continuous_id)
    simpa only [← range_comp, Function.comp_def, g] using hclosed.baireMeasurableSet_image_fst
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact isOpen_empty.baireMeasurableSet

/-- Every coanalytic subset of a Hausdorff space has the Baire property. -/
theorem AnalyticSet.baireMeasurableSet_of_compl {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : AnalyticSet sᶜ) : BaireMeasurableSet s :=
  hs.baireMeasurableSet.of_compl

end MeasureTheory
