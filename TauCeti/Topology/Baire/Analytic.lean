/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Compactness.Lindelof
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Baire.Envelope

/-!
# The Baire property of analytic and coanalytic sets

In a hereditarily Lindelöf Hausdorff space — in particular, in any Polish space — every analytic
set has the property of Baire (`MeasureTheory.AnalyticSet.baireMeasurableSet`), and therefore so
does every coanalytic set (`MeasureTheory.AnalyticSet.baireMeasurableSet_of_compl`).

A nonempty analytic set is the range of a continuous map `f : (ℕ → ℕ) → X` from Baire space; its
graph `{(x, y) | x = f y}` is closed in `X × (ℕ → ℕ)` because `X` is Hausdorff, and its first
projection is the set itself, to which `IsClosed.baireMeasurableSet_image_fst` applies.

## Main results

* `MeasureTheory.AnalyticSet.baireMeasurableSet`: every analytic subset of a hereditarily Lindelöf
  Hausdorff space has the Baire property.
* `MeasureTheory.AnalyticSet.baireMeasurableSet_of_compl`: every coanalytic subset of a
  hereditarily Lindelöf Hausdorff space has the Baire property.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Theorem 2H.5.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 21.6.
-/

public section

open Set

namespace MeasureTheory

/-- **Lusin–Sierpiński / Nikodym theorem**: every analytic subset of a hereditarily Lindelöf
Hausdorff space has the Baire property (Moschovakis DST 2H.5). -/
theorem AnalyticSet.baireMeasurableSet {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [T2Space X] {s : Set X} (hs : AnalyticSet s) :
    BaireMeasurableSet s := by
  by_cases hne : s.Nonempty
  · obtain ⟨f, hf, rfl⟩ := hs.exists_nat_nat_continuous_range_eq hne
    let F : Set (X × (ℕ → ℕ)) := {p | p.1 = f p.2}
    have hF : IsClosed F := isClosed_eq continuous_fst (hf.comp continuous_snd)
    have hproj : Prod.fst '' F = range f := by
      ext x
      simp [F, eq_comm]
    rw [← hproj]
    exact hF.baireMeasurableSet_image_fst
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact isOpen_empty.baireMeasurableSet

/-- Every coanalytic subset of a hereditarily Lindelöf Hausdorff space has the Baire property. -/
theorem AnalyticSet.baireMeasurableSet_of_compl {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [T2Space X] {s : Set X} (hs : AnalyticSet sᶜ) :
    BaireMeasurableSet s :=
  hs.baireMeasurableSet.of_compl

end MeasureTheory
