/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Basic.Rel.Separated

/-!
# Existence of maximal separated covers

This file proves, via `SetRel.IsSeparated.exists_le_maximal` and
`Metric.IsCover.of_maximal_isSeparated`, that every subset `s` of a pseudo-emetric space admits an
`ε`-separated subset `N ⊆ s` which is also an `ε`-cover of `s`. This is the standard maximal
separated net ingredient used to construct dyadic systems on spaces of homogeneous type
(Christ 1990, Theorem 11; Hytönen–Kairema 2012, Theorem 2.2).

## Main results

* `TauCeti.Metric.exists_isSeparated_isCover`: every subset `s` of a pseudo-emetric space has a
  subset `N ⊆ s` that is both `ε`-separated and an `ε`-cover of `s`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open scoped NNReal

namespace TauCeti.Metric

variable {X : Type*} [PseudoEMetricSpace X]

/-- Every subset `s` of a pseudo-emetric space contains an `ε`-separated subset `N ⊆ s` that is
also an `ε`-cover of `s`. -/
theorem exists_isSeparated_isCover (ε : ℝ≥0) (s : Set X) :
    ∃ N ⊆ s, Metric.IsSeparated ε N ∧ Metric.IsCover ε s N := by
  obtain ⟨N, -, hmax⟩ :=
    (SetRel.IsSeparated.empty (R := {(x, y) : X × X | edist x y ≤ ε})).exists_le_maximal
      (Set.empty_subset s)
  have hmax' : Maximal (fun N ↦ N ⊆ s ∧ Metric.IsSeparated ε N) N := by
    simpa only [Metric.isSeparated_iff_setRelIsSeparated] using hmax
  exact ⟨N, hmax'.prop.1, hmax'.prop.2, Metric.IsCover.of_maximal_isSeparated hmax'⟩

end TauCeti.Metric
