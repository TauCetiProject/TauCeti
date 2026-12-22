/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Defs

/-!
# The extended pseudometric on a disjoint union

The disjoint union `Σ i, X i` of extended pseudometric spaces carries the extended pseudometric
that restricts to the distance of each `X i` and places two different summands at distance `∞`. It
is the largest extended pseudometric that restricts to the given distances. No boundedness or
choice of base points is needed, in contrast to the real-valued distance
`Metric.Sigma.metricSpace`.

## Main definitions

* `TauCeti.pseudoEMetricSpaceSigma`: the extended pseudometric on `Σ i, X i` in which different
  summands are at distance `∞`.

## Main statements

* `TauCeti.pseudoEMetricSpaceSigma_edist_mk_mk` and `TauCeti.pseudoEMetricSpaceSigma_edist_of_ne`:
  the distance inside one summand and between two different summands.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]

/-- The distance inside one summand of a disjoint union, equal to `∞` between two summands. -/
private def sigmaEDist (p q : Σ i, X i) : ℝ≥0∞ :=
  ⨅ h : p.1 = q.1, edist (h ▸ p.2) q.2

private theorem sigmaEDist_mk_mk (i : ι) (x x' : X i) :
    sigmaEDist (⟨i, x⟩ : Σ i, X i) ⟨i, x'⟩ = edist x x' := by
  simp [sigmaEDist]

private theorem sigmaEDist_of_ne {i j : ι} (hij : i ≠ j) (x : X i) (x' : X j) :
    sigmaEDist (⟨i, x⟩ : Σ i, X i) ⟨j, x'⟩ = ∞ := by
  simp [sigmaEDist, hij]

/-- The extended pseudometric on the disjoint union `Σ i, X i` that restricts to the distance of
each `X i` and places two different summands at distance `∞`. It is not an instance, since other
extended pseudometrics on a disjoint union, in which the summands are at finite distance, are also
in use. -/
@[instance_reducible]
def pseudoEMetricSpaceSigma : PseudoEMetricSpace (Σ i, X i) where
  edist := sigmaEDist
  edist_self p := (sigmaEDist_mk_mk p.1 p.2 p.2).trans (edist_self p.2)
  edist_comm := by
    rintro ⟨i, x⟩ ⟨j, x'⟩
    obtain rfl | hij := eq_or_ne i j
    · simp only [sigmaEDist_mk_mk, edist_comm]
    · rw [sigmaEDist_of_ne hij, sigmaEDist_of_ne hij.symm]
  edist_triangle := by
    rintro ⟨i, x⟩ ⟨j, x'⟩ ⟨k, x''⟩
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl | hik := eq_or_ne i k
      · simpa only [sigmaEDist_mk_mk] using edist_triangle x x' x''
      · simp [sigmaEDist_of_ne hik]
    · simp [sigmaEDist_of_ne hij]

/-- The extended pseudometric on a disjoint union restricts to the distance of each summand. -/
@[simp]
theorem pseudoEMetricSpaceSigma_edist_mk_mk (i : ι) (x x' : X i) :
    (pseudoEMetricSpaceSigma (X := X)).edist ⟨i, x⟩ ⟨i, x'⟩ = edist x x' :=
  sigmaEDist_mk_mk i x x'

/-- Two different summands of a disjoint union are at distance `∞`. -/
@[simp]
theorem pseudoEMetricSpaceSigma_edist_of_ne {i j : ι} (hij : i ≠ j) (x : X i) (x' : X j) :
    (pseudoEMetricSpaceSigma (X := X)).edist ⟨i, x⟩ ⟨j, x'⟩ = ∞ :=
  sigmaEDist_of_ne hij x x'

end TauCeti
