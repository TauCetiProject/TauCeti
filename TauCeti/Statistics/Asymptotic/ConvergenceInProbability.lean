/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence in probability on varying spaces

`TauCeti.TendstoInProbability` uses outer measures of deviation sets to express convergence
to a constant along a filter when the domain can vary with the index.
`TauCeti.tendstoInProbability_iff_tendstoInMeasure` specializes it to a fixed measure using
Mathlib's `MeasureTheory.tendstoInMeasure_iff_dist`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- `X` converges in probability to `c` along `l` if, for each positive threshold, the outer
measure under `μ i` of deviations at least that large tends to zero. No measurability of `X i`
is required. -/
def TendstoInProbability {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι)
    (c : E) : Prop :=
  ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0)

/-- The deviation-set criterion for `TendstoInProbability`, with positive real thresholds.
This is not a `simp` rule: expanding it would hide the convergence predicate behind quantifiers. -/
theorem TendstoInProbability.iff_dist {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι)
    (c : E) :
    TendstoInProbability μ X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := Iff.rfl

/-- For a fixed measure `μ` and a pseudometric codomain, `TendstoInProbability` is Mathlib's
`TendstoInMeasure` to the constant function. Finiteness of `μ` is not required. -/
@[simp]
theorem tendstoInProbability_iff_tendstoInMeasure {ι Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {c : E} :
    TendstoInProbability (fun _ ↦ μ) X l c ↔ TendstoInMeasure μ X l (fun _ ↦ c) := by
  rw [TendstoInProbability.iff_dist, tendstoInMeasure_iff_dist]

end TauCeti
