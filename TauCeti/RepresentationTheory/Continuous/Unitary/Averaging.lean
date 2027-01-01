/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Integral.Pettis.Reflexive

/-!
# Weak averages of unitary orbits

Continuous unitary orbits in a Hilbert space are Pettis integrable for finite measures,
without any separability assumption.
-/

public section

open MeasureTheory TauCeti

namespace ContRepresentation

namespace IsUnitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {ξ : V}

/-- Every continuous unitary orbit is weakly integrable for a finite measure. -/
theorem weaklyIntegrable_orbit (hπ : π.IsUnitary) (hc : Continuous fun g ↦ π g ξ) :
    WeaklyIntegrable 𝕜 (fun g ↦ π g ξ) μ := by
  refine .of_bound (fun f ↦ (f.continuous.comp hc).measurable.aestronglyMeasurable) ‖ξ‖ ?_
  exact .of_forall fun g ↦ (hπ.norm_map g ξ).le

/-- In a Hilbert space the weak integral of a continuous unitary orbit is represented
by a vector for every finite measure and all its restrictions. -/
theorem pettisIntegrable_orbit [CompleteSpace V] (hπ : π.IsUnitary)
    (hc : Continuous fun g ↦ π g ξ) : PettisIntegrable 𝕜 (fun g ↦ π g ξ) μ :=
  pettisIntegrable_of_surjective_inclusionInDoubleDual
    surjective_inclusionInDoubleDual_of_innerProductSpace (hπ.weaklyIntegrable_orbit hc)

end IsUnitary

end ContRepresentation
