/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Integral.Pettis.Reflexive

/-!
# Weak averages of unitary orbits

Continuous unitary orbits in a Hilbert space are Pettis integrable for finite measures,
without any separability assumption. Left invariant measures give fixed vectors.
-/

public section

open InnerProductSpace MeasureTheory TauCeti

namespace ContRepresentation

/-- The Pettis average of an orbit for a left invariant measure is fixed. As for the
Bochner average, this includes the zero value assigned to a nonintegrable orbit. -/
theorem pettisIntegral_apply_mem_invariants {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (π : ContRepresentation 𝕜 G V) (ξ : V) :
    pettisIntegral 𝕜 μ (fun g ↦ π g ξ) ∈ π.invariants := by
  by_cases h : PettisIntegrable 𝕜 (fun g ↦ π g ξ) μ
  · intro g
    refine (h.pettisIntegral_eq_iff.2 fun f ↦ ?_).symm
    simpa only [ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp] using
      (h.strongDual_apply_pettisIntegral (f.comp (π g))).trans
        (by simpa only [ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp] using
          integral_mul_left_eq_self (μ := μ) (fun k ↦ f (π k ξ)) g)
  · rw [pettisIntegral_undef h]
    exact Submodule.zero_mem _

namespace IsUnitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {ξ : V}

/-- Every continuous unitary orbit is weakly integrable for a finite measure. -/
theorem weaklyIntegrable_orbit (hπ : π.IsUnitary) (hc : Continuous fun g ↦ π g ξ) :
    WeaklyIntegrable 𝕜 (fun g ↦ π g ξ) μ := by
  refine weaklyIntegrable_iff.2 fun f ↦ ?_
  refine .of_bound (f.continuous.comp hc).measurable.aestronglyMeasurable (‖f‖ * ‖ξ‖)
    (.of_forall fun g ↦ ?_)
  simpa only [hπ.norm_map] using f.le_opNorm (π g ξ)

/-- In a Hilbert space the weak integral of a continuous unitary orbit is represented
by a vector for every finite measure and all its restrictions. -/
theorem pettisIntegrable_orbit [CompleteSpace V] (hπ : π.IsUnitary)
    (hc : Continuous fun g ↦ π g ξ) : PettisIntegrable 𝕜 (fun g ↦ π g ξ) μ :=
  pettisIntegrable_of_surjective_inclusionInDoubleDual
    surjective_inclusionInDoubleDual_of_innerProductSpace (hπ.weaklyIntegrable_orbit hc)

/-- Pairing the Pettis average of a continuous unitary orbit with a vector integrates
the corresponding matrix coefficient. -/
theorem inner_pettisIntegral_orbit [CompleteSpace V] (hπ : π.IsUnitary)
    (hc : Continuous fun g ↦ π g ξ) (u : V) :
    ⟪u, pettisIntegral 𝕜 μ (fun g ↦ π g ξ)⟫_𝕜 = ∫ g, ⟪u, π g ξ⟫_𝕜 ∂μ :=
  (hπ.pettisIntegrable_orbit hc).strongDual_apply_pettisIntegral (innerSL 𝕜 u)

end IsUnitary

end ContRepresentation
