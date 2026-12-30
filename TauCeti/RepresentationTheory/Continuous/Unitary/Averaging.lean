/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator

/-!
# Weak averages of unitary orbits

A finite measure on a subgroup gives a weak orbit average without any separability
assumption on the Hilbert space. Integrate the scalar coefficients and apply Fréchet–Riesz.
-/

public section

open InnerProductSpace MeasureTheory

namespace ContRepresentation.IsUnitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {K : Subgroup G} {ν : Measure K}
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- A vector with continuous orbit under `K` has a weak average for every finite measure on
`K`. Pairing the average with any vector integrates the corresponding matrix coefficient. -/
theorem exists_forall_inner_eq_integral [CompleteSpace V] [IsFiniteMeasure ν]
    (hπ : π.IsUnitary) {ξ : V} (hc : Continuous fun k : K ↦ π k ξ) :
    ∃ z : V, ∀ u, ⟪u, z⟫_𝕜 = ∫ k : K, ⟪u, π k ξ⟫_𝕜 ∂ν := by
  have hint (u : V) : Integrable (fun k : K ↦ ⟪π k ξ, u⟫_𝕜) ν :=
    .of_bound (hc.inner continuous_const).measurable.aestronglyMeasurable (‖ξ‖ * ‖u‖)
      (.of_forall fun k ↦ hπ.norm_inner_map_le _ _ _)
  obtain ⟨ℓ, hℓ⟩ := ContinuousLinearMap.exists_apply_eq_integral
    (F := fun k : K ↦ innerSL 𝕜 (π k ξ)) hint
  refine ⟨(toDual 𝕜 V).symm ℓ, fun u ↦ ?_⟩
  rw [← inner_conj_symm, toDual_symm_apply, hℓ]
  refine (integral_conj (f := fun k : K ↦ ⟪π k ξ, u⟫_𝕜)).symm.trans ?_
  simp only [inner_conj_symm]

end ContRepresentation.IsUnitary
