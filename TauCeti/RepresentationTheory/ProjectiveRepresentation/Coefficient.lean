/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary

/-!
# Integrability of the coefficients of a projective unitary lift

The coefficient `x ↦ ⟪D x v, u⟫` of a projective unitary lift `D` is continuous and bounded by
`‖v‖ ‖u‖`. For a finite measure it therefore lies in every `Lᵖ`. On a one-dimensional space its norm
is constant, so a coefficient of two nonzero vectors lies in `Lᵖ` with `p < ∞` only for a finite
measure. This excludes left Haar measure on a noncompact locally compact group.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure G} {p : ℝ≥0∞}

/-- For a finite measure, every coefficient of a lift is in `Lᵖ` for every exponent. -/
theorem memLp_inner_of_isFiniteMeasure (D : ProjectiveUnitaryLift G H) (μ : Measure G)
    [IsFiniteMeasure μ] (v u : H) : MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  refine MemLp.of_bound ((D.continuous_apply v).inner continuous_const).aestronglyMeasurable
    (‖v‖ * ‖u‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using norm_inner_le_norm (𝕜 := ℂ) (D x v) u

/-- On a one-dimensional space, a coefficient of two nonzero vectors is in `Lᵖ` for a finite
exponent `p` exactly when the measure is finite. -/
theorem memLp_inner_iff_measure_univ_lt_top (D : ProjectiveUnitaryLift G H)
    (hH : Module.finrank ℂ H = 1) (hp : p ≠ ∞) {v u : H} (hv : v ≠ 0) (hu : u ≠ 0) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ ↔ μ Set.univ < ∞ := by
  have hnorm (x : G) : ‖⟪D x v, u⟫_ℂ‖ = ‖‖u‖ * ‖v‖‖ := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hH hu (D x v)
    have h : ‖⟪u, D x v⟫_ℂ‖ = ‖u‖ * ‖D x v‖ ↔ u = 0 ∨ ∃ c : ℂ, D x v = c • u :=
      (norm_inner_eq_norm_tfae ℂ u (D x v)).out 1 3
    rw [norm_inner_symm, h.2 (.inr ⟨c, hc.symm⟩)]
    simp
  rw [memLp_congr_norm ((D.continuous_apply v).inner continuous_const).aestronglyMeasurable
    aestronglyMeasurable_const (.of_forall hnorm), memLp_const_iff hp]
  simp [hv, hu]

/-- On a noncompact locally compact group, let `μ` be left invariant and positive on nonempty open
sets, for example a left Haar measure. Then a one-dimensional lift has no coefficient of two nonzero
vectors in `Lᵖ(μ)` for a finite exponent `p`. -/
theorem not_memLp_inner_of_noncompactSpace [IsTopologicalGroup G] [BorelSpace G]
    [WeaklyLocallyCompactSpace G] [NoncompactSpace G] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]
    (D : ProjectiveUnitaryLift G H) (hH : Module.finrank ℂ H = 1) (hp : p ≠ ∞) {v u : H}
    (hv : v ≠ 0) (hu : u ≠ 0) : ¬ MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  rw [D.memLp_inner_iff_measure_univ_lt_top hH hp hv hu, measure_univ_of_isMulLeftInvariant μ]
  exact lt_irrefl _

end TauCeti.ProjectiveUnitaryLift
