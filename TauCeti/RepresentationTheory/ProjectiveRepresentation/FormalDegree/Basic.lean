/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Formal degree of a projective unitary lift

A positive degree `d` divides the product of the squared norms in the integral of each
squared coefficient. The coefficient `⟪D x v, u⟫` is linear in `u`. Its norm is unchanged
by rephasing the lift. Scaling the measure by `c > 0` replaces `d` by `d / c`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Formal degree relative to a specified measure, with the same normalization as
`ContRepresentation.HasFormalDegree`. -/
@[mk_iff]
structure HasFormalDegree (D : ProjectiveUnitaryLift G H) (μ : Measure G) (d : ℝ) : Prop where
  /-- The formal degree is strictly positive. -/
  pos : 0 < d
  /-- The energy identity for each window `v` and signal `u`. -/
  lintegral_enorm_inner_sq (v u : H) :
    ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2 / d)

variable {D : ProjectiveUnitaryLift G H} {μ : Measure G} {d d' : ℝ}

/-- A lift with a formal degree has square-integrable coefficients. -/
theorem HasFormalDegree.memLp_inner [OpensMeasurableSpace G]
    (hd : D.HasFormalDegree μ d) (v u : H) : MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  have hm : Continuous (fun x ↦ ⟪D x v, u⟫_ℂ) := (D.continuous_apply v).inner continuous_const
  rw [hm.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top,
    hd.lintegral_enorm_inner_sq]
  exact ENNReal.ofReal_lt_top

/-- For a finite measure, the uniform coefficient bound gives membership in every Lᵖ. -/
theorem memLp_inner_of_isFiniteMeasure (D : ProjectiveUnitaryLift G H) (μ : Measure G)
    [IsFiniteMeasure μ] [OpensMeasurableSpace G] {p : ℝ≥0∞} (v u : H) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  refine MemLp.of_bound ((D.continuous_apply v).inner continuous_const).aestronglyMeasurable
    (‖v‖ * ‖u‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using norm_inner_le_norm (𝕜 := ℂ) (D x v) u

/-- A single nonzero diagonal pair suffices to identify the degree. -/
theorem HasFormalDegree.unique [Nontrivial H]
    (hd : D.HasFormalDegree μ d) (hd' : D.HasFormalDegree μ d') : d = d' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv' : 0 < ‖v‖ ^ 2 * ‖v‖ ^ 2 := by positivity
  have h := (hd.lintegral_enorm_inner_sq v v).symm.trans (hd'.lintegral_enorm_inner_sq v v)
  rw [ENNReal.ofReal_eq_ofReal_iff (div_pos hv' hd.pos).le (div_pos hv' hd'.pos).le,
    div_eq_div_iff hd.pos.ne' hd'.pos.ne'] at h
  exact mul_left_cancel₀ hv'.ne' h.symm

/-- Multiplying the measure by a positive scalar divides the degree by it. -/
theorem HasFormalDegree.smul_measure (hd : D.HasFormalDegree μ d) {c : ℝ} (hc : 0 < c) :
    D.HasFormalDegree (ENNReal.ofReal c • μ) (d / c) where
  pos := div_pos hd.pos hc
  lintegral_enorm_inner_sq v u := by
    rw [lintegral_smul_measure, hd.lintegral_enorm_inner_sq, smul_eq_mul,
      ← ENNReal.ofReal_mul hc.le]
    rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm c]

/-- Rephasing introduces a unit factor in each coefficient. -/
@[simp]
theorem hasFormalDegree_rephase_iff [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) :
    (D.rephase c hc hc₁).HasFormalDegree μ d ↔ D.HasFormalDegree μ d := by
  simp only [hasFormalDegree_iff, rephase_apply, StrongUnitary.circle_smul_apply,
    inner_smul_left, ← ofReal_norm, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]

/-- On a genuine unitary representation, this is the ordinary formal degree. -/
@[simp]
theorem hasFormalDegree_ofContRepresentation_iff (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : ∀ v, Continuous fun x ↦ π x v) :
    (ofContRepresentation π hπ hcont).HasFormalDegree μ d ↔ π.HasFormalDegree μ d := by
  constructor
  · exact fun h ↦ ⟨h.pos, fun v u ↦ by simpa using h.lintegral_enorm_inner_sq v u⟩
  · exact fun h ↦ ⟨h.pos, fun v u ↦ by simpa using h.lintegral_enorm_inner_sq v u⟩

end TauCeti.ProjectiveUnitaryLift
