/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Coefficients of a projective unitary lift

The coefficient `x ↦ ⟪D x v, u⟫` of a projective unitary lift `D` is continuous and bounded by
`‖v‖ ‖u‖`. Its absolute value satisfies the identities of a unitary representation, because the
multiplier has absolute value one. So the integral of its square is symmetric in `v` and `u` for an
inversion-invariant measure, and does not change when `u` is replaced by `D y u` for a
left-invariant one. For a measure positive on nonempty open sets it is positive unless `v` and `u`
are orthogonal.

For a finite measure a coefficient lies in every `Lᵖ`. On a one-dimensional space its norm is
constant, so a coefficient of two nonzero vectors lies in `Lᵖ` with `p < ∞` only for a finite
measure. This excludes left Haar measure on a noncompact locally compact group.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Norm

variable (D : ProjectiveUnitaryLift G H)

/-- Moving `D x` to the other side of an inner product replaces `x` by `x⁻¹`, up to a factor of
absolute value one. -/
theorem norm_inner_map_left (x : G) (v u : H) : ‖⟪D x v, u⟫_ℂ‖ = ‖⟪v, D x⁻¹ u⟫_ℂ‖ := by
  rw [StrongUnitary.inner_map_left, D.inv_eq, StrongUnitary.circle_smul_apply, inner_smul_right,
    norm_mul, Circle.norm_coe, one_mul]

/-- The inner product of `D x v` and `D y u` has the absolute value of the coefficient of `v` and
`u` at `y⁻¹ * x`. -/
theorem norm_inner_map_map (x y : G) (v u : H) :
    ‖⟪D x v, D y u⟫_ℂ‖ = ‖⟪D (y⁻¹ * x) v, u⟫_ℂ‖ := by
  rw [norm_inner_symm, D.norm_inner_map_left, D.apply_apply, inner_smul_right, norm_mul,
    Circle.norm_coe, one_mul, norm_inner_symm]

end Norm

variable [MeasurableSpace G] {μ : Measure G} {p : ℝ≥0∞}

/-- For an inversion-invariant measure, the integral of the squared coefficient is symmetric in the
two vectors. -/
theorem lintegral_enorm_inner_sq_comm [MeasurableInv G] [μ.IsInvInvariant]
    (D : ProjectiveUnitaryLift G H) (v u : H) :
    ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖⟪D x u, v⟫_ℂ‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_inv_eq_self (μ := μ) fun x ↦ ‖⟪D x u, v⟫_ℂ‖ₑ ^ 2]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, D.norm_inner_map_left, norm_inner_symm]

/-- For a left-invariant measure, the integral of the squared coefficient does not change when the
second vector `u` is replaced by `D y u`. -/
theorem lintegral_enorm_inner_map_right_sq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (D : ProjectiveUnitaryLift G H) (y : G) (v u : H) :
    ∫⁻ x, ‖⟪D x v, D y u⟫_ℂ‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_mul_left_eq_self (fun x ↦ ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2) y⁻¹]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, D.norm_inner_map_map]

variable [OpensMeasurableSpace G]

/-- For a measure positive on nonempty open sets, the integral of the squared coefficient of two
vectors that are not orthogonal is positive. -/
theorem lintegral_enorm_inner_sq_pos [μ.IsOpenPosMeasure] (D : ProjectiveUnitaryLift G H)
    {v u : H} (hvu : ⟪v, u⟫_ℂ ≠ 0) : 0 < ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ := by
  have hc : Continuous fun x ↦ ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp ((D.continuous_apply v).inner continuous_const).eNorm
  rw [lintegral_pos_iff_support hc.measurable]
  exact hc.isOpen_support.measure_pos μ ⟨1, by simp [hvu]⟩

/-- For a finite measure, every coefficient of a lift is in `Lᵖ` for every exponent. -/
theorem memLp_inner_of_isFiniteMeasure (D : ProjectiveUnitaryLift G H) (μ : Measure G)
    [IsFiniteMeasure μ] (v u : H) : MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  refine MemLp.of_bound ((D.continuous_apply v).inner continuous_const).aestronglyMeasurable
    (‖v‖ * ‖u‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using norm_inner_le_norm (𝕜 := ℂ) (D x v) u

/-- On a one-dimensional space, a coefficient of two nonzero vectors is in `Lᵖ` for a finite
exponent `p` exactly when the measure is finite. -/
theorem memLp_inner_iff_measure_univ_lt_top_of_finrank_eq_one (D : ProjectiveUnitaryLift G H)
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
theorem not_memLp_inner_of_finrank_eq_one [IsTopologicalGroup G] [BorelSpace G]
    [WeaklyLocallyCompactSpace G] [NoncompactSpace G] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]
    (D : ProjectiveUnitaryLift G H) (hH : Module.finrank ℂ H = 1) (hp : p ≠ ∞) {v u : H}
    (hv : v ≠ 0) (hu : u ≠ 0) : ¬ MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  rw [D.memLp_inner_iff_measure_univ_lt_top_of_finrank_eq_one hH hp hv hu,
    measure_univ_of_isMulLeftInvariant μ]
  exact lt_irrefl _

end TauCeti.ProjectiveUnitaryLift
