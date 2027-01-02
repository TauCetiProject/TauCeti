/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.FormalDegree.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Formal degree for a probability measure

Fix a window `v` whose coefficients satisfy `∫ ‖⟪D x v, a⟫‖² = C ‖a‖²` for every `a`. Summing over
an orthonormal family and applying Bessel's inequality bounds `C` times the size of the family by
`‖v‖²` when the measure is a probability measure. On an orthonormal basis equality holds. So for
`C > 0` the space is finite-dimensional and its dimension times `C` is `‖v‖²`.

A formal degree `d` gives this identity with `C = ‖v‖² / d`. Hence a projective unitary lift on a
nonzero space with a formal degree for a probability measure acts on a finite-dimensional space,
and the degree is the dimension.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure G}

/-- The integral of a finite sum of squared coefficients with a common window is the sum of the
integrals. -/
theorem lintegral_sum_sq_norm_inner (D : ProjectiveUnitaryLift G H) (v : H) (e : ι → H)
    (s : Finset ι) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) ∂μ =
      ∑ i ∈ s, ∫⁻ x, ‖⟪D x v, e i⟫_ℂ‖ₑ ^ 2 ∂μ := by
  have hm (i : ι) : Measurable fun x ↦ ‖⟪D x v, e i⟫_ℂ‖ₑ ^ 2 :=
    ((D.continuous_apply v).inner continuous_const).measurable.eNorm.pow_const _
  rw [← lintegral_finsetSum s fun i _ ↦ hm i]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _

section FixedWindow

variable [IsProbabilityMeasure μ] {D : ProjectiveUnitaryLift G H} {v : H} {C : ℝ}

/-- For a probability measure, if the squared coefficients with window `v` integrate to
`C * ‖a‖ ^ 2` for every `a`, then the size of a finite orthonormal family times `C` is at most
`‖v‖ ^ 2`. -/
theorem card_mul_le_of_orthonormal
    (hC : ∀ a, ∫⁻ x, ‖⟪D x v, a⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖a‖ ^ 2))
    {e : ι → H} (he : Orthonormal ℂ e) (s : Finset ι) : s.card * C ≤ ‖v‖ ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  calc
    s.card • ENNReal.ofReal C
      = ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) ∂μ := by
        simp [D.lintegral_sum_sq_norm_inner, hC, he.1]
    _ ≤ ∫⁻ _ : G, ENNReal.ofReal (‖v‖ ^ 2) ∂μ := lintegral_mono fun x ↦ by
        apply ENNReal.ofReal_le_ofReal
        simpa [norm_inner_symm (D x v)] using he.sum_inner_products_le (s := s) (D x v)
    _ = ENNReal.ofReal (‖v‖ ^ 2) := by simp

/-- For a probability measure, if the squared coefficients with window `v` integrate to
`C * ‖a‖ ^ 2` for every `a`, with `C > 0`, then the space is finite-dimensional and its dimension
times `C` is `‖v‖ ^ 2`. -/
theorem finiteDimensional_and_finrank_mul_eq (hC₀ : 0 < C)
    (hC : ∀ a, ∫⁻ x, ‖⟪D x v, a⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖a‖ ^ 2)) :
    FiniteDimensional ℂ H ∧ Module.finrank ℂ H * C = ‖v‖ ^ 2 := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Finite ι := by
    by_contra!
    obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ ^ 2 / C)
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι n
    exact ((div_lt_iff₀ hC₀).1 hn).not_ge (hs ▸ card_mul_le_of_orthonormal hC b.orthonormal s)
  let := Fintype.ofFinite ι
  let e := b.toOrthonormalBasis
  refine ⟨Module.Finite.of_basis e.toBasis, ?_⟩
  have h := D.lintegral_sum_sq_norm_inner (μ := μ) v e Finset.univ
  simp only [e.sum_sq_norm_inner_left, SemilinearIsometryClass.norm_map, hC, e.orthonormal.1] at h
  rw [Module.finrank_eq_card_basis e.toBasis, ← ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (sq_nonneg _), ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  simpa using h.symm

end FixedWindow

/-- A lift on a nonzero space with a formal degree for a probability measure acts on a
finite-dimensional space, and the degree is the dimension. -/
theorem HasFormalDegree.finiteDimensional_and_eq_finrank [Nontrivial H] [IsProbabilityMeasure μ]
    {D : ProjectiveUnitaryLift G H} {d : ℝ} (hd : D.HasFormalDegree μ d) :
    FiniteDimensional ℂ H ∧ d = Module.finrank ℂ H := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  obtain ⟨hfin, h⟩ := finiteDimensional_and_finrank_mul_eq (D := D) (μ := μ) (v := v)
    (one_div_pos.2 hd.pos) fun a ↦ by rw [hd.lintegral_enorm_inner_sq, hv]; ring_nf
  refine ⟨hfin, ?_⟩
  rw [hv, one_pow, mul_one_div, div_eq_one_iff_eq hd.pos.ne'] at h
  exact h.symm

end TauCeti.ProjectiveUnitaryLift
