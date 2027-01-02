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

For a nonzero Hilbert space the degree controls the size of any finite orthonormal family.
Equality holds on a basis. In particular, a projective unitary lift admitting a formal
degree for a probability measure acts on a finite-dimensional space, with degree equal
to the dimension.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ProjectiveUnitaryLift G H} {μ : Measure G} {d : ℝ}

namespace HasFormalDegree

variable [OpensMeasurableSpace G]

/-- For a unit window and a family of signals with unit norm on a finite set `s`, the integral of
the summed squared coefficients over `s` is the cardinality of `s` divided by the degree. -/
theorem lintegral_sum_sq_norm_inner (hd : D.HasFormalDegree μ d) {v : H} (hv : ‖v‖ = 1)
    {ι : Type*} {e : ι → H} (s : Finset ι) (he : ∀ i ∈ s, ‖e i‖ = 1) :
    (∫⁻ x, ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) ∂μ) =
      ENNReal.ofReal (s.card / d) := by
  have hsum (x : G) : ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) =
      ∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _
  simp_rw [hsum, lintegral_finsetSum' s fun i _ ↦
    (hd.memLp_inner v (e i)).aestronglyMeasurable.eNorm.pow_const 2,
    hd.lintegral_enorm_inner_sq, hv]
  rw [Finset.sum_eq_card_nsmul (b := ENNReal.ofReal (1 / d)) fun i hi ↦ by simp [he i hi],
    ← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_one_div]

/-- For a lift with formal degree `d` for a probability measure, a finite orthonormal family has at
most `d` elements. -/
theorem card_le_of_orthonormal [IsProbabilityMeasure μ] (hd : D.HasFormalDegree μ d)
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) (s : Finset ι) : (s.card : ℝ) ≤ d := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, _⟩
  · simpa [hs] using hd.pos.le
  rw [← div_le_one hd.pos, ← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ← hd.lintegral_sum_sq_norm_inner (he.1 j) s fun i _ ↦ he.1 i]
  calc
    _ ≤ ∫⁻ _ : G, ENNReal.ofReal 1 ∂μ := lintegral_mono fun x ↦ by
      apply ENNReal.ofReal_le_ofReal
      simpa [norm_inner_symm (D x (e j)), he.1] using
        he.sum_inner_products_le (s := s) (D x (e j))
    _ = _ := by simp

/-- On a nonzero space the degree for a probability measure is the dimension. -/
theorem finiteDimensional_and_eq_finrank [Nontrivial H] [IsProbabilityMeasure μ]
    (hd : D.HasFormalDegree μ d) : FiniteDimensional ℂ H ∧ d = Module.finrank ℂ H := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Finite ι := by
    by_contra!
    obtain ⟨n, hn⟩ := exists_nat_gt d
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι n
    exact hn.not_ge (hs ▸ hd.card_le_of_orthonormal b.orthonormal s)
  let := Fintype.ofFinite ι
  let e := b.toOrthonormalBasis
  refine ⟨Module.Finite.of_basis e.toBasis, ?_⟩
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have h := hd.lintegral_sum_sq_norm_inner hv Finset.univ fun i _ ↦ e.orthonormal.1 i
  simp [e.sum_sq_norm_inner_left, hv] at h
  rw [Module.finrank_eq_card_basis e.toBasis, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ((div_eq_one_iff_eq hd.pos.ne').mp (ENNReal.ofReal_eq_one.mp h.symm)).symm

end HasFormalDegree

end TauCeti.ProjectiveUnitaryLift
