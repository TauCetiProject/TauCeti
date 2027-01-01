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
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ProjectiveUnitaryLift G H} {μ : Measure G} {d : ℝ}

namespace HasFormalDegree

variable [OpensMeasurableSpace G]

/-- For a unit window, every unit signal contributes `1 / d` to the integrated energy. -/
theorem lintegral_sum_sq_norm_inner (hd : D.HasFormalDegree μ d) {v : H} (hv : ‖v‖ = 1)
    {ι : Type*} {e : ι → H} (he : ∀ i, ‖e i‖ = 1) (s : Finset ι) :
    (∫⁻ x, ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) ∂μ) =
      ENNReal.ofReal (s.card / d) := by
  have hsum (x : G) : ENNReal.ofReal (∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ ^ 2) =
      ∑ i ∈ s, ‖⟪D x v, e i⟫_ℂ‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _
  simp_rw [hsum, lintegral_finsetSum' s fun i _ ↦
    (hd.memLp_inner v (e i)).aestronglyMeasurable.eNorm.pow_const 2,
    hd.lintegral_enorm_inner_sq, hv, he]
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  simp [div_eq_mul_inv]

/-- Bessel's inequality bounds the size of every finite orthonormal family by the degree. -/
theorem card_le_of_orthonormal [IsProbabilityMeasure μ] (hd : D.HasFormalDegree μ d)
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) (s : Finset ι) : (s.card : ℝ) ≤ d := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, _⟩
  · simpa [hs] using hd.pos.le
  rw [← div_le_one hd.pos, ← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ← hd.lintegral_sum_sq_norm_inner (he.1 j) he.1]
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
  have h := hd.lintegral_sum_sq_norm_inner hv e.orthonormal.1 Finset.univ
  simp [e.sum_sq_norm_inner_left, hv] at h
  rw [Module.finrank_eq_card_basis e.toBasis, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ((div_eq_one_iff_eq hd.pos.ne').mp (ENNReal.ofReal_eq_one.mp h.symm)).symm

end HasFormalDegree

/-- In dimension one a coefficient of nonzero vectors has constant positive norm. On the
real line with Lebesgue measure, this rules out even one square-integrable pair for the
trivial representation. -/
theorem memLp_inner_iff_measure_univ_lt_top (D : ProjectiveUnitaryLift G ℂ)
    [OpensMeasurableSpace G] {v u : ℂ} (hv : v ≠ 0) (hu : u ≠ 0) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ ↔ μ Set.univ < ∞ := by
  constructor
  · intro h
    have hm : MemLp (fun _ : G ↦ ‖v‖ * ‖u‖) 2 μ := by
      refine h.norm.ae_eq <| Filter.Eventually.of_forall fun x ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    exact ((memLp_const_iff ENNReal.ofNat_ne_top).mp hm).resolve_left (by simp [hv, hu])
  · intro h
    let : IsFiniteMeasure μ := ⟨h⟩
    exact D.memLp_inner_of_isFiniteMeasure μ v u

/-- On a noncompact group no one-dimensional lift has a square-integrable pair of
nonzero vectors for Haar measure, even if the lift is trivial. -/
theorem not_memLp_inner_of_noncompactSpace [IsTopologicalGroup G]
    [BorelSpace G] [WeaklyLocallyCompactSpace G] [NoncompactSpace G]
    [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] (D : ProjectiveUnitaryLift G ℂ)
    {v u : ℂ} (hv : v ≠ 0) (hu : u ≠ 0) : ¬ MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  rw [D.memLp_inner_iff_measure_univ_lt_top hv hu, measure_univ_of_isMulLeftInvariant μ]
  exact lt_irrefl _

end TauCeti.ProjectiveUnitaryLift
