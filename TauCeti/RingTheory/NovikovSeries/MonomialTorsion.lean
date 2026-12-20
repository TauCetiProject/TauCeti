/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Colon

/-!
# Monomial torsion over nonnegative Novikov series

For an additive monoid of exponents, finite truncations detect equality in the period
quotient and determine when a monomial annihilates it. The kernel calculation for a
monomial with left-regular coefficient also assumes left cancellation of exponents.

For an additive group of exponents, consider the two-term cochain complex in degrees −1
and 0 with differential given by right multiplication by a monomial of period A ≥ 0
with unit coefficient.
Its degree-zero cohomology is the cokernel,
the quotient of the nonnegative subring by the period ideal at A. Thus it remembers exactly
the coefficients below A. Even when the period group is dense this is a finite truncation
of each representative.

In the full ring, right multiplication by the inverse monomial contracts the complex.
On the nonnegative subring the two homotopy equations hold with values in the lattice of
periods at least −A. The least possible loss is exactly A over nontrivial coefficients.
This distinguishes a null-homotopy of the filtration inclusion from a contraction inside
the original lattice.
-/

public section

namespace TauCeti.NovikovSeries

variable {R H : Type*} [Ring R]

section AddMonoid

variable [AddMonoid H] {N : H →+ ℝ} {C : ℝ}

/-- Two classes modulo the period ideal coincide exactly when their finite truncations agree. -/
theorem mk_periodIdeal_eq_iff_trunc_eq (x y : nonnegSubring R N) :
    Ideal.Quotient.mk (periodIdeal R N C) x = Ideal.Quotient.mk _ y ↔
      trunc C (x : NovikovSeries R H N) = trunc C (y : NovikovSeries R H N) := by
  rw [Ideal.Quotient.eq, mem_periodIdeal, AddSubgroupClass.coe_sub, mem_periodFiltration]
  constructor
  · intro h
    ext g
    by_cases hg : N g < C
    · simpa only [trunc_apply_of_lt hg, coeff_sub, sub_eq_zero] using h g hg
    · simp only [trunc_apply_of_le (le_of_not_gt hg)]
  · intro h g hg
    simpa only [trunc_apply_of_lt hg, coeff_sub, sub_eq_zero] using DFunLike.congr_fun h g

/-- The period quotient detects positive cutoffs already on the class of one. -/
theorem nontrivial_quotient_periodIdeal_iff [Nontrivial R] :
    Nontrivial (nonnegSubring R N ⧸ periodIdeal R N C) ↔ 0 < C := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.eq_top_iff_one, mem_periodIdeal, Subring.coe_one,
    ← single_zero_one, single_mem_periodFiltration_iff]
  simp

/-- A monomial of nonnegative period annihilates the period quotient exactly when
its coefficient is zero or its period reaches the cutoff.
For central action monomials this computes the effect of
shifting the target lattice back by the monomial after a filtration inclusion. -/
theorem forall_single_smul_quotient_periodIdeal_eq_zero_iff
    {g : H} (hg : 0 ≤ N g) (r : R) :
    (∀ x : nonnegSubring R N ⧸ periodIdeal R N C,
      (⟨single g r, single_mem_nonnegSubring hg _⟩ : nonnegSubring R N) • x = 0) ↔
      r = 0 ∨ C ≤ N g := by
  rw [← Module.mem_annihilator, Ideal.annihilator_quotient, mem_periodIdeal,
    single_mem_periodFiltration_iff]

/-- The kernel of a monomial shift with left-regular coefficient on the quotient consists of
classes represented at periods at least the cutoff minus the shift. -/
theorem single_smul_mk_periodIdeal_eq_zero_iff [IsLeftCancelAdd H]
    {g : H} (hg : 0 ≤ N g) (r : R) (hr : IsLeftRegular r) (x : nonnegSubring R N) :
    (⟨single g r, single_mem_nonnegSubring hg _⟩ : nonnegSubring R N) •
      Ideal.Quotient.mk (periodIdeal R N C) x = 0 ↔ x ∈ periodIdeal R N (C - N g) := by
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Submodule.Quotient.mk_eq_zero,
    mem_periodIdeal, Subring.coe_mul, mem_periodIdeal]
  have hC : N g + (C - N g) = C := by abel
  simpa only [hC] using
    (single_mul_mem_periodFiltration_iff g r hr (C := C - N g)
      (a := (x : NovikovSeries R H N)))

end AddMonoid

variable [AddGroup H] {N : H →+ ℝ}

/-- A continuous linear homotopy from the zero composite to the filtration inclusion
exists exactly for losses at least the period of the differential. The codomain is written
inside the full ring with an explicit bound at every filtration level. -/
theorem exists_monomial_homotopy_iff [Nontrivial R] {g : H} (hg : 0 ≤ N g)
    (u : Rˣ) (C : ℝ) :
    (∃ h : nonnegSubring R N →ₗ[nonnegSubring R N] NovikovSeries R H N,
      Continuous h ∧
      (∀ (D : ℝ) (x : nonnegSubring R N), x ∈ periodIdeal R N D →
        h x ∈ periodFiltration R N (D - C)) ∧
      (∀ x, h x * single g (u : R) = (x : NovikovSeries R H N)) ∧
      (∀ x, h (x * ⟨single g (u : R), single_mem_nonnegSubring hg _⟩) =
        (x : NovikovSeries R H N))) ↔ N g ≤ C := by
  constructor
  · rintro ⟨h, -, hbound, hd, -⟩
    have he : h 1 = single (-g) (↑u⁻¹ : R) := by
      rw [← val_inv_unitsSingle]
      apply Units.eq_inv_of_mul_eq_one_right
      rw [val_unitsSingle, hd, Subring.coe_one]
    have h1 := hbound 0 1 (mem_periodIdeal.mpr
      (mem_periodFiltration.mpr (mem_nonnegSubring.mp (1 : nonnegSubring R N).property)))
    rw [he, single_mem_periodFiltration_iff, map_neg, zero_sub] at h1
    exact neg_le_neg_iff.mp (h1.resolve_left u⁻¹.ne_zero)
  · intro hC
    let f := ContinuousLinearMap.toSpanSingleton (nonnegSubring R N)
      (single (-g) (↑u⁻¹ : R) : NovikovSeries R H N)
    have happ (x : nonnegSubring R N) :
        f.toLinearMap x = (x : NovikovSeries R H N) * single (-g) (↑u⁻¹ : R) := by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply,
        Subring.smul_def, smul_eq_mul]
    refine ⟨f.toLinearMap, f.continuous, ?_, ?_, ?_⟩
    · intro D x hx
      rw [happ]
      apply antitone_periodFiltration (sub_le_sub_left hC D)
      simpa only [map_neg, sub_eq_add_neg] using
        mul_mem_periodFiltration (mem_periodIdeal.mp hx)
          (single_mem_periodFiltration (-g) (↑u⁻¹ : R))
    · intro x
      rw [happ]
      simpa only [val_inv_unitsSingle, val_unitsSingle] using
        Units.inv_mul_cancel_right (x : NovikovSeries R H N) (unitsSingle g u)
    · intro x
      rw [happ, Subring.coe_mul]
      simpa only [val_inv_unitsSingle, val_unitsSingle] using
        Units.mul_inv_cancel_right (x : NovikovSeries R H N) (unitsSingle g u)

end TauCeti.NovikovSeries
