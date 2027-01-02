/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.Topology.Algebra.Nonarchimedean.ZeroAtFilter

/-!
# Coefficients of restricted Laurent series

Let `A` be a complete Hausdorff nonarchimedean commutative ring. An element of
`A⟨ζ, ζ⁻¹⟩ = A⟨X, Y⟩ ⧸ (1 - XY)` has a coefficient in each integer degree `n`: the sum of the
coefficients of a representative over the exponents `(i, j)` with `i - j = n`. This file defines
these coefficients and describes the quotient topology through them: a neighbourhood basis of zero
is given by the series whose coefficients all lie in an open additive subgroup `U` of `A`.

The module `TauCeti.Huber.twoSidedRestrictedSubmodule A A` is another model of `A⟨ζ, ζ⁻¹⟩`: the
families `ℤ → A` that tend to zero. The coefficients of an element of the quotient form such a
family. This file works with the quotient because it carries the quotient topology and is the ring
in which the overlap of a simple Laurent cover is presented.

## Main definitions

* `TauCeti.Huber.laurentCoeff`: the coefficient in degree `n`, as an `A`-linear map.

## Main results

* `TauCeti.Huber.laurentCoeff_mk_weightedX_zero_mul` and
  `TauCeti.Huber.laurentCoeff_mk_weightedX_one_mul`: multiplication by `ζ` and by `ζ⁻¹` shifts the
  coefficients by one.
* `TauCeti.Huber.tendsto_laurentCoeff`: the coefficients of a series tend to zero.
* `TauCeti.Huber.hasBasis_nhds_zero_laurent`: the topology is that of uniform convergence of the
  coefficients.
* `TauCeti.Huber.continuous_laurentCoeff`: each coefficient is continuous.
* `TauCeti.Huber.laurentCoeff_injective`: a series is determined by its coefficients.
* `TauCeti.Huber.t0Space_laurent`: the quotient `A⟨ζ, ζ⁻¹⟩` is a `T0Space`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Example 6.39 and (8.2.1).
-/

public section

open Filter Topology Finsupp MvPowerSeries

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A]
  [CompleteSpace A] [T0Space A]

local notation "R₂" =>
  weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight

/-- The coefficients of `u` on the diagonal `i - j = n`, extended by zero. -/
private noncomputable def diagonalTerm (n : ℤ) (u : MvPowerSeries (Fin 2) A)
    (ν : Fin 2 →₀ ℕ) : A :=
  if (ν 0 : ℤ) - ν 1 = n then coeff ν u else 0

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
/-- Only finitely many coefficients of a restricted series lie outside an open additive subgroup. -/
private theorem finite_coeff_notMem (u : R₂) (U : OpenAddSubgroup A) :
    {ν | coeff ν (u : MvPowerSeries (Fin 2) A) ∉ U}.Finite :=
  NonarchimedeanAddGroup.zeroAtFilter_cofinite_iff_finite_notMem.mp
    (isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp u.property)) U

omit [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A]
  [T0Space A] in
/-- A diagonal term lies in `U` if the coefficient does whenever the exponent is on the diagonal. -/
private theorem diagonalTerm_mem {n : ℤ} {u : MvPowerSeries (Fin 2) A} {ν : Fin 2 →₀ ℕ}
    {U : AddSubgroup A} (h : (ν 0 : ℤ) - ν 1 = n → coeff ν u ∈ U) : diagonalTerm n u ν ∈ U := by
  unfold diagonalTerm
  split_ifs with hν
  exacts [h hν, U.zero_mem]

omit [T0Space A] in
/-- The coefficients of a restricted series on one diagonal are summable. -/
private theorem summable_diagonalTerm (n : ℤ) (u : R₂) :
    Summable (diagonalTerm n (u : MvPowerSeries (Fin 2) A)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero fun V hV ↦ ?_
  obtain ⟨U, hU⟩ := NonarchimedeanRing.is_nonarchimedean V hV
  refine (finite_coeff_notMem u U).subset fun ν hν h ↦ hν (hU ?_)
  exact diagonalTerm_mem (U := U.toAddSubgroup) fun _ ↦ h

omit [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T0Space A] in
/-- Multiplication by a monomial of degree `e` moves the diagonal `n` to the diagonal
`n + e 0 - e 1`. -/
private theorem tsum_diagonalTerm_monomial_mul (n : ℤ) (e : Fin 2 →₀ ℕ)
    (u : MvPowerSeries (Fin 2) A) :
    ∑' ν, diagonalTerm n (monomial e 1 * u) ν =
      ∑' ν, diagonalTerm (n - e 0 + e 1) u ν := by
  rw [← (add_right_injective e).tsum_eq]
  · refine tsum_congr fun ν ↦ ?_
    simp only [diagonalTerm, coeff_add_monomial_mul, one_mul, add_apply, Nat.cast_add]
    congr 1
    exact propext (by lia)
  · intro ν hν
    refine ⟨ν - e, add_tsub_cancel_of_le ?_⟩
    by_contra h
    simp [diagonalTerm, coeff_monomial_mul, h] at hν

/-- The sum of the coefficients on the diagonal `i - j = n`, as an `A`-linear map. -/
private noncomputable def diagonalSum (n : ℤ) : R₂ →ₗ[A] A where
  toFun u := ∑' ν, diagonalTerm n (u : MvPowerSeries (Fin 2) A) ν
  map_add' u v := by
    rw [← (summable_diagonalTerm n u).tsum_add (summable_diagonalTerm n v)]
    refine tsum_congr fun ν ↦ ?_
    simp only [diagonalTerm, Subring.coe_add, map_add]
    split_ifs <;> simp
  map_smul' a u := by
    rw [RingHom.id_apply, smul_eq_mul, ← (summable_diagonalTerm n u).tsum_mul_left]
    refine tsum_congr fun ν ↦ ?_
    simp only [diagonalTerm, Algebra.smul_def, algebraMap_weightedRestrictedSubring,
      Subring.coe_mul, coe_weightedC, coeff_C_mul]
    split_ifs <;> simp

/-- The value of `diagonalSum` is the sum of the diagonal terms. -/
private theorem diagonalSum_apply (n : ℤ) (u : R₂) :
    diagonalSum n u = ∑' ν, diagonalTerm n (u : MvPowerSeries (Fin 2) A) ν := (rfl)

/-- Multiplication by `X` raises the diagonal index by one. -/
private theorem diagonalSum_weightedX_zero_mul (n : ℤ) (u : R₂) :
    diagonalSum n (weightedX _ isWeightFamily_one_weight 0 * u) = diagonalSum (n - 1) u := by
  simpa [diagonalSum_apply, X_def] using
    tsum_diagonalTerm_monomial_mul n (single 0 1) (u : MvPowerSeries (Fin 2) A)

/-- Multiplication by `Y` lowers the diagonal index by one. -/
private theorem diagonalSum_weightedX_one_mul (n : ℤ) (u : R₂) :
    diagonalSum n (weightedX _ isWeightFamily_one_weight 1 * u) = diagonalSum (n + 1) u := by
  simpa [diagonalSum_apply, X_def] using
    tsum_diagonalTerm_monomial_mul n (single 1 1) (u : MvPowerSeries (Fin 2) A)

/-- The diagonal sums vanish on the ideal `(1 - XY)`. -/
private theorem diagonalSum_eq_zero_of_mem {u : R₂} (hu : u ∈ laurentIdeal A) (n : ℤ) :
    diagonalSum n u = 0 := by
  obtain ⟨w, rfl⟩ := (mem_laurentIdeal A).mp hu
  rw [sub_mul, one_mul, mul_assoc, map_sub, diagonalSum_weightedX_zero_mul,
    diagonalSum_weightedX_one_mul, sub_add_cancel, sub_self]

/-- **The coefficient in degree `n` of a restricted Laurent series**: the sum of the coefficients
of a representative in `A⟨X, Y⟩` over the exponents `(i, j)` with `i - j = n`. -/
noncomputable def laurentCoeff (n : ℤ) : (R₂ ⧸ laurentIdeal A) →ₗ[A] A :=
  ((laurentIdeal A).restrictScalars A).liftQ (diagonalSum n)
    fun _ hu ↦ diagonalSum_eq_zero_of_mem hu n

/-- The coefficient of a class is the diagonal sum of any representative. -/
private theorem laurentCoeff_mk_eq_diagonalSum (n : ℤ) (u : R₂) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A) u) = diagonalSum n u := (rfl)

/-- The coefficients of the class of `u`, as sums over the diagonals. -/
theorem laurentCoeff_mk (n : ℤ) (u : R₂) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A) u) =
      ∑' ν : Fin 2 →₀ ℕ, if (ν 0 : ℤ) - ν 1 = n then
        coeff ν (u : MvPowerSeries (Fin 2) A) else 0 := (rfl)

/-- Multiplication by `ζ` shifts the coefficients up by one degree. -/
@[simp]
theorem laurentCoeff_mk_weightedX_zero_mul (n : ℤ) (s : R₂ ⧸ laurentIdeal A) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A)
      (weightedX _ isWeightFamily_one_weight 0) * s) = laurentCoeff (n - 1) s := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, laurentCoeff_mk_eq_diagonalSum, diagonalSum_weightedX_zero_mul,
    laurentCoeff_mk_eq_diagonalSum]

/-- Multiplication by `ζ⁻¹` shifts the coefficients down by one degree. -/
@[simp]
theorem laurentCoeff_mk_weightedX_one_mul (n : ℤ) (s : R₂ ⧸ laurentIdeal A) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A)
      (weightedX _ isWeightFamily_one_weight 1) * s) = laurentCoeff (n + 1) s := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, laurentCoeff_mk_eq_diagonalSum, diagonalSum_weightedX_one_mul,
    laurentCoeff_mk_eq_diagonalSum]

/-- A diagonal sum lies in `U` if all coefficients on that diagonal do. -/
private theorem diagonalSum_mem {u : R₂} {n : ℤ} {U : OpenAddSubgroup A}
    (h : ∀ ν : Fin 2 →₀ ℕ, (ν 0 : ℤ) - ν 1 = n → coeff ν (u : MvPowerSeries (Fin 2) A) ∈ U) :
    diagonalSum n u ∈ U :=
  tsum_mem (s := U.toAddSubgroup) U.isClosed fun ν ↦ diagonalTerm_mem (h ν)

/-- The coefficients of a restricted Laurent series tend to zero. -/
theorem tendsto_laurentCoeff (s : R₂ ⧸ laurentIdeal A) :
    Tendsto (laurentCoeff · s) cofinite (𝓝 0) := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine NonarchimedeanAddGroup.zeroAtFilter_cofinite_iff_finite_notMem.mpr fun U ↦ ?_
  refine ((finite_coeff_notMem u U).image fun ν ↦ (ν 0 : ℤ) - ν 1).subset fun n hn ↦ ?_
  by_contra h
  refine hn (diagonalSum_mem fun ν hν ↦ ?_)
  by_contra hνU
  exact h ⟨ν, hνU, hν⟩

/-- Every class has a representative supported on the two axes. -/
private theorem exists_mk_eq_of_axes (s : R₂ ⧸ laurentIdeal A) :
    ∃ u : R₂, Ideal.Quotient.mk (laurentIdeal A) u = s ∧
      ∀ ν : Fin 2 →₀ ℕ, ν 0 ≠ 0 → ν 1 ≠ 0 → coeff ν (u : MvPowerSeries (Fin 2) A) = 0 := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, b, w, hv⟩ :=
    exists_eq_weightedRename_add_weightedX_mul_weightedRename_add_one_sub_mul v
  refine ⟨weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
      (fun _ ↦ subset_rfl) a + weightedX _ isWeightFamily_one_weight 1 *
        weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) b,
    Ideal.Quotient.eq.mpr ((mem_laurentIdeal A).mpr ⟨-w, ?_⟩), fun ν h₀ h₁ ↦ ?_⟩
  · rw [hv]
    ring
  · rw [Subring.coe_add, Subring.coe_mul, coe_weightedRename, coe_weightedRename, coe_weightedX,
      map_add, coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) h₁, zero_add, X_def,
      coeff_monomial_mul, one_mul, ite_eq_right_iff]
    exact fun _ ↦ coeff_rename_eq_zero_of_apply_ne_zero (j := 0) _ _ (by simp) (by simpa using h₀)

/-- For a representative supported on the two axes, a coefficient on an axis is the diagonal sum. -/
private theorem coeff_eq_diagonalSum {u : R₂}
    (hu : ∀ ν : Fin 2 →₀ ℕ, ν 0 ≠ 0 → ν 1 ≠ 0 → coeff ν (u : MvPowerSeries (Fin 2) A) = 0)
    {ν : Fin 2 →₀ ℕ} (hν : ν 0 = 0 ∨ ν 1 = 0) :
    coeff ν (u : MvPowerSeries (Fin 2) A) = diagonalSum ((ν 0 : ℤ) - ν 1) u := by
  rw [diagonalSum_apply, tsum_eq_single ν]
  · simp [diagonalTerm]
  intro μ hμ
  unfold diagonalTerm
  split_ifs with h
  · refine hu μ (fun h₀ ↦ hμ ?_) fun h₁ ↦ hμ ?_ <;>
    · ext i
      fin_cases i <;> simp <;> lia
  · rfl

/-- **The topology of `A⟨ζ, ζ⁻¹⟩` is uniform convergence of the coefficients**: the series with
all coefficients in `U`, for `U` an open additive subgroup of `A`, form a neighbourhood basis of
zero for the quotient topology. -/
theorem hasBasis_nhds_zero_laurent :
    (𝓝 (0 : R₂ ⧸ laurentIdeal A)).HasBasis (fun _ : OpenAddSubgroup A ↦ True)
      fun U ↦ {s | ∀ n, laurentCoeff n s ∈ U} := by
  have h := (hasBasis_nhds_zero_weightedTopology
    (isWeightFamily_one_weight (A := A) (k := 2))).map (Ideal.Quotient.mk (laurentIdeal A))
  rw [(QuotientRing.isOpenQuotientMap_mk (laurentIdeal A)).map_nhds_eq, map_zero] at h
  convert h using 2 with U
  ext s
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨u, rfl, hu⟩ := exists_mk_eq_of_axes s
    refine ⟨u, mem_weightedNhd.mpr fun ν ↦ ?_, rfl⟩
    rw [weightMul_one_weight]
    by_cases hν : ν 0 = 0 ∨ ν 1 = 0
    · exact coeff_eq_diagonalSum hu hν ▸ hs _
    · rw [not_or] at hν
      exact hu ν hν.1 hν.2 ▸ U.zero_mem
  · rintro ⟨u, hu, rfl⟩ n
    exact diagonalSum_mem fun ν _ ↦ by
      simpa [weightMul_one_weight] using mem_weightedNhd.mp hu ν

/-- Each coefficient of a restricted Laurent series depends continuously on the series. -/
theorem continuous_laurentCoeff (n : ℤ) :
    Continuous (laurentCoeff n : (R₂ ⧸ laurentIdeal A) →ₗ[A] A) := by
  refine continuous_of_continuousAt_zero (laurentCoeff n : (R₂ ⧸ laurentIdeal A) →ₗ[A] A) ?_
  rw [ContinuousAt, map_zero]
  intro V hV
  obtain ⟨U, hU⟩ := NonarchimedeanRing.is_nonarchimedean V hV
  rw [Filter.mem_map]
  filter_upwards [hasBasis_nhds_zero_laurent.mem_of_mem (i := U) trivial] with s hs
  exact hU (hs n)

/-- A restricted Laurent series is determined by its coefficients. -/
theorem laurentCoeff_injective :
    Function.Injective fun (s : R₂ ⧸ laurentIdeal A) (n : ℤ) ↦ laurentCoeff n s := by
  intro s t hst
  rw [← sub_eq_zero]
  obtain ⟨u, hus, hu⟩ := exists_mk_eq_of_axes (s - t)
  have h0 (n : ℤ) : diagonalSum n u = 0 := by
    rw [← laurentCoeff_mk_eq_diagonalSum, hus, map_sub, sub_eq_zero]
    exact congrFun hst n
  -- `show` states that the representative vanishes, which is proved coefficient by coefficient.
  rw [← hus, show u = 0 from Subtype.ext (MvPowerSeries.ext fun ν ↦ ?_), map_zero]
  by_cases hν : ν 0 = 0 ∨ ν 1 = 0
  · simpa [h0] using coeff_eq_diagonalSum hu hν
  · rw [not_or] at hν
    simpa using hu ν hν.1 hν.2

/-- `A⟨ζ, ζ⁻¹⟩` is separated. -/
instance t0Space_laurent : T0Space (R₂ ⧸ laurentIdeal A) :=
  t0Space_of_injective_of_continuous laurentCoeff_injective
    (continuous_pi continuous_laurentCoeff)

end TauCeti.Huber
