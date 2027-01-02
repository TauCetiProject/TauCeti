/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.MvPowerSeries.DiagonalSum
import TauCeti.RingTheory.MvPowerSeries.Rename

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

* `TauCeti.Huber.hasSum_laurentCoeff_mk`: the sum that defines a coefficient converges.
* `TauCeti.Huber.laurentCoeff_mk_monomial_mul`: multiplication by the class of `a X ^ i Y ^ j`
  multiplies the coefficients by `a` and shifts them by `i - j`.
* `TauCeti.Huber.laurentCoeff_algebraMap`: the coefficients of a constant.
* `TauCeti.Huber.tendsto_laurentCoeff`: the coefficients of a series tend to zero.
* `TauCeti.Huber.hasBasis_nhds_zero_quotient_laurentIdeal`: the topology is that of uniform
  convergence of the coefficients.
* `TauCeti.Huber.continuous_laurentCoeff`: each coefficient is continuous.
* `TauCeti.Huber.laurentCoeff_injective`: a series is determined by its coefficients.
* `TauCeti.Huber.t0Space_quotient_laurentIdeal`: the quotient `A⟨ζ, ζ⁻¹⟩` is a `T0Space`.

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

omit [T0Space A] in
/-- The family of all coefficients of a restricted series is summable. -/
private theorem summable_coeff (u : R₂) :
    Summable fun ν ↦ coeff ν (u : MvPowerSeries (Fin 2) A) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp u.property))

omit [T0Space A] in
/-- The coefficients of a restricted series on one diagonal are summable. -/
private theorem summable_diagonal (n : ℤ) (u : R₂) :
    Summable fun ν : Fin 2 →₀ ℕ ↦
      if (ν 0 : ℤ) - ν 1 = n then coeff ν (u : MvPowerSeries (Fin 2) A) else 0 := by
  classical
  exact ((summable_coeff u).indicator {ν | (ν 0 : ℤ) - ν 1 = n}).congr fun ν ↦ by
    simp [Set.indicator_apply]

/-- The sum of the coefficients on the diagonal `i - j = n`, as an `A`-linear map. -/
private noncomputable def diagonalSum (n : ℤ) : R₂ →ₗ[A] A where
  toFun u := ∑' ν : Fin 2 →₀ ℕ,
    if (ν 0 : ℤ) - ν 1 = n then coeff ν (u : MvPowerSeries (Fin 2) A) else 0
  map_add' u v := by
    rw [← (summable_diagonal n u).tsum_add (summable_diagonal n v)]
    simp only [Subring.coe_add, map_add, ite_add_ite, add_zero]
  map_smul' a u := by
    rw [RingHom.id_apply, smul_eq_mul, ← (summable_diagonal n u).tsum_mul_left]
    simp only [Algebra.smul_def, algebraMap_weightedRestrictedSubring, Subring.coe_mul,
      coe_weightedC, coeff_C_mul, mul_ite, mul_zero]

/-- The value of `diagonalSum` is the sum over the diagonal. -/
private theorem diagonalSum_apply (n : ℤ) (u : R₂) :
    diagonalSum n u = ∑' ν : Fin 2 →₀ ℕ,
      if (ν 0 : ℤ) - ν 1 = n then coeff ν (u : MvPowerSeries (Fin 2) A) else 0 := (rfl)

/-- The diagonal sums vanish on the ideal `(1 - XY)`. -/
private theorem diagonalSum_eq_zero_of_mem {u : R₂} (hu : u ∈ laurentIdeal A) (n : ℤ) :
    diagonalSum n u = 0 := by
  obtain ⟨w, rfl⟩ := (mem_laurentIdeal A).mp hu
  have h := tsum_diagonal_monomial_mul 0 1 n (single 0 1 + single 1 1) 1
    (w : MvPowerSeries (Fin 2) A)
  simp only [sub_mul, one_mul, map_sub, sub_eq_zero, diagonalSum_apply]
  simpa [X_def, monomial_mul_monomial] using h.symm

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
        coeff ν (u : MvPowerSeries (Fin 2) A) else 0 := by
  rw [laurentCoeff_mk_eq_diagonalSum, diagonalSum_apply]

/-- The sum over the diagonal `i - j = n` converges to the coefficient in degree `n`. -/
theorem hasSum_laurentCoeff_mk (n : ℤ) (u : R₂) :
    HasSum (fun ν : Fin 2 →₀ ℕ ↦ if (ν 0 : ℤ) - ν 1 = n then
        coeff ν (u : MvPowerSeries (Fin 2) A) else 0)
      (laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A) u)) := by
  rw [laurentCoeff_mk]
  exact (summable_diagonal n u).hasSum

/-- The series `1` has the coefficient `1` in degree zero and no other coefficient. -/
@[simp]
theorem laurentCoeff_one (n : ℤ) :
    laurentCoeff n (1 : R₂ ⧸ laurentIdeal A) = if n = 0 then 1 else 0 := by
  classical
  rw [← map_one (Ideal.Quotient.mk (laurentIdeal A)), laurentCoeff_mk, tsum_eq_single 0]
  · simp [eq_comm]
  · intro ν hν
    simp [coeff_one, hν]

/-- A constant `a` has the coefficient `a` in degree zero and no other coefficient. -/
@[simp]
theorem laurentCoeff_algebraMap (n : ℤ) (a : A) :
    laurentCoeff n (algebraMap A (R₂ ⧸ laurentIdeal A) a) = if n = 0 then a else 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Multiplication by the class of the monomial `a X ^ e 0 Y ^ e 1` multiplies the coefficients by
`a` and shifts them up by `e 0 - e 1` degrees. -/
theorem laurentCoeff_mk_monomial_mul (n : ℤ) (e : Fin 2 →₀ ℕ) (a : A) (s : R₂ ⧸ laurentIdeal A) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A)
      (weightedPolynomialHom _ isWeightFamily_one_weight (MvPolynomial.monomial e a)) * s) =
      a * laurentCoeff (n - e 0 + e 1) s := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, laurentCoeff_mk, laurentCoeff_mk, ← (summable_diagonal _ u).tsum_mul_left]
  simpa using tsum_diagonal_monomial_mul 0 1 n e a (u : MvPowerSeries (Fin 2) A)

/-- Multiplication by `ζ` shifts the coefficients up by one degree. -/
@[simp]
theorem laurentCoeff_mk_weightedX_zero_mul (n : ℤ) (s : R₂ ⧸ laurentIdeal A) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A)
      (weightedX _ isWeightFamily_one_weight 0) * s) = laurentCoeff (n - 1) s := by
  rw [← weightedPolynomialHom_X, MvPolynomial.X, laurentCoeff_mk_monomial_mul]
  simp

/-- Multiplication by `ζ⁻¹` shifts the coefficients down by one degree. -/
@[simp]
theorem laurentCoeff_mk_weightedX_one_mul (n : ℤ) (s : R₂ ⧸ laurentIdeal A) :
    laurentCoeff n (Ideal.Quotient.mk (laurentIdeal A)
      (weightedX _ isWeightFamily_one_weight 1) * s) = laurentCoeff (n + 1) s := by
  rw [← weightedPolynomialHom_X, MvPolynomial.X, laurentCoeff_mk_monomial_mul]
  simp

/-- The coefficients of a restricted Laurent series tend to zero. -/
theorem tendsto_laurentCoeff (s : R₂ ⧸ laurentIdeal A) :
    Tendsto (laurentCoeff · s) cofinite (𝓝 0) := by
  classical
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ((summable_coeff u).hasSum.tsum_fiberwise
    fun ν ↦ (ν 0 : ℤ) - ν 1).summable.tendsto_cofinite_zero.congr fun n ↦ ?_
  rw [laurentCoeff_mk, tsum_subtype _ fun ν ↦ coeff ν (u : MvPowerSeries (Fin 2) A)]
  simp [Set.indicator_apply]

/-- Every class has a representative that is supported on the two axes, and the coefficients of
this representative on the axes are the coefficients of the class. -/
private theorem exists_mk_eq_and_coeff_eq (s : R₂ ⧸ laurentIdeal A) :
    ∃ u : R₂, Ideal.Quotient.mk (laurentIdeal A) u = s ∧
      ∀ ν : Fin 2 →₀ ℕ, coeff ν (u : MvPowerSeries (Fin 2) A) =
        if ν 0 = 0 ∨ ν 1 = 0 then laurentCoeff ((ν 0 : ℤ) - ν 1) s else 0 := by
  obtain ⟨⟨a, b⟩, h⟩ := laurentDiff_surjective A s
  rw [laurentDiff_apply] at h
  refine ⟨_, h, ?_⟩
  generalize hu : weightedRename Fin.castSuccEmb _ _ _ a - weightedRename (Fin.succEmb 1) _ _ _ b
    = u at h
  have haxes (ν : Fin 2 →₀ ℕ) (h₀ : ν 0 ≠ 0) (h₁ : ν 1 ≠ 0) :
      coeff ν (u : MvPowerSeries (Fin 2) A) = 0 := by
    simp only [← hu, AddSubgroupClass.coe_sub, map_sub, coe_weightedRename]
    rw [coeff_rename_eq_zero_of_apply_ne_zero _ _ (j := 1) (by simp) h₁,
      coeff_rename_eq_zero_of_apply_ne_zero _ _ (j := 0) (by simp) h₀, sub_zero]
  intro ν
  split_ifs with hν
  · rw [← h, laurentCoeff_mk, tsum_eq_single ν, ite_eq_left rfl]
    refine fun μ hμ ↦ ite_eq_right_iff.mpr fun hd ↦
      haxes μ (fun h₀ ↦ hμ ?_) fun h₁ ↦ hμ ?_ <;>
    · ext i
      fin_cases i <;> simp <;> lia
  · exact haxes ν (not_or.mp hν).1 (not_or.mp hν).2

/-- **The topology of `A⟨ζ, ζ⁻¹⟩` is uniform convergence of the coefficients**: the series with
all coefficients in `U`, for `U` an open additive subgroup of `A`, form a neighbourhood basis of
zero for the quotient topology. -/
theorem hasBasis_nhds_zero_quotient_laurentIdeal :
    (𝓝 (0 : R₂ ⧸ laurentIdeal A)).HasBasis (fun _ : OpenAddSubgroup A ↦ True)
      fun U ↦ {s | ∀ n, laurentCoeff n s ∈ U} := by
  have h := (hasBasis_nhds_zero_weightedTopology
    (isWeightFamily_one_weight (A := A) (k := 2))).map (Ideal.Quotient.mk (laurentIdeal A))
  rw [(QuotientRing.isOpenQuotientMap_mk (laurentIdeal A)).map_nhds_eq, map_zero] at h
  convert h using 2 with U
  ext s
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨u, hus, hu⟩ := exists_mk_eq_and_coeff_eq s
    refine ⟨u, mem_weightedNhd.mpr fun ν ↦ ?_, hus⟩
    rw [weightMul_one_weight, hu]
    split_ifs
    exacts [hs _, U.zero_mem]
  · rintro ⟨u, hu, rfl⟩ n
    rw [laurentCoeff_mk]
    refine tsum_mem (s := U.toAddSubgroup) U.isClosed fun ν ↦ ?_
    split_ifs
    exacts [by simpa [weightMul_one_weight] using mem_weightedNhd.mp hu ν, U.zero_mem]

/-- Each coefficient of a restricted Laurent series depends continuously on the series. -/
theorem continuous_laurentCoeff (n : ℤ) :
    Continuous (laurentCoeff n : (R₂ ⧸ laurentIdeal A) →ₗ[A] A) := by
  refine continuous_of_continuousAt_zero (laurentCoeff n : (R₂ ⧸ laurentIdeal A) →ₗ[A] A) ?_
  rw [ContinuousAt, map_zero]
  intro V hV
  obtain ⟨U, hU⟩ := NonarchimedeanRing.is_nonarchimedean V hV
  rw [Filter.mem_map]
  filter_upwards [hasBasis_nhds_zero_quotient_laurentIdeal.mem_of_mem (i := U) trivial] with s hs
  exact hU (hs n)

/-- A restricted Laurent series is determined by its coefficients. -/
theorem laurentCoeff_injective :
    Function.Injective fun (s : R₂ ⧸ laurentIdeal A) (n : ℤ) ↦ laurentCoeff n s := by
  intro s t hst
  rw [← sub_eq_zero]
  obtain ⟨u, hus, hu⟩ := exists_mk_eq_and_coeff_eq (s - t)
  have h0 (n : ℤ) : laurentCoeff n (s - t) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun hst n
  have hu0 : u = 0 := Subtype.ext (MvPowerSeries.ext fun ν ↦ by simp [hu, h0])
  rw [← hus, hu0, map_zero]

/-- `A⟨ζ, ζ⁻¹⟩` is separated. -/
instance t0Space_quotient_laurentIdeal : T0Space (R₂ ⧸ laurentIdeal A) :=
  t0Space_of_injective_of_continuous laurentCoeff_injective
    (continuous_pi continuous_laurentCoeff)

end TauCeti.Huber
