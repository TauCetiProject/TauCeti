/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPowerSeries.VariableProjection
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.RingTheory.Derivation.Basic

/-!
# Kernels of iterated partial derivatives of multivariate power series

Let `R` be a commutative semiring. This file identifies the kernel of the iterated partial
derivative `∂ᵢᵏ` on `MvPowerSeries σ R`, using the truncation below degree `k` in `Xᵢ`,
`MvPowerSeries.varTrunc i k`, and the coefficients of the powers of `Xᵢ`,
`MvPowerSeries.varCoeff i m`.

Over a semiring without additive torsion, `∂ᵢᵏ f = 0` exactly when the truncation fixes `f`, that
is, exactly when `f` is a polynomial of degree less than `k` in `Xᵢ` whose coefficients are series
not involving `Xᵢ`. The kernel of `∂ᵢᵏ` is thus the image of a projection, and, over a ring,
`∂ᵢᵏ` is injective on the kernel of that projection, consisting of the series supported on
monomials of degree at least `k` in `Xᵢ`. The restricted-series counterparts are in
`TauCeti.RingTheory.MvPowerSeries.TateAlgebra.PDerivKernel`.

## Main results

* `MvPowerSeries.varTrunc_eq_self_iff`: the truncation fixes exactly the kernel of `∂ᵢᵏ`.
* `MvPowerSeries.injOn_iterate_pderiv`: `∂ᵢᵏ` is injective on the kernel of the truncation.
* `MvPowerSeries.iterate_pderiv_eq_zero_iff_exists_sum`: `∂ᵢᵏ f = 0` exactly when `f` is a
  polynomial of degree less than `k` in `Xᵢ` with coefficients killed by `∂ᵢ`.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The `k`-th partial derivative in `Xᵢ` kills the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem iterate_pderiv_varTrunc (i : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    (pderiv i)^[k] (varTrunc i k f) = 0 :=
  iterate_pderiv_eq_zero fun n hn ↦ by simp [Nat.not_lt.mpr hn]

/-- The coefficient of `Xᵢᵐ` does not involve `Xᵢ`. -/
@[simp]
theorem pderiv_varCoeff (i : σ) (m : ℕ) (f : MvPowerSeries σ R) :
    pderiv i (varCoeff i m f) = 0 :=
  MvPowerSeries.ext fun n ↦ by simp [coeff_pderiv]

variable [IsAddTorsionFree R]

/-- **The kernel of `∂ᵢᵏ` is the image of the truncation.** Over a semiring without additive
torsion, the truncation below degree `k` in `Xᵢ` fixes `f` exactly when `∂ᵢᵏ f = 0`. -/
theorem varTrunc_eq_self_iff {i : σ} {k : ℕ} {f : MvPowerSeries σ R} :
    varTrunc i k f = f ↔ (pderiv i)^[k] f = 0 := by
  rw [iterate_pderiv_eq_zero_iff, MvPowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_varTrunc]
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.not_lt.mp h, eq_comm]

/-- Over a semiring without additive torsion, the image of the truncation below degree `k` in
`Xᵢ` is the kernel of `∂ᵢᵏ`. -/
theorem mem_range_varTrunc_iff {i : σ} {k : ℕ} {f : MvPowerSeries σ R} :
    f ∈ Set.range (varTrunc i k) ↔ (pderiv i)^[k] f = 0 := by
  refine ⟨?_, fun h ↦ ⟨f, varTrunc_eq_self_iff.mpr h⟩⟩
  rintro ⟨g, rfl⟩
  exact iterate_pderiv_varTrunc i k g

/-- **The kernel of `∂ᵢᵏ` consists of the polynomials in `Xᵢ`.** Over a semiring without additive
torsion, `∂ᵢᵏ f = 0` exactly when `f` is a polynomial of degree less than `k` in `Xᵢ` whose
coefficients do not involve `Xᵢ`. -/
theorem iterate_pderiv_eq_zero_iff_exists_sum {i : σ} {k : ℕ} {f : MvPowerSeries σ R} :
    (pderiv i)^[k] f = 0 ↔
      ∃ g : ℕ → MvPowerSeries σ R, (∀ m, pderiv i (g m) = 0) ∧
        f = ∑ m ∈ Finset.range k, g m * X i ^ m := by
  refine ⟨fun h ↦ ⟨fun m ↦ varCoeff i m f, fun m ↦ by simp, ?_⟩, ?_⟩
  · rw [← varTrunc_eq_sum, varTrunc_eq_self_iff.mpr h]
  · rintro ⟨g, hg, rfl⟩
    rw [TauCeti.iterate_map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Derivation.iterate_apply_mul_of_apply_eq_zero _ (hg m),
      Derivation.iterate_apply_pow_of_apply_eq_one _ pderiv_X_self,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm), Nat.cast_zero, zero_mul,
      mul_zero]

end CommSemiring

/-- **`∂ᵢᵏ` is injective on the complement of its kernel.** Over a ring without additive torsion,
the `k`-th partial derivative in `Xᵢ` is injective on the series with no monomial of degree less
than `k` in `Xᵢ`, the kernel of the truncation (`MvPowerSeries.varTrunc_eq_zero_iff`). -/
theorem injOn_iterate_pderiv [CommRing R] [IsAddTorsionFree R] (i : σ) (k : ℕ) :
    Set.InjOn (pderiv (R := R) i)^[k] {f | varTrunc i k f = 0} := by
  intro f hf g hg hfg
  have h : (pderiv i)^[k] (f - g) = 0 := by rw [iterate_map_sub, hfg, sub_self]
  rw [Set.mem_ofPred_eq] at hf hg
  rw [← sub_eq_zero, ← varTrunc_eq_self_iff.mpr h, map_sub, hf, hg, sub_zero]

end MvPowerSeries
