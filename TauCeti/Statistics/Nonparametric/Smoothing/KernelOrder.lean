/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Legendre.ChristoffelDarboux

/-!
# Kernels of order `ℓ` and the Legendre kernels

A **kernel of order `ℓ`** (Tsybakov, Definition 1.3) is an integrable function `K : ℝ → ℝ` with
`∫ |u|^ℓ |K u| du < ∞`, `∫ K = 1` and vanishing moments `∫ u^j K(u) du = 0` for `1 ≤ j ≤ ℓ`.
Tsybakov takes `ℓ ≥ 1`; here `ℓ = 0` is allowed, and then only `∫ K = 1` is required.

A kernel of order `ℓ ≥ 2` takes negative values on a set of positive Lebesgue measure: if `K ≥ 0`
almost everywhere, then `∫ u² K(u) du = 0` forces `K = 0` almost everywhere, against `∫ K = 1`.

The **Legendre kernel** of order `ℓ` (Tsybakov, Proposition 1.3) is
`K_ℓ(u) = ∑_{m ≤ ℓ} φ_m(0) φ_m(u) 1_{|u| ≤ 1}`, where `φ_m = √((2m + 1)/2) P_m` are the orthonormal
Legendre polynomials on `[-1, 1]`, that is
`K_ℓ(u) = ∑_{m ≤ ℓ} (2m + 1)/2 · P_m(0) P_m(u)` for `|u| ≤ 1` and `0` otherwise. As elsewhere in
Tau Ceti, `P_m(u)` is Mathlib's shifted Legendre polynomial `P*_m` at `(1 - u)/2`, written out in
the statements. By the reproducing property of the Christoffel–Darboux kernel,
`∫ q(u) K_ℓ(u) du = q(0)` for every real polynomial `q` of degree at most `ℓ`; so `K_ℓ` is a
bounded kernel of order `ℓ` for every `ℓ`.

## Main definitions

* `TauCeti.IsKernelOfOrder K ℓ`: `K` is a kernel of order `ℓ`.
* `TauCeti.legendreKernel ℓ`: the Legendre kernel `K_ℓ`.

## Main results

* `TauCeti.IsKernelOfOrder.integrable_pow_mul`: the moments `∫ u^j K(u) du`, `j ≤ ℓ`, of a kernel
  of order `ℓ` are integrals of integrable functions.
* `TauCeti.volume_neg_ne_zero_of_isKernelOfOrder`: a kernel of order `ℓ ≥ 2` is negative on a set
  of positive Lebesgue measure.
* `Polynomial.integral_eval_mul_legendreKernel`: `∫ q(u) K_ℓ(u) du = q(0)` for every real
  polynomial `q` of degree at most `ℓ`.
* `TauCeti.isKernelOfOrder_legendreKernel`: `K_ℓ` is a kernel of order `ℓ`.
* `TauCeti.exists_abs_legendreKernel_le`: `K_ℓ` is bounded.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 1.3
  (p. 5) and Proposition 1.3 and the remark before it (p. 10).
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

/-- A **kernel of order `ℓ`** (Tsybakov, Definition 1.3): an integrable function `K : ℝ → ℝ` with
`u ↦ |u|^ℓ K(u)` integrable, `∫ K = 1`, and `∫ u^j K(u) du = 0` for `1 ≤ j ≤ ℓ`. For `ℓ = 0` the
last condition is empty. -/
structure IsKernelOfOrder (K : ℝ → ℝ) (ℓ : ℕ) : Prop where
  /-- A kernel is integrable. -/
  integrable : Integrable K
  /-- The `ℓ`-th absolute moment of a kernel of order `ℓ` is finite. -/
  integrable_abs_pow_mul : Integrable fun u ↦ |u| ^ ℓ * K u
  /-- A kernel integrates to `1`. -/
  integral_eq_one : ∫ u, K u = 1
  /-- The moments of orders `1, …, ℓ` of a kernel of order `ℓ` vanish. -/
  integral_pow_mul_eq_zero : ∀ j ∈ Finset.Icc 1 ℓ, ∫ u, u ^ j * K u = 0

/-- `IsKernelOfOrder K ℓ` unfolded as a conjunction. -/
theorem isKernelOfOrder_iff {K : ℝ → ℝ} {ℓ : ℕ} :
    IsKernelOfOrder K ℓ ↔ Integrable K ∧ Integrable (fun u ↦ |u| ^ ℓ * K u) ∧ ∫ u, K u = 1 ∧
      ∀ j ∈ Finset.Icc 1 ℓ, ∫ u, u ^ j * K u = 0 :=
  ⟨fun h ↦ ⟨h.integrable, h.integrable_abs_pow_mul, h.integral_eq_one, h.integral_pow_mul_eq_zero⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- The moments `u ↦ u^j K(u)` of a kernel of order `ℓ` are integrable for `j ≤ ℓ`. -/
theorem IsKernelOfOrder.integrable_pow_mul {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsKernelOfOrder K ℓ)
    {j : ℕ} (hj : j ≤ ℓ) : Integrable fun u ↦ u ^ j * K u := by
  refine (hK.integrable.norm.add hK.integrable_abs_pow_mul.norm).mono'
    ((continuous_pow j).aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  -- `|u|^j ≤ 1 + |u|^ℓ`, by cases on `|u| ≤ 1`
  have hpow : |u| ^ j ≤ 1 + |u| ^ ℓ := by
    rcases le_total |u| 1 with hu | hu
    · linarith [pow_le_one₀ (abs_nonneg u) hu (n := j), pow_nonneg (abs_nonneg u) ℓ]
    · linarith [pow_le_pow_right₀ hu hj]
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul, abs_pow, abs_abs]
  nlinarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (K u))]

/-- A kernel of order `ℓ ≥ 2` is negative on a set of positive Lebesgue measure (Tsybakov, p. 10):
if `K ≥ 0` almost everywhere, then `∫ u² K(u) du = 0` forces `K = 0` almost everywhere, against
`∫ K = 1`. -/
theorem volume_neg_ne_zero_of_isKernelOfOrder {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsKernelOfOrder K ℓ)
    (hℓ : 2 ≤ ℓ) : volume {u | K u < 0} ≠ 0 := by
  intro h
  have hnn : 0 ≤ᵐ[volume] K := by
    simpa only [Filter.EventuallyLE, ae_iff, Pi.zero_apply, not_le] using h
  have hzero : (fun u ↦ u ^ 2 * K u) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hnn.mono fun u hu ↦ mul_nonneg (sq_nonneg u) hu)
      (hK.integrable_pow_mul hℓ)).1
      (hK.integral_pow_mul_eq_zero 2 (Finset.mem_Icc.2 ⟨one_le_two, hℓ⟩))
  have hK0 : K =ᵐ[volume] 0 := by
    filter_upwards [hzero, Measure.ae_ne volume 0] with u hu hu0
    simpa [hu0] using hu
  have h1 := hK.integral_eq_one
  rw [integral_congr_ae hK0] at h1
  simp at h1

/-- The **Legendre kernel** of order `ℓ` (Tsybakov, Proposition 1.3):
`K_ℓ(u) = ∑_{m ≤ ℓ} (2m + 1)/2 · P_m(0) P_m(u)` for `|u| ≤ 1` and `0` otherwise, with
`P_m(u) = P*_m((1 - u)/2)`, so that `P_m(0) = P*_m(1/2)`. -/
noncomputable def legendreKernel (ℓ : ℕ) : ℝ → ℝ :=
  (Icc (-1) 1).indicator fun u ↦ ∑ m ∈ Finset.range (ℓ + 1),
    (2 * m + 1 : ℝ) / 2 * ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval 2⁻¹ *
      ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval ((1 - u) / 2)

/-- Defining formula for `TauCeti.legendreKernel`. -/
theorem legendreKernel_def (ℓ : ℕ) :
    legendreKernel ℓ = (Icc (-1) 1).indicator fun u ↦ ∑ m ∈ Finset.range (ℓ + 1),
      (2 * m + 1 : ℝ) / 2 * ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval 2⁻¹ *
        ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval ((1 - u) / 2) :=
  (rfl)

/-- The value of the Legendre kernel at `u`: the sum `∑_{m ≤ ℓ} (2m + 1)/2 · P_m(0) P_m(u)` for
`|u| ≤ 1`, and `0` otherwise. -/
theorem legendreKernel_apply (ℓ : ℕ) (u : ℝ) :
    legendreKernel ℓ u = if |u| ≤ 1 then ∑ m ∈ Finset.range (ℓ + 1),
      (2 * m + 1 : ℝ) / 2 * ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval 2⁻¹ *
        ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval ((1 - u) / 2) else 0 := by
  simp only [legendreKernel_def, indicator_apply, mem_Icc, abs_le]

/-- The Legendre kernel vanishes outside `[-1, 1]`. -/
theorem legendreKernel_eq_zero_of_one_lt_abs (ℓ : ℕ) {u : ℝ} (hu : 1 < |u|) :
    legendreKernel ℓ u = 0 := by
  simp [legendreKernel_apply, hu.not_ge]

/-- For every `f` integrable on `[-1, 1]`, the product `f · K_ℓ` is integrable. -/
theorem integrable_mul_legendreKernel (ℓ : ℕ) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-1) 1)) :
    Integrable fun u ↦ f u * legendreKernel ℓ u := by
  simp only [legendreKernel_def, ← indicator_mul_right]
  exact (integrable_indicator_iff measurableSet_Icc).2
    (hf.mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc)

/-- **The reproducing property of the Legendre kernel**: `∫ q(u) K_ℓ(u) du = q(0)` for every real
polynomial `q` of degree at most `ℓ`. -/
theorem _root_.Polynomial.integral_eval_mul_legendreKernel {ℓ : ℕ} (q : ℝ[X])
    (hq : q.natDegree ≤ ℓ) :
    ∫ u, q.eval u * legendreKernel ℓ u = q.eval 0 := by
  have h := integral_eval_mul_sum_legP_mul_legP q hq 0
  rw [sub_zero, one_div] at h
  simp only [legendreKernel_def]
  simp_rw [← indicator_mul_right _ (fun u ↦ eval u q)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), ← mul_right_inj' two_ne_zero, ← h,
    ← intervalIntegral.integral_const_mul]
  -- the Legendre kernel is half the Christoffel–Darboux kernel at `y = 0`
  congr 1 with u
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The moments of the Legendre kernel: `∫ u^j K_ℓ(u) du` is `1` for `j = 0` and `0` for
`1 ≤ j ≤ ℓ`. -/
theorem integral_pow_mul_legendreKernel {ℓ j : ℕ} (hj : j ≤ ℓ) :
    ∫ u, u ^ j * legendreKernel ℓ u = if j = 0 then 1 else 0 := by
  simpa [zero_pow_eq] using
    integral_eval_mul_legendreKernel (X ^ j) ((natDegree_X_pow_le j).trans hj)

/-- **The Legendre kernel** `K_ℓ` is a kernel of order `ℓ` (Tsybakov, Proposition 1.3). -/
theorem isKernelOfOrder_legendreKernel (ℓ : ℕ) : IsKernelOfOrder (legendreKernel ℓ) ℓ where
  integrable := by
    simpa using integrable_mul_legendreKernel ℓ (f := fun _ ↦ 1) (integrableOn_const (by simp))
  integrable_abs_pow_mul :=
    integrable_mul_legendreKernel ℓ (f := fun u ↦ |u| ^ ℓ)
      (Continuous.integrableOn_Icc (by fun_prop))
  integral_eq_one := by simpa using integral_pow_mul_legendreKernel (ℓ := ℓ) (j := 0) ℓ.zero_le
  integral_pow_mul_eq_zero j hj := by
    rw [integral_pow_mul_legendreKernel (Finset.mem_Icc.1 hj).2]
    simp [Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1]

/-- The Legendre kernel is bounded: it is a polynomial on `[-1, 1]` and `0` outside. -/
theorem exists_abs_legendreKernel_le (ℓ : ℕ) : ∃ C, ∀ u, |legendreKernel ℓ u| ≤ C := by
  have hcont : ContinuousOn (legendreKernel ℓ) (Icc (-1) 1) := by
    rw [legendreKernel_def]
    refine ContinuousOn.congr ?_ fun u hu ↦ indicator_of_mem hu _
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc (-1) 1
  · exact (hC u hu).trans (le_max_left _ _)
  · simp [legendreKernel_def, indicator_of_notMem hu]

end TauCeti
