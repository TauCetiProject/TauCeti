/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality

/-!
# Kernels of order `ℓ` and the Legendre kernels

A **kernel of order `ℓ`** (Tsybakov, Definition 1.3) is an integrable function `K : ℝ → ℝ` with
`∫ |u|^ℓ |K u| du < ∞`, `∫ K = 1` and vanishing moments `∫ u^j K(u) du = 0` for `1 ≤ j ≤ ℓ`.
Tsybakov takes `ℓ ≥ 1`; here `ℓ = 0` is allowed, and then only `∫ K = 1` is required.

In kernel density estimation, the vanishing moments cancel the terms of degrees `1` through `ℓ`
in the Taylor expansion of a smooth density. This leaves only the Taylor remainder to bound
in the bias. The Legendre kernels give bounded, compactly supported examples of every order.

A kernel of order `ℓ ≥ 2` takes negative values on a set of positive Lebesgue measure: if `K ≥ 0`
almost everywhere, then `∫ u² K(u) du = 0` forces `K = 0` almost everywhere, against `∫ K = 1`.

The **Legendre kernel** of order `ℓ` (Tsybakov, Proposition 1.3) is
`K_ℓ(u) = ∑_{m ≤ ℓ} φ_m(0) φ_m(u) 1_{|u| ≤ 1}`, where `φ_m = √((2m + 1)/2) P_m` are the orthonormal
Legendre polynomials on `[-1, 1]`, that is
`K_ℓ(u) = ∑_{m ≤ ℓ} (2m + 1)/2 · P_m(0) P_m(u)` for `|u| ≤ 1` and `0` otherwise. As elsewhere in
Tau Ceti, `P_m(u)` is Mathlib's shifted Legendre polynomial `P*_m` at `(1 - u)/2`, written out in
the statements. On `[-1, 1]` the kernel `K_ℓ(·)` is the Christoffel–Darboux kernel
`TauCeti.OrthogonalPolynomials.cdKernel` of the Jacobi system `Pₘ^{(0,0)} = P_m` at the point `0`,
so its reproducing property gives `∫ q(u) K_ℓ(u) du = q(0)` for every real polynomial `q` of degree
at most `ℓ`; hence `K_ℓ` is a bounded kernel of order `ℓ` for every `ℓ`. Conversely, every kernel
of order `ℓ` reproduces the polynomials of degree at most `ℓ` at `0` in the same way.

## Main definitions

* `TauCeti.IsKernelOfOrder K ℓ`: `K` is a kernel of order `ℓ`.
* `TauCeti.legendreKernel ℓ`: the Legendre kernel `K_ℓ`.

## Main results

* `TauCeti.IsKernelOfOrder.mono`, `TauCeti.isKernelOfOrder_zero_iff`: a kernel of order `ℓ` is a
  kernel of every lower order, and a kernel of order `0` is an integrable function with integral
  `1`.
* `TauCeti.IsKernelOfOrder.integrable_pow_mul`: the moments `∫ u^j K(u) du`, `j ≤ ℓ`, of a kernel
  of order `ℓ` are integrals of integrable functions.
* `TauCeti.IsKernelOfOrder.integral_pow_mul`, `TauCeti.IsKernelOfOrder.integrable_eval_mul`,
  `TauCeti.IsKernelOfOrder.integral_eval_mul`: the moments of a kernel of order `ℓ`, and
  `∫ q(u) K(u) du = q(0)`, with an integrable integrand, for every real polynomial `q` of degree
  at most `ℓ`.
* `TauCeti.volume_neg_ne_zero_of_isKernelOfOrder`: a kernel of order `ℓ ≥ 2` is negative on a set
  of positive Lebesgue measure.
* `TauCeti.legendreKernel_eq_indicator_cdKernel`: `K_ℓ` is the Christoffel–Darboux kernel of the
  Legendre polynomials at `0` on `[-1, 1]`, and `0` outside.
* `TauCeti.isKernelOfOrder_legendreKernel`: `K_ℓ` is a kernel of order `ℓ`, so its moments and
  its reproducing property `∫ q(u) K_ℓ(u) du = q(0)`, for real polynomials `q` of degree at most
  `ℓ`, are the general `TauCeti.IsKernelOfOrder.integral_pow_mul` and
  `TauCeti.IsKernelOfOrder.integral_eval_mul`.
* `TauCeti.exists_abs_legendreKernel_le`: `K_ℓ` is bounded.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 1.3
  (p. 5) and Proposition 1.3 and the remark before it (p. 10).
-/

public section

open MeasureTheory Polynomial Set TauCeti.OrthogonalPolynomials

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

/-- A kernel of order `ℓ` is a kernel of every order `m ≤ ℓ`. -/
theorem IsKernelOfOrder.mono {K : ℝ → ℝ} {ℓ m : ℕ} (hK : IsKernelOfOrder K ℓ) (hm : m ≤ ℓ) :
    IsKernelOfOrder K m where
  integrable := hK.integrable
  integrable_abs_pow_mul := (hK.integrable_pow_mul hm).norm.mono'
    (((continuous_abs.pow m).aestronglyMeasurable).mul hK.integrable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ by simp)
  integral_eq_one := hK.integral_eq_one
  integral_pow_mul_eq_zero j hj := hK.integral_pow_mul_eq_zero j (Finset.Icc_subset_Icc_right hm hj)

/-- A kernel of order `0` is an integrable function with integral `1`. -/
@[simp]
theorem isKernelOfOrder_zero_iff {K : ℝ → ℝ} :
    IsKernelOfOrder K 0 ↔ Integrable K ∧ ∫ u, K u = 1 := by
  simp [isKernelOfOrder_iff]

/-- The moments of a kernel of order `ℓ`: `∫ u^j K(u) du` is `1` for `j = 0` and `0` for
`1 ≤ j ≤ ℓ`. -/
theorem IsKernelOfOrder.integral_pow_mul {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsKernelOfOrder K ℓ) {j : ℕ}
    (hj : j ≤ ℓ) : ∫ u, u ^ j * K u = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using hK.integral_eq_one
  · simp only [hj0, ↓reduceIte]
    exact hK.integral_pow_mul_eq_zero j (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hj0, hj⟩)

/-- The product of a kernel of order `ℓ` and a polynomial of degree at most `ℓ` is integrable. -/
theorem IsKernelOfOrder.integrable_eval_mul {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsKernelOfOrder K ℓ)
    (q : ℝ[X]) (hq : q.natDegree ≤ ℓ) : Integrable fun u ↦ q.eval u * K u := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i hi ↦
    (hK.integrable_pow_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul _

/-- A kernel of order `ℓ` reproduces the polynomials of degree at most `ℓ` at `0`:
`∫ q(u) K(u) du = q(0)`. -/
theorem IsKernelOfOrder.integral_eval_mul {K : ℝ → ℝ} {ℓ : ℕ} (hK : IsKernelOfOrder K ℓ)
    (q : ℝ[X]) (hq : q.natDegree ≤ ℓ) : ∫ u, q.eval u * K u = q.eval 0 := by
  have hsum (u : ℝ) : q.eval u * K u =
      ∑ i ∈ Finset.range (ℓ + 1), q.coeff i * (u ^ i * K u) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i hi ↦
    (hK.integrable_pow_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul _]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_const_mul, hK.integral_pow_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]]
  simp [coeff_zero_eq_eval_zero]

/-- A kernel of order `ℓ ≥ 2` is negative on a set of positive Lebesgue measure
(Tsybakov, p. 10). -/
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

/-- The Legendre kernel is measurable for every order. -/
@[fun_prop] theorem measurable_legendreKernel (ℓ : ℕ) : Measurable (legendreKernel ℓ) := by
  rw [legendreKernel_def]
  exact Measurable.indicator (Continuous.measurable (by fun_prop)) measurableSet_Icc

/-- For every `f` integrable on `[-1, 1]`, the product `f · K_ℓ` is integrable. -/
theorem integrable_mul_legendreKernel (ℓ : ℕ) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-1) 1)) :
    Integrable fun u ↦ f u * legendreKernel ℓ u := by
  simp only [legendreKernel_def, ← indicator_mul_right]
  exact (integrable_indicator_iff measurableSet_Icc).2
    (hf.mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc)

/-- On `[-1, 1]` the Legendre kernel `K_ℓ(u)` is the Christoffel–Darboux kernel `K_ℓ(0, u)` of the
Jacobi polynomials `Pₘ^{(0,0)} = P_m` and their measure, Lebesgue measure on `(-1, 1)`; it vanishes
outside `[-1, 1]`. -/
theorem legendreKernel_eq_indicator_cdKernel (ℓ : ℕ) :
    legendreKernel ℓ = (Icc (-1) 1).indicator (cdKernel (jacobiMeasure 0 0) (jacobi 0 0) ℓ 0) := by
  have hnorm (m : ℕ) : normSq (jacobiMeasure 0 0) (jacobi 0 0) m = 2 / (2 * m + 1) := by
    rw [normSq_def, pairing_jacobiMeasure_zero_zero,
      integral_jacobi_zero_zero_mul_jacobi_zero_zero, ite_eq_left_iff]
    exact fun h ↦ (h rfl).elim
  rw [legendreKernel_def]
  congr 1 with u
  simp only [cdKernel_def, hnorm, jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, eval_mul,
    eval_C, eval_sub, eval_one, eval_X, sub_zero, mul_one, map_div₀, map_one, map_ofNat]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp

/-- The reproducing property of the Legendre kernel, `∫ q(u) K_ℓ(u) du = q(0)` for every real
polynomial `q` of degree at most `ℓ`. -/
private theorem integral_eval_mul_legendreKernel {ℓ : ℕ} (q : ℝ[X])
    (hq : q.natDegree ≤ ℓ) :
    ∫ u, q.eval u * legendreKernel ℓ u = q.eval 0 := by
  rw [← integral_mul_cdKernel_of_natDegree_le
    (isOrthogonalityMeasure_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num))
    (isOrthogonal_jacobi (by norm_num) (by norm_num)) hq 0, legendreKernel_eq_indicator_cdKernel]
  simp_rw [← indicator_mul_right _ (fun u ↦ eval u q)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioo, jacobiMeasure_zero_zero]

/-- **The Legendre kernel** `K_ℓ` is a kernel of order `ℓ` (Tsybakov, Proposition 1.3). -/
theorem isKernelOfOrder_legendreKernel (ℓ : ℕ) : IsKernelOfOrder (legendreKernel ℓ) ℓ where
  integrable := by
    simpa using integrable_mul_legendreKernel ℓ (f := fun _ ↦ 1) (integrableOn_const (by simp))
  integrable_abs_pow_mul :=
    integrable_mul_legendreKernel ℓ (f := fun u ↦ |u| ^ ℓ)
      (Continuous.integrableOn_Icc (by fun_prop))
  integral_eq_one := by simpa using integral_eval_mul_legendreKernel (ℓ := ℓ) 1 (by simp)
  integral_pow_mul_eq_zero j hj := by
    obtain ⟨hj1, hjℓ⟩ := Finset.mem_Icc.1 hj
    simpa [zero_pow (Nat.one_le_iff_ne_zero.1 hj1)] using
      integral_eval_mul_legendreKernel (X ^ j) ((natDegree_X_pow_le j).trans hjℓ)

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
