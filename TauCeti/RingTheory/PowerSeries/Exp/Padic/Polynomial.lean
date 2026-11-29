/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Algebra.Polynomial.ExpDerivFactor
public import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import Mathlib.Algebra.Algebra.Rat
import TauCeti.NumberTheory.Padics.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Entire.Eval
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Basic

/-!
# Exponential polynomials over `p`-adic algebras

For a polynomial `Q` and frequency `ψ` over an algebra `A` over `ℚ_[p]` (retaining the rational
algebra structure `[Algebra ℚ A]` used by `PowerSeries.exp`), the exponential polynomial
`Q(X) exp(ψ X)` is represented formally as the power series
`(Q : PowerSeries A) * PowerSeries.rescale ψ (PowerSeries.exp A)`. This file establishes
`r`-weighted coefficient bounds and analytic evaluations for `Q(X) exp(ψ X)` and its formal
derivatives:

* Over an ultrametric seminormed commutative `ℚ_[p]`-algebra `A`, if `‖Q.coeff j‖ * r ^ j ≤ M` for
  all `j` and `‖ψ‖ * r ≤ p ^ (-1 / (p - 1))` (with `r ≥ 0`), then the coefficients of
  `Q(X) exp(ψ X)` satisfy the same `r`-weighted bound `M`
  (`PowerSeries.norm_coeff_coe_mul_rescale_exp_mul_pow_le`), and for `r > 0` those of its `m`-th
  formal derivative satisfy the bound `max r⁻¹ ‖ψ‖ ^ m * M`
  (`PowerSeries.norm_coeff_iterate_derivative_coe_mul_rescale_exp_mul_pow_le`).
* Over a complete normed commutative `ℚ_[p]`-algebra `A`, whenever `‖ψ * x‖ < p ^ (-1 / (p - 1))`,
  the series `Q(X) exp(ψ X)` converges at `x` to `Q.eval x * NormedSpace.exp (ψ * x)`
  (`PowerSeries.hasSum_coeff_coe_mul_rescale_exp`), and its `m`-th formal derivative converges at
  `x` to `(Polynomial.expDerivFactor ψ m Q).eval x * NormedSpace.exp (ψ * x)`
  (`PowerSeries.hasSum_coeff_iterate_derivative_coe_mul_rescale_exp`).

Together with `PowerSeries.iterate_derivative_coe_mul_rescale_exp`, which expresses the formal
derivatives of `Q(X) exp(ψ X)` via `Polynomial.expDerivFactor`, these coefficient bounds and
evaluations of exponential polynomials and their derivatives are the estimates used by Baker's
`p`-adic method over `ℂ_[p]` on discs of radius `r > 1`.

## Main results

* `PowerSeries.norm_coeff_coe_mul_rescale_exp_mul_pow_le`,
  `PowerSeries.norm_coeff_iterate_derivative_coe_mul_rescale_exp_mul_pow_le`: weighted coefficient
  bounds for `(Q : A⟦X⟧) * exp(ψ X)` and its `m`-th formal derivative.
* `PowerSeries.hasSum_coeff_coe_mul_rescale_exp`,
  `PowerSeries.hasSum_coeff_iterate_derivative_coe_mul_rescale_exp`: for
  `‖ψ * x‖ < p ^ (-(p - 1)⁻¹)` in complete `A`, `∑ coeff k (Q(X) exp(ψ X)) * x ^ k` sums to
  `Q.eval x * NormedSpace.exp (ψ * x)` (and analogously for the `m`-th formal derivative).

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press (1975), Chapter 2.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58,
  Chapter IV, §1.
* M. Karatarakis, `ExpSeries.lean` in `mkaratarakis/mathlib4`, commit
  `65cdef5722194f07709ab40ff46eede531f52f5d`, `Mathlib/NumberTheory/Transcendental/Baker/Padic/`.
-/

public section

namespace PowerSeries

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

section SeminormedCommRing

-- Retain the caller's rational algebra structure, which occurs in `PowerSeries.exp`.
variable {A : Type*} [SeminormedCommRing A] [IsUltrametricDist A]
  [Algebra ℚ A] [NormedAlgebra ℚ_[p] A]

/-- **Coefficient bound for a `p`-adic exponential polynomial.** If `‖Q.coeff j‖ * r ^ j ≤ M` for
all `j` and `‖ψ‖ * r ≤ p ^ (-1 / (p - 1))` (`r ≥ 0`), then the coefficients of `Q(X) exp(ψ X)`
satisfy the same `r`-weighted bound `M`. -/
theorem norm_coeff_coe_mul_rescale_exp_mul_pow_le {Q : A[X]} {ψ : A}
    {r M : ℝ} (hr : 0 ≤ r) (hQ : ∀ j, ‖Q.coeff j‖ * r ^ j ≤ M)
    (hψ : ‖ψ‖ * r ≤ (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹)) (k : ℕ) :
    ‖coeff k ((Q : PowerSeries A) * rescale ψ (exp A))‖ * r ^ k ≤ M := by
  have hpos : 0 < (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have hratio : (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖ψ‖ * r ≤ 1 := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ p)] at hψ
    simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_left hψ hpos.le
  have hne := Finset.HasAntidiagonal.nonempty_antidiagonal k
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_right (hne.norm_sum_le_sup'_norm _) (pow_nonneg hr k)).trans ?_
  rw [Finset.sup'_mul₀ (pow_nonneg hr k)]
  refine Finset.sup'_le hne _ fun q hq ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hq, pow_add]
  rcases eq_or_ne q.2 0 with hq2 | hq2
  · simp only [hq2, coeff_zero_eq_constantCoeff, constantCoeff_rescale, constantCoeff_exp,
      mul_one, pow_zero]
    simpa [Polynomial.coeff_coe] using hQ q.1
  · calc
      ‖coeff q.1 (Q : PowerSeries A) * coeff q.2 (rescale ψ (exp A))‖ * (r ^ q.1 * r ^ q.2)
          ≤ ‖coeff q.1 (Q : PowerSeries A)‖ * ‖coeff q.2 (rescale ψ (exp A))‖ *
              (r ^ q.1 * r ^ q.2) :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
      _ = (‖Q.coeff q.1‖ * r ^ q.1) * (‖coeff q.2 (rescale ψ (exp A))‖ * r ^ q.2) := by
          simp only [Polynomial.coeff_coe]; ring
      _ ≤ M * 1 := by
          refine mul_le_mul (hQ q.1) ?_ (by positivity)
            ((mul_nonneg (norm_nonneg _) (pow_nonneg hr 0)).trans (hQ 0))
          exact (norm_coeff_rescale_exp_mul_pow_le_of_ne_zero ψ hr hq2).trans
            (pow_le_one₀ (by positivity) hratio)
      _ = M := mul_one M

/-- Weighted coefficient bound for the `m`-th formal derivative of a `p`-adic exponential
polynomial `Q(X) exp(ψ X)`: if `0 < r`, `‖ψ‖ * r ≤ p ^ (-1 / (p - 1))`, and
`∀ j, ‖Q.coeff j‖ * r ^ j ≤ M`, then every `r`-weighted coefficient of
`(d⁄dX)^[m] (Q(X) exp(ψ X))` is at most `max r⁻¹ ‖ψ‖ ^ m * M`. -/
theorem norm_coeff_iterate_derivative_coe_mul_rescale_exp_mul_pow_le (Q : A[X])
    {ψ : A} {r M : ℝ} (hr : 0 < r) (hψ : ‖ψ‖ * r ≤ (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹))
    (hQ : ∀ j, ‖Q.coeff j‖ * r ^ j ≤ M) (m k : ℕ) :
    ‖coeff k ((d⁄dX)^[m] ((Q : PowerSeries A) * rescale ψ (exp A)))‖ * r ^ k ≤
      max r⁻¹ ‖ψ‖ ^ m * M := by
  rw [iterate_derivative_coe_mul_rescale_exp]
  exact norm_coeff_coe_mul_rescale_exp_mul_pow_le hr.le
    (Polynomial.norm_coeff_expDerivFactor_mul_pow_le ψ hr hQ m) hψ k

end SeminormedCommRing

section NormedCommRing

-- Retain the caller's rational algebra structure, which occurs in `PowerSeries.exp`.
variable {A : Type*} [NormedCommRing A] [Algebra ℚ A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

/-- **Value of a `p`-adic exponential polynomial** inside the disc of convergence: when `A` is
complete and `‖ψ * x‖ < p ^ (-1 / (p - 1))`, the power series `Q(X) exp(ψ X)` evaluated at `x`
converges to `Q.eval x * NormedSpace.exp (ψ * x)`. -/
theorem hasSum_coeff_coe_mul_rescale_exp (Q : A[X]) {ψ x : A}
    (h : ‖ψ * x‖ < (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹)) :
    HasSum (fun k => coeff k ((Q : PowerSeries A) * rescale ψ (exp A)) * x ^ k)
      (Q.eval x * NormedSpace.exp (ψ * x)) := by
  have hf_norm : Summable fun i => ‖coeff i (Q : PowerSeries A) • x ^ i‖ :=
    (isEntire_coe Q).summable_norm_smul_pow x
  have hmem : ψ * x ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℚ_[p] A).radius :=
    TauCeti.PadicExp.mem_eball_expSeries_of_norm_lt (K := ℚ_[p])
      (by simpa [TauCeti.amiceRadius_zero] using h)
  have hg_norm : Summable fun j => ‖coeff j (rescale ψ (exp A)) • x ^ j‖ := by
    refine (NormedSpace.norm_expSeries_summable_of_mem_ball' (ψ * x) hmem).congr fun j => ?_
    apply congrArg norm
    simp only [coeff_rescale, coeff_exp, smul_eq_mul,
      ← RingHom.map_rat_algebraMap (algebraMap ℚ_[p] A), Algebra.smul_def, map_inv₀,
      map_natCast, one_div, mul_pow]
    ring
  have hsum := hasSum_evalAt_mul_of_summable_norm hf_norm hg_norm
  rw [evalAt_coe, Polynomial.coe_aeval_eq_eval, evalAt_rescale, smul_eq_mul, evalAt_exp] at hsum
  simpa only [smul_eq_mul] using hsum

/-- Inside `‖ψ * x‖ < p ^ (-1 / (p - 1))`, the `m`-th formal derivative of `Q(X) exp(ψ X)`
converges at `x` to `(Polynomial.expDerivFactor ψ m Q).eval x * NormedSpace.exp (ψ * x)`. -/
theorem hasSum_coeff_iterate_derivative_coe_mul_rescale_exp (Q : A[X]) {ψ x : A} (m : ℕ)
    (h : ‖ψ * x‖ < (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹)) :
    HasSum (fun k => coeff k ((d⁄dX)^[m] ((Q : PowerSeries A) * rescale ψ (exp A))) * x ^ k)
      ((Polynomial.expDerivFactor ψ m Q).eval x * NormedSpace.exp (ψ * x)) := by
  simp_rw [iterate_derivative_coe_mul_rescale_exp]
  exact hasSum_coeff_coe_mul_rescale_exp (Polynomial.expDerivFactor ψ m Q) h

end NormedCommRing

end PowerSeries
