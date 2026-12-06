/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Exponential.MulPow
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.MeasureTheory.Function.Lp.Modulation

/-!
# Matrix elements of the Schrödinger representation in the Hermite basis

The real Heisenberg group, with law `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x y')`
(`TauCeti.HeisenbergGroup ℝ`), acts on functions on the line by the Schrödinger operators

  `(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)`,

whose central character is `e^{iz}`. This file computes their matrix elements
`⟪ψₘ, U(x, y, z) ψₙ⟫ = ∫ ψₘ(u) e^{i(z + yu)} ψₙ(u + x) du` in the basis of Hermite functions
`ψₙ` (`TauCeti.hermiteFunction`). With `α = (-x + iy)/√2` and `A = |α|² = (x² + y²)/2` they are
Laguerre functions,

  `E_{mn}(x, y, z) = e^{i(z - xy/2)} e^{-A/2} (n!/m!)^{1/2} α^{m-n} L_n^{(m-n)}(A)` if `n ≤ m`,
  `E_{mn}(x, y, z) = e^{i(z - xy/2)} e^{-A/2} (m!/n!)^{1/2} β^{n-m} L_m^{(n-m)}(A)` if `m < n`,

where `β = -conj α = (x + iy)/√2` (`TauCeti.hermiteMatrixElement`,
`TauCeti.hermiteMatrixElement_eq_integral`). Here `z - xy/2` is
the central coordinate of the symmetric group law, and `e^{-i(z - xy/2)} U(x, y, z)` is the
displacement operator `exp (α a† - conj α a)` of the harmonic oscillator, `a = (u + d/du)/√2`.

The proof integrates the generating function
`G_t(u) = ∑ₙ ψₙ(u) tⁿ / √n! = π^{-1/4} exp (-u²/2 + √2 t u - t²/2)`
(`TauCeti.hasSum_hermiteFunction_mul_pow`) in both slots. The Gaussian integral
`∫ e^{i(z + yu)} G_s(u) G_t(u + x) du` equals `e^{i(z - xy/2)} e^{-A/2} exp (st + αs - (conj α) t)`.
Termwise integration (`TauCeti.hasSum_integral_mul_hermiteFunction_mul_pow`) and uniqueness of
power-series coefficients (`TauCeti.eq_of_forall_hasSum_mul_pow`), first in `t` and then in `s`,
identify `E_{mn}` with `(m! n!)^{1/2}` times the coefficient of `sᵐ tⁿ`, a finite sum
(`TauCeti.hermiteMatrixElement_eq_sum`). The binomial form of `L_l^{(k-l)}`
(`Polynomial.eval_laguerre_natCast_sub`) turns this sum into the Laguerre form.

Since `U` is unitary and the `ψₙ` are orthonormal, `‖E_{mn}‖ ≤ 1`
(`TauCeti.norm_hermiteMatrixElement_le_one`); at `y = z = 0` this is the inequality
`(n!/m!)^{1/2} A^{(m-n)/2} e^{-A/2} |L_n^{(m-n)}(A)| ≤ 1` for `A ≥ 0` (`TauCeti.norm_laguerre_le`).

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §12.1.6, (2)–(9).
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-15, (4.122)–(4.123)
  and p. 125.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel / PWN, 1984, §12.1,
  (12.1.10)–(12.1.13).
-/

public section

open Complex MeasureTheory Polynomial
open scoped Nat

namespace TauCeti

/-- The matrix element `E_{mn}(x, y, z)` of the Schrödinger representation of the Heisenberg group
in the Hermite basis. With `α = (-x + iy)/√2` and `A = |α|² = (x² + y²)/2` it is
`e^{i(z - xy/2)} e^{-A/2} (n!/m!)^{1/2} α^{m-n} L_n^{(m-n)}(A)` for `n ≤ m` and
`e^{i(z - xy/2)} e^{-A/2} (m!/n!)^{1/2} (-conj α)^{n-m} L_m^{(n-m)}(A)` for `m < n`, where
`-conj α = (x + iy)/√2`. It equals `∫ ψₘ(u) e^{i(z + yu)} ψₙ(u + x) du`
(`TauCeti.hermiteMatrixElement_eq_integral`). -/
noncomputable def hermiteMatrixElement (m n : ℕ) (x y z : ℝ) : ℂ :=
  cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
    if n ≤ m then
      ↑(Real.sqrt ((n ! : ℝ) / m !)) * ((-x + y * I) / Real.sqrt 2) ^ (m - n) *
        (laguerre ((m : ℂ) - n) n).eval (((x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)
    else
      ↑(Real.sqrt ((m ! : ℝ) / n !)) * ((x + y * I) / Real.sqrt 2) ^ (n - m) *
        (laguerre ((n : ℂ) - m) m).eval (((x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)

/-- The matrix element `E_{mn}` on and below the diagonal, `n ≤ m`. -/
theorem hermiteMatrixElement_of_le {m n : ℕ} (h : n ≤ m) (x y z : ℝ) :
    hermiteMatrixElement m n x y z =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        (↑(Real.sqrt ((n ! : ℝ) / m !)) * ((-x + y * I) / Real.sqrt 2) ^ (m - n) *
          (laguerre ((m : ℂ) - n) n).eval (((x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [hermiteMatrixElement, ite_eq_left h]

/-- The matrix element `E_{mn}` above the diagonal, `m < n`. -/
theorem hermiteMatrixElement_of_lt {m n : ℕ} (h : m < n) (x y z : ℝ) :
    hermiteMatrixElement m n x y z =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        (↑(Real.sqrt ((m ! : ℝ) / n !)) * ((x + y * I) / Real.sqrt 2) ^ (n - m) *
          (laguerre ((n : ℂ) - m) m).eval (((x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [hermiteMatrixElement, ite_eq_right h.not_ge]

/-- The matrix element as a finite sum, uniformly in `m` and `n`: with `α = (-x + iy)/√2` and
`β = -conj α = (x + iy)/√2`, `E_{mn}(x, y, z)` is
`e^{i(z - xy/2)} e^{-A/2} (m!/n!)^{1/2} ∑_{j ≤ m} C(n, j) β^{n-j} α^{m-j} / (m - j)!`.
The binomial form of the Laguerre polynomials `L_l^{(k-l)}` turns either branch of the definition
into this sum. -/
theorem hermiteMatrixElement_eq_sum (m n : ℕ) (x y z : ℝ) :
    hermiteMatrixElement m n x y z =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        ((Real.sqrt (m ! : ℝ) / Real.sqrt (n ! : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (m + 1), (n.choose j : ℂ) * ((x + y * I) / Real.sqrt 2) ^ (n - j) *
            (((-x + y * I) / Real.sqrt 2) ^ (m - j) / (m - j)!)) := by
  set α : ℂ := (-x + y * I) / Real.sqrt 2
  set β : ℂ := (x + y * I) / Real.sqrt 2
  have hαβ : α * β = -(((x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    simp only [α, β]
    field_simp
    push_cast
    linear_combination ((x : ℂ) ^ 2 + y ^ 2) / 2 * h2 + (y : ℂ) ^ 2 * I_sq
  have hm : (Real.sqrt (m ! : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hn : (Real.sqrt (n ! : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq (k : ℕ) : ((k ! : ℕ) : ℂ) = Real.sqrt (k ! : ℝ) * Real.sqrt (k ! : ℝ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_natCast]
  rcases le_or_gt n m with h | h
  · -- the terms with `n < j` vanish on the right
    have hsub := Finset.sum_subset
      (f := fun j : ℕ ↦ ((n.choose j : ℂ) * β ^ (n - j) * (α ^ (m - j) / (m - j)!) : ℂ))
      (Finset.range_mono (Nat.succ_le_succ h)) fun j _ hj ↦ by
        rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
        simp [Nat.choose_eq_zero_of_lt hj]
    rw [hermiteMatrixElement_of_le h, eval_laguerre_natCast_sub, min_eq_right h, ← hsub,
      Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ m !), ofReal_div]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Nat.cast_choose ℂ hjn, Nat.cast_choose ℂ (hjn.trans h), hsq m, hsq n,
      show m - j = (m - n) + (n - j) by omega, pow_add, ← hαβ, mul_pow]
    field_simp
    simp only [α]
    ring
  · rw [hermiteMatrixElement_of_lt h, eval_laguerre_natCast_sub, min_eq_right h.le,
      Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ n !), ofReal_div]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show n - j = (n - m) + (m - j) by omega, pow_add, ← hαβ, mul_pow]
    field_simp
    simp only [β]
    ring

/-- The generating function `G_t(u) = π^{-1/4} exp (-u²/2 + √2 t u - t²/2) = ∑ₙ ψₙ(u) tⁿ / √n!` of
the Hermite functions. -/
private noncomputable def coherentState (t : ℂ) (u : ℝ) : ℂ :=
  cexp (-(u : ℂ) ^ 2 / 2 + Real.sqrt 2 * t * u - t ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi)

/-- The Gaussian integral `∫ e^{i(z + yu)} G_s(u) G_t(u + x) du`, which generates the Hermite matrix
elements in both indices. -/
private theorem integral_cexp_mul_coherentState_mul_coherentState (s t : ℂ) (x y z : ℝ) :
    ∫ u : ℝ, cexp (↑(z + y * u) * I) * coherentState s u * coherentState t (u + x) =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        cexp (s * t + (-x + y * I) / Real.sqrt 2 * s + (x + y * I) / Real.sqrt 2 * t) := by
  have hpi : (Real.sqrt (Real.sqrt Real.pi) : ℂ) * Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have h (u : ℝ) : cexp (↑(z + y * u) * I) * coherentState s u * coherentState t (u + x) =
      cexp (-1 * (u : ℂ) ^ 2 + (Real.sqrt 2 * (s + t) + y * I - x) * u +
        (z * I - x ^ 2 / 2 + Real.sqrt 2 * t * x - s ^ 2 / 2 - t ^ 2 / 2)) /
        Real.sqrt Real.pi := by
    simp only [coherentState]
    rw [← hpi]
    field_simp
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_div, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0), neg_neg, div_one]
  have hsq : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    positivity
  have hpi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hsq, mul_div_right_comm, div_self hpi0, one_mul, ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  field_simp
  push_cast
  linear_combination
    (2 * (Real.sqrt 2 : ℂ) * (s + t) ^ 2 + 8 * x * t + 4 * (s + t) * (I * y - x)) * h2
    + 2 * (Real.sqrt 2 : ℂ) * y ^ 2 * I_sq

/-- The generating function is square-integrable. -/
private theorem memLp_two_coherentState (t : ℂ) : MemLp (coherentState t) 2 := by
  have hc : Continuous (coherentState t) := by unfold coherentState; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine ((integrable_cexp_quadratic (b := 1) (by simp) (2 * Real.sqrt 2 * t)
    (-t ^ 2)).norm.div_const (Real.sqrt Real.pi)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpi : Real.sqrt (Real.sqrt Real.pi) ^ 2 = Real.sqrt Real.pi :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  simp only [coherentState, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, div_pow, hpi, ← Real.exp_natCast_mul]
  congr 2
  simp [pow_two]
  ring

/-- The Schrödinger operators `f ↦ (u ↦ e^{i(z + yu)} f(u + x))` preserve `L²`. -/
private theorem memLp_two_cexp_mul_comp_add {g : ℝ → ℂ} (hg : MemLp g 2) (x y z : ℝ) :
    MemLp (fun u : ℝ ↦ cexp (↑(z + y * u) * I) * g (u + x)) 2 := by
  have heq : (fun u : ℝ ↦ cexp (↑(z + y * u) * I) * g (u + x)) =
      fun u : ℝ ↦ cexp (z * I) * (cexp (I * y * u) * g (u + x)) := by
    funext u
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [heq]
  exact ((hg.comp_measurePreserving (measurePreserving_add_right volume x)).cexp_I_mul_ofReal_mul
    y).const_mul _

/-- The integral of `G_s` against `U(x, y, z) ψₙ`, obtained by comparing the coefficients of `tⁿ` in
the Gaussian integral. -/
private theorem integral_cexp_mul_hermiteFunction_mul_coherentState (n : ℕ) (x y z : ℝ) (s : ℂ) :
    ∫ u : ℝ, cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) * coherentState s u =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        cexp ((-x + y * I) / Real.sqrt 2 * s) *
        (((x + y * I) / Real.sqrt 2 + s) ^ n / n !) * Real.sqrt (n ! : ℝ) := by
  set K := cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2))
  set α : ℂ := (-x + y * I) / Real.sqrt 2
  set β : ℂ := (x + y * I) / Real.sqrt 2
  have hq := memLp_two_cexp_mul_comp_add (memLp_two_coherentState s) (-x) y (z - y * x)
  have h1 : ∫ u : ℝ, cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) * coherentState s u =
      ∫ v : ℝ, cexp (↑(z - y * x + y * v) * I) * coherentState s (v + -x) *
        hermiteFunction n v := by
    rw [← integral_add_right_eq_self
      (fun u : ℝ ↦ cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) * coherentState s u) (-x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [add_assoc, neg_add_cancel, add_zero]
    push_cast
    ring_nf
  have h2 (t : ℂ) : ∫ v : ℝ, cexp (↑(z - y * x + y * v) * I) * coherentState s (v + -x) *
      coherentState t v = K * cexp (s * t + α * s + β * t) := by
    rw [← integral_add_right_eq_self
      (fun v : ℝ ↦ cexp (↑(z - y * x + y * v) * I) * coherentState s (v + -x) *
        coherentState t v) x,
      ← integral_cexp_mul_coherentState_mul_coherentState]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [add_assoc, add_neg_cancel, add_zero]
    push_cast
    ring_nf
  -- Compare the coefficients of `tⁿ` in the two expansions of the Gaussian integral.
  have hcoeff := eq_of_forall_hasSum_mul_pow
    (a := fun k : ℕ ↦ (∫ v : ℝ, cexp (↑(z - y * x + y * v) * I) * coherentState s (v + -x) *
      hermiteFunction k v) / Real.sqrt (k ! : ℝ))
    (b := fun k : ℕ ↦ K * cexp (α * s) * ((β + s) ^ k / k !))
    (f := fun t ↦ K * cexp (s * t + α * s + β * t)) (fun t ↦ ?_) (fun t ↦ ?_)
  · have h := congr_fun hcoeff n
    have hn : (Real.sqrt (n ! : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    rw [h1, ← h, div_mul_cancel₀ _ hn]
  · rw [← h2]
    convert hasSum_integral_mul_hermiteFunction_mul_pow hq t using 1
    · funext k
      ring
    · simp only [coherentState]
  · have h := (NormedSpace.expSeries_div_hasSum_exp ((β + s) * t)).mul_left (K * cexp (α * s))
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    · funext k
      rw [mul_pow]
      ring
    · rw [mul_assoc K, ← Complex.exp_add,
        show α * s + (β + s) * t = s * t + α * s + β * t by ring]

/-- The integral `∫ e^{i(z + yu)} ψₙ(u + x) ψₘ(u) du` as an explicit finite sum, obtained by
comparing the coefficients of `sᵐ`. -/
private theorem integral_cexp_mul_hermiteFunction_mul_hermiteFunction (m n : ℕ) (x y z : ℝ) :
    ∫ u : ℝ, cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) * hermiteFunction m u =
      cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2)) *
        ((Real.sqrt (m ! : ℝ) / Real.sqrt (n ! : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (m + 1), (n.choose j : ℂ) * ((x + y * I) / Real.sqrt 2) ^ (n - j) *
            (((-x + y * I) / Real.sqrt 2) ^ (m - j) / (m - j)!)) := by
  set K := cexp (↑(z - x * y / 2) * I) * ↑(Real.exp (-((x ^ 2 + y ^ 2) / 2) / 2))
  set α : ℂ := (-x + y * I) / Real.sqrt 2
  set β : ℂ := (x + y * I) / Real.sqrt 2
  set c : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range (k + 1),
    (n.choose j : ℂ) * β ^ (n - j) * (α ^ (k - j) / (k - j)!) with hc
  have hf := memLp_two_cexp_mul_comp_add (memLp_two_hermiteFunction n).ofReal x y z
  -- Compare the coefficients of `sᵐ` in the two expansions of `∫ (U ψₙ) G_s`.
  have hcoeff := eq_of_forall_hasSum_mul_pow
    (a := fun k : ℕ ↦ (∫ u : ℝ, cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) *
      hermiteFunction k u) / Real.sqrt (k ! : ℝ))
    (b := fun k : ℕ ↦ K * (Real.sqrt (n ! : ℝ) / n !) * c k)
    (f := fun s ↦ ∫ u : ℝ, cexp (↑(z + y * u) * I) * hermiteFunction n (u + x) * coherentState s u)
    (fun s ↦ ?_) (fun s ↦ ?_)
  · have h := congr_fun hcoeff m
    have hm : (Real.sqrt (m ! : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hn : (Real.sqrt (n ! : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hnn : (n ! : ℂ) = Real.sqrt (n ! : ℝ) * Real.sqrt (n ! : ℝ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_natCast]
    rw [div_eq_iff hm] at h
    have hsq : (Real.sqrt (n ! : ℝ) : ℂ) / (Real.sqrt (n ! : ℝ) * Real.sqrt (n ! : ℝ)) =
        1 / Real.sqrt (n ! : ℝ) := by
      field_simp
    rw [h, hnn, hsq, hc]
    ring
  · convert hasSum_integral_mul_hermiteFunction_mul_pow hf s using 1
    -- `hasSum_integral_mul_hermiteFunction_mul_pow` applies the function of `hf` to `u`; the
    -- remaining differences are this beta redex and the unfolding of `coherentState`.
    · funext k
      rw [div_mul_eq_mul_div, mul_div_assoc]
      rfl
    · rfl
  · have h := (hasSum_add_pow_mul_exp n β α s).mul_left (K * (Real.sqrt (n ! : ℝ) / n !))
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    · funext k
      rw [hc]
      ring
    · rw [integral_cexp_mul_hermiteFunction_mul_coherentState]
      ring

/-- **Hermite matrix elements of the Schrödinger representation.** For the Schrödinger operator
`(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)`, the matrix element `⟪ψₘ, U(x, y, z) ψₙ⟫` is
`hermiteMatrixElement m n x y z`. -/
theorem hermiteMatrixElement_eq_integral (m n : ℕ) (x y z : ℝ) :
    hermiteMatrixElement m n x y z =
      ∫ u : ℝ, (hermiteFunction m u : ℂ) *
        (cexp (↑(z + y * u) * I) * hermiteFunction n (u + x)) := by
  rw [hermiteMatrixElement_eq_sum, ← integral_cexp_mul_hermiteFunction_mul_hermiteFunction]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)

/-- The Hermite matrix elements are bounded by `1`, as the matrix elements of a unitary operator
between unit vectors. -/
theorem norm_hermiteMatrixElement_le_one (m n : ℕ) (x y z : ℝ) :
    ‖hermiteMatrixElement m n x y z‖ ≤ 1 := by
  have hf := memLp_two_cexp_mul_comp_add (memLp_two_hermiteFunction n).ofReal x y z
  have hone : ∫ u : ℝ, ‖cexp (↑(z + y * u) * I) * (hermiteFunction n (u + x) : ℂ)‖ ^ 2 = 1 := by
    simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    rw [integral_add_right_eq_self (fun u ↦ hermiteFunction n u ^ 2) x]
    simpa [sq] using integral_hermiteFunction_mul_hermiteFunction n n
  rw [hermiteMatrixElement_eq_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u : ℝ, ‖(hermiteFunction m u : ℂ) *
        (cexp (↑(z + y * u) * I) * (hermiteFunction n (u + x) : ℂ))‖
      = ∫ u : ℝ, ‖cexp (↑(z + y * u) * I) * (hermiteFunction n (u + x) : ℂ) *
          hermiteFunction m u‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun u ↦ congrArg norm (mul_comm _ _))
    _ ≤ ((∫ u : ℝ, ‖cexp (↑(z + y * u) * I) * (hermiteFunction n (u + x) : ℂ)‖ ^ 2) + 1) / 2 :=
        integral_norm_mul_hermiteFunction_le hf m
    _ = 1 := by rw [hone]; norm_num

/-- **The unitarity bound for Laguerre polynomials.** For `n ≤ m` and `A ≥ 0`,
`(n!/m!)^{1/2} A^{(m-n)/2} e^{-A/2} |L_n^{(m-n)}(A)| ≤ 1`. It is the bound
`‖E_{mn}(x, 0, 0)‖ ≤ 1` at `x = √(2A)`. -/
theorem norm_laguerre_le (m n : ℕ) (hnm : n ≤ m) (A : ℝ) (hA : 0 ≤ A) :
    Real.sqrt ((n ! : ℝ) / m !) * A ^ (((m : ℝ) - n) / 2) * Real.exp (-A / 2) *
      ‖(laguerre ((m : ℝ) - n) n).eval A‖ ≤ 1 := by
  have h := norm_hermiteMatrixElement_le_one m n (Real.sqrt (2 * A)) 0 0
  have hx2 : Real.sqrt (2 * A) ^ 2 = 2 * A := Real.sq_sqrt (by positivity)
  have hA2 : (Real.sqrt (2 * A) ^ 2 + 0 ^ 2) / 2 = A := by rw [hx2]; ring
  have hα : ‖(-(Real.sqrt (2 * A) : ℂ) + ((0 : ℝ) : ℂ) * I) / Real.sqrt 2‖ = Real.sqrt A := by
    rw [ofReal_zero, zero_mul, add_zero, norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (by positivity)]
  have hL : (laguerre ((m : ℂ) - n) n).eval ((A : ℝ) : ℂ) =
      (((laguerre ((m : ℝ) - n) n).eval A : ℝ) : ℂ) := by
    have h := Polynomial.eval₂_at_apply (p := laguerre ((m : ℝ) - n) n) Complex.ofRealHom A
    rw [← Polynomial.eval_map, map_laguerre] at h
    simpa using h
  have hpow : Real.sqrt A ^ (m - n) = A ^ (((m : ℝ) - n) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA, Nat.cast_sub hnm]
    ring_nf
  rw [hermiteMatrixElement_of_le hnm, hA2, hL, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, hα, hpow, norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith

end TauCeti
