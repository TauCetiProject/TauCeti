/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Bessel.J
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Contraction of Wigner's small `d`-functions to Bessel functions

As the spin `l` grows with the magnetic quantum numbers `p`, `q` fixed and the angle scaled as
`x / l`, Wigner's reduced matrix elements of `SU(2)` tend to Bessel functions of integer order:

`d^l_{pq}(x / l) → J_{p-q}(x)` as `l → ∞`,

with `d^l_{pq}(β) = TauCeti.SU2.wignerSmallD (2 l) (l + p) (l + q) β`. This is the limit in
which the matrix elements of the rotation group contract to those of the group of motions of
the plane. For `p = q = 0` it is the Mehler–Heine limit `P_l(cos (x / l)) → J₀(x)` of the
Legendre polynomials.

For `q ≤ p`, Edmonds's finite sum for `d^l_{pq}`, reindexed by the power of `sin (β / 2)`, is

`√(C(k + n, n) / C(e, n)) ∑ₜ (-1)ᵗ C(k, t) C(e, t + n) cos(β / 2)^(k + e - n - 2 t)
sin(β / 2)^(n + 2 t)`

with `k = l + q`, `e = l - q` and `n = p - q` (`TauCeti.SU2.wignerSmallD_add_add_eq_sum`). At
`β = x / l` the term of index `t` tends to `(-1)ᵗ (x / 2)^(2 t + n) / (t! (t + n)!)`, the term of
the power series of `J_n(x)`, and it is bounded by `|x|^(n + 2 t) / t!` uniformly in `l`, so the
sums converge by dominated convergence (Tannery's theorem). The case `p < q` follows from the
symmetry `d_{pq} = (-1)^(p - q) d_{qp}` and `J_{-n} = (-1)ⁿ J_n`.

## Main results

* `TauCeti.SU2.wignerSmallD_add_add_eq_sum`: Edmonds's sum in ascending powers of
  `sin (β / 2)`.
* `TauCeti.SU2.tendsto_wignerSmallD_besselJ`: `d^l_{pq}(x / l) → J_{p-q}(x)` for all integers
  `p`, `q` and every real `x`.
* `Polynomial.tendsto_eval_jacobi_zero_zero_cos_besselJ`: `P_l(cos (x / l)) → J₀(x)`.

The statement of the contraction follows `tendsto_wignerSmallD_besselJ` in
`SFVK/MotionGroups/Contraction.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>); the proof by dominated convergence of the finite sum
is written for the Tau Ceti API, with AI assistance (Claude).

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Volume 2, Kluwer, 1993, §9.3.4, p. 51.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.15).
* NIST *Digital Library of Mathematical Functions*, 18.11.5, <https://dlmf.nist.gov/18.11>.
-/

public section

open Finset Filter Topology
open scoped Nat

namespace TauCeti.SU2

/-- **Edmonds's sum in ascending powers of `sin (β / 2)`.** The matrix element with
row index `k + n` and column index `k` at `d = k + e` is
`√(C(k + n, n) / C(e, n)) ∑ₜ (-1)ᵗ C(k, t) C(e, t + n) cos(β / 2)^(k + e - n - 2 t)
sin(β / 2)^(n + 2 t)`, the sum over `0 ≤ t ≤ e - n`. The exponent of the cosine is a truncated
difference; where it is truncated, `C(k, t) = 0`. For `e < n` both sides vanish, the right one
through `C(e, n) = 0`. -/
theorem wignerSmallD_add_add_eq_sum (k e n : ℕ) (β : ℝ) :
    wignerSmallD (k + e) (k + n) k β =
      √(((k + n).choose n : ℝ) / e.choose n) *
        ∑ t ∈ range (e - n + 1), (-1) ^ t * ((k.choose t * e.choose (t + n) : ℕ) : ℝ) *
          Real.cos (β / 2) ^ (k + e - n - 2 * t) * Real.sin (β / 2) ^ (n + 2 * t) := by
  rcases lt_or_ge e n with hn | hn
  · rw [wignerSmallD_def, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt hn, Nat.cast_zero,
      div_zero, Real.sqrt_zero, zero_mul]
  have hd : k + e - (k + n) = e - n := by omega
  have hdk : k + e - k = e := by omega
  rw [wignerSmallD_def, ite_eq_left ⟨by omega, by omega⟩, hd, hdk, ← sum_range_reflect]
  congr 1
  · -- `(k + n)! (e - n)! / (k! e!) = C(k + n, n) / C(e, n)`.
    congr 1
    have he : (e.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    have hke : ((k ! * e ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    rw [div_eq_div_iff hke he]
    norm_cast
    rw [← Nat.add_choose_mul_factorial_mul_factorial k n,
      ← Nat.choose_mul_factorial_mul_factorial hn]
    ring
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t ≤ e - n := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [show e - n + 1 - 1 - t = e - (t + n) by omega, show e - n - (e - (t + n)) = t by omega,
      show 2 * (e - (t + n)) + (k + n) + k - (k + e) = k + e - n - 2 * t by omega,
      show 2 * (k + e) - (k + n) - k - 2 * (e - (t + n)) = n + 2 * t by omega,
      Nat.choose_symm (by omega : t + n ≤ e)]
    ring

/-- A sequence of natural numbers asymptotic to `l` is eventually less than `2 l`. -/
private theorem eventually_natCast_lt_two_mul {k : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (𝓝 1)) :
    ∀ᶠ l : ℕ in atTop, (k l : ℝ) < 2 * l := by
  filter_upwards [(tendsto_order.1 hk).2 2 one_lt_two, eventually_gt_atTop 0] with l h hl
  exact (div_lt_iff₀ (Nat.cast_pos.2 hl)).1 h

/-- Powers of `cos (x / (2 l))` with exponents `m l = O(l)` tend to `1`, by Bernoulli's
inequality and `1 - θ² / 2 ≤ cos θ`. -/
private theorem tendsto_cos_div_pow {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ l : ℕ in atTop, (m l : ℝ) ≤ C * l) (x : ℝ) :
    Tendsto (fun l : ℕ ↦ Real.cos (x / l / 2) ^ m l) atTop (𝓝 1) := by
  have hlow : Tendsto (fun l : ℕ ↦ 1 - C * x ^ 2 / 8 / l) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (C * x ^ 2 / 8))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun l ↦ (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)))
  filter_upwards [hm, eventually_gt_atTop 0] with l hl hl0
  have hb := one_add_mul_le_pow (a := Real.cos (x / l / 2) - 1)
    (by linarith [Real.neg_one_le_cos (x / l / 2)]) (m l)
  rw [add_sub_cancel] at hb
  have hc := Real.one_sub_sq_div_two_le_cos (x := x / l / 2)
  have hsq : C * l * ((x / l / 2) ^ 2 / 2) = C * x ^ 2 / 8 / l := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (x / l / 2) ^ 2 / 2),
    mul_le_mul_of_nonneg_left (by linarith : 1 - Real.cos (x / l / 2) ≤ (x / l / 2) ^ 2 / 2)
      (Nat.cast_nonneg (m l))]

/-- The limit of one term of Edmonds's sum under the contraction scaling: for sequences `k`, `e`
of upper indices with `k l / l → 1` and `e l / l → 1`, the term of index `t` at the angle `x / l`
tends to `(-1)ᵗ (x / 2)^(2 t + n) / (t! (t + n)!)`. -/
private theorem tendsto_contractionTerm {k e : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (𝓝 1))
    (he : Tendsto (fun l ↦ (e l : ℝ) / l) atTop (𝓝 1))
    (n t : ℕ) (x : ℝ) :
    Tendsto (fun l : ℕ ↦ (-1) ^ t * (((k l).choose t * (e l).choose (t + n) : ℕ) : ℝ) *
        Real.cos (x / l / 2) ^ (k l + e l - n - 2 * t) * Real.sin (x / l / 2) ^ (n + 2 * t))
      atTop (𝓝 ((-1) ^ t * (x / 2) ^ (2 * t + n) / (t ! * (t + n)!))) := by
  have hinv : Tendsto (fun l : ℕ ↦ ((l : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hθ : Tendsto (fun l : ℕ ↦ x / l / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat x).div_const 2
  -- `l sin (x / (2 l)) → x / 2`, through `θ sinc θ = sin θ`.
  have hsin : Tendsto (fun l : ℕ ↦ (l : ℝ) * Real.sin (x / l / 2)) atTop (𝓝 (x / 2)) := by
    have h := ((Real.continuous_sinc.tendsto 0).comp hθ).const_mul (x / 2)
    rw [Real.sinc_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with l hl
    have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
    rw [Function.comp_apply, ← Real.mul_sinc, ← mul_assoc]
    congr 1
    field_simp
  have hcos : Tendsto (fun l : ℕ ↦ Real.cos (x / l / 2) ^ (k l + e l - n - 2 * t)) atTop
      (𝓝 1) := by
    refine tendsto_cos_div_pow (C := 4) ?_ x
    filter_upwards [eventually_natCast_lt_two_mul hk, eventually_natCast_lt_two_mul he]
      with l h1 h2
    have h : ((k l + e l - n - 2 * t : ℕ) : ℝ) ≤ k l + e l := by
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    linarith
  have h := ((((tendsto_choose_div_pow_of_tendsto_div hk hinv t).mul
    (tendsto_choose_div_pow_of_tendsto_div he hinv (t + n))).mul hcos).mul
      (hsin.pow (n + 2 * t))).const_mul ((-1 : ℝ) ^ t)
  rw [show (-1 : ℝ) ^ t * (1 ^ t / (t ! : ℝ) * (1 ^ (t + n) / ((t + n)! : ℝ)) * 1 *
    (x / 2) ^ (n + 2 * t)) = (-1) ^ t * (x / 2) ^ (2 * t + n) / (t ! * (t + n)!) by
      rw [one_pow, one_pow, add_comm n]
      ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  rw [mul_pow, Nat.cast_mul, show n + 2 * t = t + (t + n) by omega, pow_add]
  field_simp
  ring

/-- A bound for one term of Edmonds's sum at the angle `x / l`, uniform in `l`: if both upper
indices are at most `M l`, the term of index `t` is at most `(M |x| / 2)^(n + 2 t) / t!` in
absolute value, whatever the exponent `m` of the cosine. -/
private theorem abs_contractionTerm_le {k e l : ℕ} (hl : 0 < l) {M : ℝ} (hk : (k : ℝ) ≤ M * l)
    (he : (e : ℝ) ≤ M * l) (n t m : ℕ) (x : ℝ) :
    |(-1) ^ t * ((k.choose t * e.choose (t + n) : ℕ) : ℝ) * Real.cos (x / l / 2) ^ m *
        Real.sin (x / l / 2) ^ (n + 2 * t)| ≤ (M * |x| / 2) ^ (n + 2 * t) / t ! := by
  have hN0 : 0 ≤ M * l := (Nat.cast_nonneg k).trans hk
  generalize hN : M * (l : ℝ) = N at hk he hN0
  have h1 : (k.choose t : ℝ) ≤ N ^ t / t ! :=
    (Nat.choose_le_pow_div t k).trans (by gcongr)
  have h2 : (e.choose (t + n) : ℝ) ≤ N ^ (t + n) :=
    (Nat.choose_le_pow_div (t + n) e).trans ((div_le_self (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))).trans (by gcongr))
  have h3 : |Real.cos (x / l / 2) ^ m| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 : |Real.sin (x / l / 2) ^ (n + 2 * t)| ≤ (|x| / l / 2) ^ (n + 2 * t) := by
    rw [abs_pow]
    gcongr
    exact Real.abs_sin_le_abs.trans_eq (by rw [abs_div, abs_div, Nat.abs_cast, abs_two])
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    Nat.cast_mul]
  calc (k.choose t : ℝ) * (e.choose (t + n) : ℝ) * |Real.cos (x / l / 2) ^ m| *
        |Real.sin (x / l / 2) ^ (n + 2 * t)|
      ≤ N ^ t / t ! * N ^ (t + n) * 1 * (|x| / l / 2) ^ (n + 2 * t) := by gcongr
    _ = (M * |x| / 2) ^ (n + 2 * t) / t ! := by
      rw [mul_one, div_mul_eq_mul_div, ← pow_add, show t + (t + n) = n + 2 * t by omega,
        div_mul_eq_mul_div, ← mul_pow, ← hN]
      congr 2
      field_simp

/-- The normalizing factor of Edmonds's sum tends to `1` under the contraction scaling. -/
private theorem tendsto_sqrt_choose_div_choose {k e : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (𝓝 1))
    (he : Tendsto (fun l ↦ (e l : ℝ) / l) atTop (𝓝 1)) (n : ℕ) :
    Tendsto (fun l ↦ √(((k l + n).choose n : ℝ) / (e l).choose n)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun l : ℕ ↦ ((l : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hkn : Tendsto (fun l ↦ ((k l + n : ℕ) : ℝ) / l) atTop (𝓝 1) := by
    have h := hk.add (hinv.const_mul (n : ℝ))
    rw [mul_zero, add_zero] at h
    exact h.congr fun l ↦ by rw [Nat.cast_add, add_div, div_eq_mul_inv (n : ℝ)]
  have h := ((tendsto_choose_div_pow_of_tendsto_div hkn hinv n).div
    (tendsto_choose_div_pow_of_tendsto_div he hinv n) (by positivity)).sqrt
  rw [div_self (by positivity), Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hl))]

/-- Tannery's theorem for Edmonds's sum: under the contraction scaling, the normalized sum over
all `t` tends to the power series of the Bessel function `J_n`. -/
private theorem tendsto_sqrt_mul_tsum_contractionTerm {k e : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (𝓝 1))
    (he : Tendsto (fun l ↦ (e l : ℝ) / l) atTop (𝓝 1))
    (n : ℕ) (x : ℝ) :
    Tendsto (fun l : ℕ ↦ √(((k l + n).choose n : ℝ) / (e l).choose n) *
        ∑' t : ℕ, (-1) ^ t * (((k l).choose t * (e l).choose (t + n) : ℕ) : ℝ) *
          Real.cos (x / l / 2) ^ (k l + e l - n - 2 * t) * Real.sin (x / l / 2) ^ (n + 2 * t))
      atTop (𝓝 (∑' t : ℕ, (-1) ^ t * (x / 2) ^ (2 * t + n) / (t ! * (t + n)!))) := by
  have hsum : Summable fun t : ℕ ↦ (2 * |x| / 2) ^ (n + 2 * t) / (t ! : ℝ) :=
    ((Real.summable_pow_div_factorial ((2 * |x| / 2) ^ 2)).mul_left
      ((2 * |x| / 2) ^ n)).congr fun t ↦ by rw [pow_add, pow_mul]; ring
  have h := tendsto_tsum_of_dominated_convergence hsum
    (fun t ↦ tendsto_contractionTerm hk he n t x) (by
      filter_upwards [eventually_natCast_lt_two_mul hk, eventually_natCast_lt_two_mul he,
        eventually_gt_atTop 0] with l h1 h2 hl0 t
      rw [Real.norm_eq_abs]
      exact abs_contractionTerm_le hl0 h1.le h2.le n t _ x)
  simpa only [one_mul] using (tendsto_sqrt_choose_div_choose hk he n).mul h

/-- The contraction for `q ≤ p`, with the limit written as the power series of `J_{p-q}(x)`. -/
private theorem tendsto_wignerSmallD_tsum {p q : ℤ} (hqp : q ≤ p) (x : ℝ) :
    Tendsto (fun l : ℕ ↦
        wignerSmallD (2 * l) ((l : ℤ) + p).toNat ((l : ℤ) + q).toNat (x / l)) atTop
      (𝓝 (∑' t : ℕ, (-1) ^ t * (x / 2) ^ (2 * t + (p - q).toNat) /
        (t ! * (t + (p - q).toNat)!))) := by
  -- The upper indices `l ± q` are asymptotic to `l`.
  have hc (c : ℤ) : Tendsto (fun l : ℕ ↦ ((((l : ℤ) + c).toNat : ℕ) : ℝ) / l) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop c.natAbs, eventually_ne_atTop 0] with l hl hl0
    have hcast : ((((l : ℤ) + c).toNat : ℕ) : ℝ) = (l : ℝ) + c := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (by omega : 0 ≤ (l : ℤ) + c))
    rw [hcast, add_div, div_self (Nat.cast_ne_zero.2 hl0), div_eq_mul_inv]
  have h := tendsto_sqrt_mul_tsum_contractionTerm (hc q) (hc (-q)) (p - q).toNat x
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max p.natAbs q.natAbs)] with l hl
  have h2l : 2 * l = ((l : ℤ) + q).toNat + ((l : ℤ) + -q).toNat := by omega
  have hi : ((l : ℤ) + p).toNat = ((l : ℤ) + q).toNat + (p - q).toNat := by omega
  have hn : (p - q).toNat ≤ ((l : ℤ) + -q).toNat := by omega
  rw [h2l, hi, wignerSmallD_add_add_eq_sum, ← h2l,
    tsum_eq_sum (s := range (((l : ℤ) + -q).toNat - (p - q).toNat + 1)) fun t ht ↦ by
      rw [Nat.choose_eq_zero_of_lt (n := ((l : ℤ) + -q).toNat) (by
        have := mem_range.not.1 ht
        omega), mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul]]

/-- The contraction for `q ≤ p`, with complex values. -/
private theorem tendsto_wignerSmallD_besselJ_of_le {p q : ℤ} (hqp : q ≤ p) (x : ℝ) :
    Tendsto (fun l : ℕ ↦
        (wignerSmallD (2 * l) ((l : ℤ) + p).toNat ((l : ℤ) + q).toNat (x / l) : ℂ)) atTop
      (𝓝 (Complex.besselJ ((p - q).toNat : ℕ) x)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_wignerSmallD_tsum hqp x)
  rwa [Complex.ofReal_tsum, show (fun t : ℕ ↦ (((-1) ^ t * (x / 2) ^ (2 * t + (p - q).toNat) /
      (t ! * (t + (p - q).toNat)!) : ℝ) : ℂ)) = fun t : ℕ ↦ (-1) ^ t *
      ((x : ℂ) / 2) ^ (2 * t + (p - q).toNat) / (t ! * (t + (p - q).toNat)!) by
    funext t
    push_cast
    rfl, (Complex.hasSum_besselJ_natCast (p - q).toNat (x : ℂ)).tsum_eq] at h

/-- **Contraction of Wigner's small `d`-functions to Bessel functions**: for fixed integers `p`,
`q` and every real `x`, `d^l_{pq}(x / l) → J_{p-q}(x)` as `l → ∞`, where
`d^l_{pq}(β) = wignerSmallD (2 l) (l + p) (l + q) β` is the matrix element of spin `l`. The
indices `l + p` and `l + q` are natural numbers once `l ≥ |p|, |q|`; the values of the sequence
at smaller `l` do not affect the limit. -/
theorem tendsto_wignerSmallD_besselJ (p q : ℤ) (x : ℝ) :
    Tendsto (fun l : ℕ ↦
        (wignerSmallD (2 * l) ((l : ℤ) + p).toNat ((l : ℤ) + q).toNat (x / l) : ℂ)) atTop
      (𝓝 (Complex.besselJ (p - q : ℤ) x)) := by
  rcases le_total q p with hqp | hpq
  · have h := tendsto_wignerSmallD_besselJ_of_le hqp x
    rwa [← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg (sub_nonneg.2 hqp)] at h
  · -- `d_{pq} = (-1)^(p - q) d_{qp}` and `J_{-n} = (-1)ⁿ J_n`.
    have h := (tendsto_wignerSmallD_besselJ_of_le hpq x).const_mul ((-1 : ℂ) ^ (q - p).toNat)
    rw [show ((p - q : ℤ) : ℂ) = -((q - p : ℤ) : ℂ) by push_cast; ring, Complex.besselJ_neg_int,
      ← Int.toNat_of_nonneg (sub_nonneg.2 hpq), zpow_natCast, Int.cast_natCast]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (max p.natAbs q.natAbs)] with l hl
    rw [wignerSmallD_swap (2 * l) ((l : ℤ) + p).toNat, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_pow_congr (m := ((l : ℤ) + p).toNat + ((l : ℤ) + q).toNat) (n := (q - p).toNat)
        (by simp only [Nat.even_iff]; omega)]

end TauCeti.SU2

namespace Polynomial

/-- **The Mehler–Heine limit for Legendre polynomials**: `P_l(cos (x / l)) → J₀(x)` as `l → ∞`
for every real `x`, with `P_l = Polynomial.jacobi 0 0 l`. -/
theorem tendsto_eval_jacobi_zero_zero_cos_besselJ (x : ℝ) :
    Tendsto (fun l : ℕ ↦ (((jacobi (0 : ℝ) 0 l).eval (Real.cos (x / l)) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.besselJ 0 x)) := by
  simpa only [add_zero, Int.toNat_natCast, TauCeti.SU2.wignerSmallD_two_mul_self, sub_self,
    Int.cast_zero] using TauCeti.SU2.tendsto_wignerSmallD_besselJ 0 0 x

end Polynomial
