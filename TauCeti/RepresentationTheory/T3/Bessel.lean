/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.T3.Basic

/-!
# Miller's matrix elements of `T₃` as Bessel functions

In the coordinates `b = r v / 2`, `c = -r / (2 v)` of Miller's complex group `T₃` (W. Miller, Jr.,
*Lie Theory and Special Functions*, Academic Press, 1968, §3-1, (3.13)), with `v ≠ 0`, the exponent
`ω b z + ω c / z` of the multiplier representation becomes `(-ω r / 2) (w - 1 / w)` with
`w = -v z`. So the matrix elements of `T₃` on the Laurent monomials are Bessel functions of
integer order (Miller (3.14)):

`A_{lk}(r v / 2, -r / (2 v), τ) = e^{(m₀ + k) τ} (-v) ^ (l - k) J_{l - k}(-ω r)`.

Read in these coordinates, the addition theorem `A_{lk}(g h) = ∑_j A_{lj}(g) A_{jk}(h)` of the
matrix elements (Miller (3.10)) is an addition theorem for the Bessel functions of integer order.
For nonzero `v`, `v₁`, `v₂` the product of `(r₁ v₁ / 2, -r₁ / (2 v₁), 0)` and
`(r₂ v₂ / 2, -r₂ / (2 v₂), 0)` is `(r v / 2, -r / (2 v), 0)` exactly when
`r v = r₁ v₁ + r₂ v₂` and `r / v = r₁ / v₁ + r₂ / v₂`, and then

`v ^ n J_n(r) = ∑_j v₁ ^ (n - j) J_{n - j}(r₁) v₂ ^ j J_j(r₂)`.

At `(r, v) = (w, e^{iχ})`, `(r₁, v₁) = (u, 1)` and `(r₂, v₂) = (s, -e^{-iα})` the two conditions
are Graf's relations `u - s cos α = w cos χ`, `s sin α = w sin χ` (DLMF 10.23.6), and after the
substitution `j = -k` the identity is Graf's addition theorem DLMF 10.23.7 for integer order. At
`v = v₁ = v₂ = 1` it is Neumann's addition theorem DLMF 10.23.2. Both hold here for all complex
arguments, since for integer order every term is entire.

## Main statements

* `TauCeti.T3.millerMatrix_eq_besselJ`: the Bessel form of Miller's matrix elements
  (Miller (3.14)).
* `TauCeti.hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ`: the addition theorem of the matrix
  elements in the coordinates `(r, v)`.
* `TauCeti.hasSum_besselJ_mul_besselJ_mul_exp`: Graf's addition theorem for integer order
  (DLMF 10.23.7).
* `TauCeti.hasSum_besselJ_add`: Neumann's addition theorem for integer order (DLMF 10.23.2).

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Mathematics in Science and Engineering 43,
  Academic Press, 1968, §§3-1–3-3.
* NIST *Digital Library of Mathematical Functions*, §10.23, <https://dlmf.nist.gov/10.23>.
-/

public section

open Complex

namespace TauCeti

namespace T3

/-- **Bessel form of Miller's matrix elements** (Miller (3.14)): in the coordinates
`b = r v / 2`, `c = -r / (2 v)` with `v ≠ 0`,
`A_{lk}(b, c, τ) = e^{(m₀ + k) τ} (-v) ^ (l - k) J_{l - k}(-ω r)`. -/
theorem millerMatrix_eq_besselJ (ω m₀ : ℂ) (l k : ℤ) (r v τ : ℂ) (hv : v ≠ 0) :
    millerMatrix ω m₀ l k ⟨r * v / 2, -r / (2 * v), τ⟩ =
      exp ((m₀ + k) * τ) * (-v) ^ (l - k) * besselJ (l - k : ℤ) (-ω * r) := by
  have hb : ω * (r * v / 2) = -v * (-ω * r / 2) := by ring
  have hc : ω * (-r / (2 * v)) = (-v)⁻¹ * -(-ω * r / 2) := by
    field_simp
  rw [millerMatrix_eq_exp_mul_expLaurentCoeff, hb, hc,
    expLaurentCoeff_mul_mul_inv _ _ (neg_ne_zero.2 hv), expLaurentCoeff_div_two_neg_div_two,
    add_comm m₀, mul_assoc]

end T3

/-- **Addition theorem in Bessel coordinates**: if `v, v₁, v₂ ≠ 0`,
`r v = r₁ v₁ + r₂ v₂` and `r / v = r₁ / v₁ + r₂ / v₂`, then for every integer `n`,
`v ^ n J_n(r) = ∑_j v₁ ^ (n - j) J_{n - j}(r₁) v₂ ^ j J_j(r₂)`. This is the addition theorem
`TauCeti.T3.hasSum_millerMatrix_mul` of Miller's matrix elements at
`g = (r₁ v₁ / 2, -r₁ / (2 v₁), 0)` and `h = (r₂ v₂ / 2, -r₂ / (2 v₂), 0)`, whose product is
`(r v / 2, -r / (2 v), 0)`. -/
theorem hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ {r r₁ r₂ v v₁ v₂ : ℂ} (hv : v ≠ 0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hrv : r * v = r₁ * v₁ + r₂ * v₂)
    (hrv' : r / v = r₁ / v₁ + r₂ / v₂) (n : ℤ) :
    HasSum (fun j : ℤ => v₁ ^ (n - j) * besselJ (n - j : ℤ) r₁ * (v₂ ^ j * besselJ j r₂))
      (v ^ n * besselJ n r) := by
  have hmul : (⟨r₁ * v₁ / 2, -r₁ / (2 * v₁), 0⟩ * ⟨r₂ * v₂ / 2, -r₂ / (2 * v₂), 0⟩ : T3) =
      ⟨r * v / 2, -r / (2 * v), 0⟩ := by
    ext
    · simp [hrv, add_div]
    · simp only [T3.mul_c, neg_zero, exp_zero, one_mul]
      rw [neg_div, neg_div, neg_div, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap,
        div_mul_eq_div_div_swap, hrv', add_div]
      ring
    · simp
  have h := T3.hasSum_millerMatrix_mul (-1) 0 n 0 ⟨r₁ * v₁ / 2, -r₁ / (2 * v₁), 0⟩
    ⟨r₂ * v₂ / 2, -r₂ / (2 * v₂), 0⟩
  simp only [hmul, T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ hv,
    T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ hv₁, T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ hv₂,
    mul_zero, exp_zero, one_mul, neg_neg, sub_zero, Int.cast_zero] at h
  have hsign (j : ℤ) : (-v₁) ^ (n - j) * besselJ (n - j : ℤ) r₁ * ((-v₂) ^ j * besselJ j r₂) =
      (-1) ^ n * (v₁ ^ (n - j) * besselJ (n - j : ℤ) r₁ * (v₂ ^ j * besselJ j r₂)) := by
    have hn : (-1 : ℂ) ^ n = (-1) ^ (n - j) * (-1) ^ j := by
      rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), sub_add_cancel]
    rw [neg_eq_neg_one_mul v₁, neg_eq_neg_one_mul v₂, mul_zpow, mul_zpow, hn]
    ring
  rw [neg_eq_neg_one_mul v, mul_zpow] at h
  simp only [hsign] at h
  have hn : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (neg_ne_zero.2 one_ne_zero)
  exact (hasSum_mul_left_iff hn).1 (by simpa only [mul_assoc] using h)

/-- **Graf's addition theorem for integer order** (DLMF 10.23.7 at `𝒞 = J`, `ν = n`; Miller
(3.32)): if
`u - s cos α = w cos χ` and `s sin α = w sin χ` (DLMF 10.23.6), then
`J_n(w) e^{i n χ} = ∑_k J_{n + k}(u) J_k(s) e^{i k α}`, for all complex `u`, `s`, `w`, `α`, `χ`. -/
theorem hasSum_besselJ_mul_besselJ_mul_exp {u s w α χ : ℂ} (hcos : u - s * cos α = w * cos χ)
    (hsin : s * sin α = w * sin χ) (n : ℤ) :
    HasSum (fun k : ℤ => besselJ (n + k : ℤ) u * besselJ k s * exp (k * α * I))
      (besselJ n w * exp (n * χ * I)) := by
  have hexp (z : ℂ) : exp (-(z * I)) = cos z - sin z * I := by
    rw [← neg_mul, exp_mul_I, cos_neg, sin_neg, neg_mul, ← sub_eq_add_neg]
  have h := hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ (r := w) (v := exp (χ * I))
    (r₁ := u) (v₁ := 1) (r₂ := s) (v₂ := -exp (-(α * I))) (exp_ne_zero _) one_ne_zero
    (neg_ne_zero.2 (exp_ne_zero _)) ?_ ?_ n
  · rw [← (Equiv.neg ℤ).hasSum_iff] at h
    convert h using 1
    · ext k
      have hk : (-exp (-(α * I))) ^ (-k) = (-1) ^ k * exp (k * α * I) := by
        rw [zpow_neg, ← inv_zpow, exp_neg, neg_inv, inv_inv, neg_eq_neg_one_mul, mul_zpow,
          ← exp_intCast_mul, mul_assoc]
      have hpow : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
        rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
      simp only [Function.comp_apply, Equiv.neg_apply, one_zpow, one_mul, sub_neg_eq_add, hk,
        Int.cast_neg, besselJ_neg_int]
      linear_combination (-(besselJ (n + k : ℤ) u * besselJ k s * exp (k * α * I))) * hpow
    · rw [mul_comm, ← exp_intCast_mul, mul_assoc]
  · rw [exp_mul_I, hexp]
    linear_combination -hcos - I * hsin
  · rw [div_one, div_neg, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg, ← exp_neg, neg_neg,
      exp_mul_I, hexp]
    linear_combination -hcos + I * hsin

/-- **Neumann's addition theorem for integer order** (DLMF 10.23.2 at `𝒞 = J`, `ν = n`):
`J_n(u + s) = ∑_j J_{n - j}(u) J_j(s)` for all complex `u`, `s`. -/
theorem hasSum_besselJ_add (u s : ℂ) (n : ℤ) :
    HasSum (fun j : ℤ => besselJ (n - j : ℤ) u * besselJ j s) (besselJ n (u + s)) := by
  simpa using hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ (r := u + s) (r₁ := u) (r₂ := s)
    one_ne_zero one_ne_zero one_ne_zero (by ring) (by ring) n

end TauCeti
