/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.T3
public import TauCeti.Analysis.SpecialFunctions.Bessel.J
import TauCeti.Analysis.SpecialFunctions.Bessel.Generating

/-!
# The Bessel form of Miller's matrix elements of `T₃`

In the coordinates `b = r v / 2`, `c = -r / (2 v)` of Miller's group `T₃` (Miller (3.13)), with
`v ≠ 0`, the matrix elements of the multiplier representation are Bessel functions of integer
order (Miller (3.14)):

`A_{lk}(r v / 2, -r / (2 v), τ) = e^{(m₀ + k) τ} (-v)^{l - k} J_{l - k}(-ω r)`.

Read through this form, the addition theorem `A_{lk}(g h) = ∑_j A_{lj}(g) A_{jk}(h)` of the matrix
elements is Graf's addition theorem for Bessel functions in Miller's form (3.32): if
`r v = r₁ v₁ + r₂ v₂` and `r / v = r₁ / v₁ + r₂ / v₂`, then
`v^n J_n(r) = ∑_j v₁^{n - j} J_{n - j}(r₁) v₂^j J_j(r₂)`. For `v = v₁ = v₂ = 1` this is Neumann's
addition theorem `Complex.hasSum_besselJ_addition`, and for unit `v`, `v₁`, `v₂` it is Graf's
theorem for a triangle with sides `r₁`, `r₂`, `r`.

## Main statements

* `TauCeti.T3.millerMatrix_eq_besselJ`: the Bessel form of the matrix elements.
* `Complex.hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ`: Graf's addition theorem in Miller's
  form.

The Bessel form is formalized under the same name, up to the `T3` namespace, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0, `SFVK/MotionGroups/Miller.lean`), through
the regularized `₀F₁`; the proof here was not ported from it and goes instead through
`TauCeti.expLaurentCoeff`.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §3-1, (3.13)–(3.15),
  p. 56, and §3-4, (3.32), p. 63.
-/

public section

open Complex

namespace TauCeti.T3

/-- **Bessel form of Miller's matrix elements** (Miller (3.13)–(3.14)): for `b = r v / 2`,
`c = -r / (2 v)` with `v ≠ 0`, `A_{lk}(b, c, τ) = e^{(m₀ + k) τ} (-v)^{l - k} J_{l - k}(-ω r)`. -/
theorem millerMatrix_eq_besselJ (ω m₀ : ℂ) (l k : ℤ) (r v τ : ℂ) (hv : v ≠ 0) :
    millerMatrix ω m₀ l k ⟨r * v / 2, -r / (2 * v), τ⟩ =
      exp ((m₀ + k) * τ) * (-v) ^ (l - k) * besselJ (l - k : ℤ) (-ω * r) := by
  have hb : ω * (r * v / 2) = -v * (-ω * r / 2) := by ring
  have hc : ω * (-r / (2 * v)) = (-v)⁻¹ * (-(-ω * r) / 2) := by
    field_simp
  rw [millerMatrix_eq_exp_mul_expLaurentCoeff, hb, hc,
    expLaurentCoeff_mul_mul_inv _ _ (neg_ne_zero.2 hv), ← besselJ_int_eq_expLaurentCoeff,
    add_comm (k : ℂ), mul_assoc]

end TauCeti.T3

namespace Complex

open TauCeti

/-- **Graf's addition theorem in Miller's form** (Miller (3.32)): if `v`, `v₁`, `v₂` are nonzero,
`r v = r₁ v₁ + r₂ v₂` and `r / v = r₁ / v₁ + r₂ / v₂`, then
`v^n J_n(r) = ∑_j v₁^{n - j} J_{n - j}(r₁) v₂^j J_j(r₂)` for every integer `n`. It is the addition
theorem of Miller's matrix elements of `T₃` in Bessel form. -/
theorem hasSum_zpow_mul_besselJ_mul_zpow_mul_besselJ {r r₁ r₂ v v₁ v₂ : ℂ} (hv : v ≠ 0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hb : r * v = r₁ * v₁ + r₂ * v₂)
    (hc : r / v = r₁ / v₁ + r₂ / v₂) (n : ℤ) :
    HasSum (fun j : ℤ ↦ v₁ ^ (n - j) * besselJ (n - j : ℤ) r₁ * (v₂ ^ j * besselJ j r₂))
      (v ^ n * besselJ n r) := by
  -- the addition theorem of `T₃` at `ω = -1`, `m₀ = 0`, `τ = 0`, for the parameters `-vᵢ`
  have hgh : (⟨r₁ * -v₁ / 2, -r₁ / (2 * -v₁), 0⟩ * ⟨r₂ * -v₂ / 2, -r₂ / (2 * -v₂), 0⟩ : T3) =
      ⟨r * -v / 2, -r / (2 * -v), 0⟩ := by
    ext
    · simp only [T3.mul_b, exp_zero, one_mul]
      linear_combination (1 / 2 : ℂ) * hb
    · simp only [T3.mul_c, neg_zero, exp_zero, one_mul]
      field_simp
      field_simp at hc
      linear_combination (-1 : ℂ) * hc
    · simp
  have h := T3.hasSum_millerMatrix_mul (-1) 0 n 0 ⟨r₁ * -v₁ / 2, -r₁ / (2 * -v₁), 0⟩
    ⟨r₂ * -v₂ / 2, -r₂ / (2 * -v₂), 0⟩
  rw [hgh, T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ (neg_ne_zero.2 hv)] at h
  simp only [T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ (neg_ne_zero.2 hv₁),
    T3.millerMatrix_eq_besselJ _ _ _ _ _ _ _ (neg_ne_zero.2 hv₂), neg_neg, mul_zero, exp_zero,
    one_mul, sub_zero] at h
  exact h

end Complex
