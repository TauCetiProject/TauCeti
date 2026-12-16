/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.T3.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative

/-!
# The addition formula for `₀F₁` from Miller's group `T₃`

The matrix elements of the multiplier representation of Miller's complex group `T₃` are, up to
powers of the group coordinates, functions `₀F₁` at positive integral parameter (Miller (3.12)).
So their addition theorem `A_{lk}(g h) = ∑_j A_{lj}(g) A_{jk}(h)`, taken at `τ = 0`, is an addition
formula for `₀F₁` (Miller (3.16)): for complex `b₁`, `b₂`, `c₁`, `c₂` and a natural number `n`,

`(b₁ + b₂)ⁿ / n! ₀F₁(; n + 1; (b₁ + b₂) (c₁ + c₂)) = ∑_{j ∈ ℤ} b₁^{j⁺} c₁^{j⁻} b₂^{(n - j)⁺}
  c₂^{(n - j)⁻} / (|j|! |n - j|!) ₀F₁(; |j| + 1; b₁ c₁) ₀F₁(; |n - j| + 1; b₂ c₂)`,

where `m⁺ = max m 0` and `m⁻ = max (-m) 0`. It is stated here for every integer `n`, the left side
then being `(b₁ + b₂)^{n⁺} (c₁ + c₂)^{n⁻} / |n|! ₀F₁(; |n| + 1; (b₁ + b₂) (c₁ + c₂))`, and it is
written with Mathlib's regularized `₀F₁(; c; w) / Γ(c) = Complex.regularizedHGFun 0 {c} w`, which
absorbs the factorials.

Miller lists four special cases (p. 57).
* At `(b₁, c₁, b₂, c₂) = (1, 0, 0, x)` the formula is the power series of `₀F₁`, which is Mathlib's
  definition.
* At `(1, x, 0, y)` only the terms `j ≥ n` survive, and the formula is the Taylor expansion
  `₀F₁(; b; x + y) / Γ(b) = ∑_j yʲ / j! ₀F₁(; b + j; x) / Γ(b + j)` at `b = n + 1`. It is given here
  for every complex `b`.
* At `(x, 1, 0, -1)` it is `1 / Γ(b) = ∑_j (-x)ʲ / j! ₀F₁(; b + j; x) / Γ(b + j)`, again at
  `b = n + 1` and again given here for every complex `b`.
* At `(x, x, y, y)` it is an expansion of `₀F₁` at `(x + y)²` in products of functions `₀F₁` at `x²`
  and `y²`.

## Main statements

* `TauCeti.T3.millerMatrix_eq_mul_regularizedHGFun`: Miller's `₀F₁` form (3.12)′ of the matrix
  elements, in one expression for all pairs of indices.
* `Complex.hasSum_regularizedHGFun_zero_addition`: the addition formula (3.16).
* `Complex.hasSum_regularizedHGFun_zero_singleton_add`,
  `Complex.hasSum_neg_pow_mul_regularizedHGFun_zero_singleton`,
  `Complex.hasSum_regularizedHGFun_zero_addition_sq`: the special cases.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Mathematics in Science and Engineering 43,
  Academic Press, 1968, §3-1, (3.10), (3.12)′ and (3.16), pp. 55–57.
-/

public section

open Complex
open scoped Nat

namespace TauCeti.T3

/-- Miller's `₀F₁` form of the matrix elements in one expression for all integers `l`, `k`
(Miller (3.12)′):
`A_{lk}(g) = e^{(k + m₀) τ} (ω b)^{(l - k)⁺} (ω c)^{(k - l)⁺}
  ₀F₁(; |l - k| + 1; ω² b c) / |l - k|!`,
with Mathlib's regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`. -/
theorem millerMatrix_eq_mul_regularizedHGFun (ω m₀ : ℂ) (l k : ℤ) (g : T3) :
    millerMatrix ω m₀ l k g = exp ((k + m₀) * g.τ) *
      ((ω * g.b) ^ (l - k).toNat * (ω * g.c) ^ (k - l).toNat *
        regularizedHGFun 0 {((l - k).natAbs : ℂ) + 1} (ω ^ 2 * g.b * g.c)) := by
  have harg : ω * g.b * (ω * g.c) = ω ^ 2 * g.b * g.c := by ring
  rw [millerMatrix_eq_exp_mul_expLaurentCoeff, expLaurentCoeff_eq_mul_regularizedHGFun, neg_sub,
    harg]

end TauCeti.T3

namespace Complex

open TauCeti

/-- **The addition formula for `₀F₁`** (Miller (3.16)): for complex `b₁`, `c₁`, `b₂`, `c₂` and every
integer `n`, with `m⁺ = max m 0` and `𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`,
`(b₁ + b₂)^{n⁺} (c₁ + c₂)^{(-n)⁺} 𝐅(|n| + 1; (b₁ + b₂) (c₁ + c₂))` is the sum over `j ∈ ℤ` of
`b₁^{j⁺} c₁^{(-j)⁺} 𝐅(|j| + 1; b₁ c₁) b₂^{(n - j)⁺} c₂^{(j - n)⁺} 𝐅(|n - j| + 1; b₂ c₂)`.
For `n ≥ 0` the factor `(c₁ + c₂)^{(-n)⁺}` is `1`. -/
theorem hasSum_regularizedHGFun_zero_addition (b₁ c₁ b₂ c₂ : ℂ) (n : ℤ) :
    HasSum (fun j : ℤ =>
        (b₁ ^ j.toNat * c₁ ^ (-j).toNat * regularizedHGFun 0 {(j.natAbs : ℂ) + 1} (b₁ * c₁)) *
          (b₂ ^ (n - j).toNat * c₂ ^ (j - n).toNat *
            regularizedHGFun 0 {((n - j).natAbs : ℂ) + 1} (b₂ * c₂)))
      ((b₁ + b₂) ^ n.toNat * (c₁ + c₂) ^ (-n).toNat *
        regularizedHGFun 0 {(n.natAbs : ℂ) + 1} ((b₁ + b₂) * (c₁ + c₂))) := by
  -- the addition theorem of the matrix elements for the product of `(b₂, c₂, 0)` and `(b₁, c₁, 0)`
  have h := T3.hasSum_millerMatrix_mul 1 0 n 0 ⟨b₂, c₂, 0⟩ ⟨b₁, c₁, 0⟩
  simp only [T3.millerMatrix_eq_mul_regularizedHGFun, T3.mul_b, T3.mul_c, T3.mul_τ, add_zero,
    neg_zero, mul_zero, exp_zero, one_mul, one_pow, sub_zero, zero_sub, add_comm b₂,
    add_comm c₂] at h
  exact h.congr_fun fun j => mul_comm _ _

/-- **Taylor expansion of `₀F₁`**: for every complex `b`, `x`, `y`, with
`𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`, `𝐅(b; x + y) = ∑ⱼ yʲ / j! 𝐅(b + j; x)`. At `b = n + 1` this is the
addition formula `Complex.hasSum_regularizedHGFun_zero_addition` at
`(b₁, c₁, b₂, c₂) = (1, x, 0, y)` (Miller, p. 57). -/
theorem hasSum_regularizedHGFun_zero_singleton_add (b x y : ℂ) :
    HasSum (fun j : ℕ => y ^ j / j ! * regularizedHGFun 0 {b + j} x)
      (regularizedHGFun 0 {b} (x + y)) := by
  simpa only [Multiset.map_singleton] using hasSum_regularizedHGFun_zero_add {b} x y

/-- For every complex `b` and `x`, with `𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`,
`∑ⱼ (-x)ʲ / j! 𝐅(b + j; x) = 1 / Γ(b)`, where `1 / Γ(b)` is `0` at the poles of `Γ`. At `b = n + 1`
this is the addition formula `Complex.hasSum_regularizedHGFun_zero_addition` at
`(b₁, c₁, b₂, c₂) = (x, 1, 0, -1)` (Miller, p. 57). -/
theorem hasSum_neg_pow_mul_regularizedHGFun_zero_singleton (b x : ℂ) :
    HasSum (fun j : ℕ => (-x) ^ j / j ! * regularizedHGFun 0 {b + j} x) (Gamma b)⁻¹ := by
  simpa using hasSum_regularizedHGFun_zero_singleton_add b x (-x)

/-- The addition formula for `₀F₁` at squares (Miller, p. 57): for complex `x`, `y` and every
integer `n`, with `𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`,
`(x + y)^{|n|} 𝐅(|n| + 1; (x + y)²) = ∑_{j ∈ ℤ} x^{|j|} y^{|n - j|} 𝐅(|j| + 1; x²)
𝐅(|n - j| + 1; y²)`. -/
theorem hasSum_regularizedHGFun_zero_addition_sq (x y : ℂ) (n : ℤ) :
    HasSum (fun j : ℤ => (x ^ j.natAbs * regularizedHGFun 0 {(j.natAbs : ℂ) + 1} (x ^ 2)) *
        (y ^ (n - j).natAbs * regularizedHGFun 0 {((n - j).natAbs : ℂ) + 1} (y ^ 2)))
      ((x + y) ^ n.natAbs * regularizedHGFun 0 {(n.natAbs : ℂ) + 1} ((x + y) ^ 2)) := by
  have hpow (z : ℂ) (m : ℤ) : z ^ m.toNat * z ^ (-m).toNat = z ^ m.natAbs := by
    rw [← pow_add, Int.toNat_add_toNat_neg_eq_natAbs]
  simpa only [← neg_sub n, hpow, ← sq] using hasSum_regularizedHGFun_zero_addition x x y y n

end Complex
