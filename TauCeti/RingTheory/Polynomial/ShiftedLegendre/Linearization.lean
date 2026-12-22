/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The linearization of products of Legendre polynomials

The product of two Legendre polynomials is a finite combination of Legendre polynomials of the
same parity, `Pₘ Pₙ = ∑_{r ≤ min(m, n)} cᵣ P_{m+n-2r}`, with the Ferrers–Adams coefficients

`cᵣ = A(m - r) A(r) A(n - r) / A(m + n - r) · (2m + 2n - 4r + 1)/(2m + 2n - 2r + 1)`,
`A(r) = (½)ᵣ 2ʳ / r! = C(2r, r) / 2ʳ`

(Andrews–Askey–Roy, Corollary 6.8.3, (6.8.9)). The powers of `2` cancel, so `cᵣ` is a quotient of
central binomial coefficients, and this is how `TauCeti.legendreLinearizationCoeff` is defined.

As in `TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction`, `Pₙ(z)` is Mathlib's
shifted Legendre polynomial `P*ₙ = Polynomial.shiftedLegendre n` at `(1 - z)/2`, written out in
the statements; the theorem names use `legP` for it.

Linearization reduces integrals of a product of two Legendre polynomials against a third
function to finite sums of integrals involving one Legendre polynomial at a time.

The proof is the classical induction on the smaller degree `n` with Bonnet's recurrence
`(n + 2) Pₙ₊₂ = (2n + 3) z Pₙ₊₁ - (n + 1) Pₙ`: multiplying the expansion of `Pₘ Pₙ₊₁` by
`(2n + 3) z` and using Bonnet's recurrence once more on each term, the claim reduces to a
recurrence expressing one coefficient in terms of three others in the gap indices
`m - r`, `n - r`, `r`, an identity between central binomial coefficients.

## Main definitions

* `TauCeti.legendreLinearizationCoeff m n r`: the Ferrers–Adams coefficient `cᵣ`.

## Main results

* `TauCeti.legendreLinearizationCoeff_add_add`: `cᵣ` in the gap indices `a = m - r`, `b = n - r`,
  `k = r`.
* `TauCeti.legendreLinearizationCoeff_comm`: `cᵣ` is symmetric in `m` and `n`.
* `TauCeti.shiftedLegendre_map_mul_map_eq_sum`: the linearization identity in `ℚ[X]`.
* `TauCeti.shiftedLegendre_eval_mul_eval`: the linearization at any point of a `ℚ`-algebra.
* `TauCeti.legP_mul_legP`: **the Ferrers–Adams linearization formula**
  `Pₘ(z) Pₙ(z) = ∑_{r ≤ min(m, n)} cᵣ P_{m+n-2r}(z)` over any division ring of characteristic zero.

## References

* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Corollary 6.8.3, (6.8.9), p. 320.

The induction is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/Series/JacobiParameterSeries.lean`
(`ultrasphericalPolynomial_product_eq_sum_of_le`, `gegenbauerLinearizationSum_recurrence`) and
`DLMF/OrthogonalPolynomials/Series/Connection.lean` (`gegenbauerProductCoeff_recurrence`,
`gegenbauerProductCoeff_top`, `gegenbauerProductCoeff_bottom`), specialized from the Gegenbauer
parameter `λ` to `λ = ½` and rewritten for Mathlib's `Polynomial.shiftedLegendre`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The Ferrers–Adams coefficient `cᵣ` of `P_{m+n-2r}` in the product `Pₘ Pₙ` of Legendre
polynomials:
`C(2(m - r), m - r) C(2r, r) C(2(n - r), n - r) / C(2(m + n - r), m + n - r) ·
(2(m + n - 2r) + 1)/(2(m + n - r) + 1)`, which is `A(m - r) A(r) A(n - r) / A(m + n - r) ·
(2m + 2n - 4r + 1)/(2m + 2n - 2r + 1)` with `A(r) = (½)ᵣ 2ʳ / r! = C(2r, r) / 2ʳ`. It is meant for
`r ≤ min(m, n)`; for larger `r` the truncated subtractions give a junk value. -/
def legendreLinearizationCoeff (m n r : ℕ) : ℚ :=
  ((m - r).centralBinom * r.centralBinom * (n - r).centralBinom : ℚ) /
      (m + n - r).centralBinom *
    (((2 * (m + n - 2 * r) + 1 : ℕ) : ℚ) / ((2 * (m + n - r) + 1 : ℕ) : ℚ))

/-- The defining formula of `legendreLinearizationCoeff`. -/
theorem legendreLinearizationCoeff_def (m n r : ℕ) :
    legendreLinearizationCoeff m n r =
      ((m - r).centralBinom * r.centralBinom * (n - r).centralBinom : ℚ) /
          (m + n - r).centralBinom *
        (((2 * (m + n - 2 * r) + 1 : ℕ) : ℚ) / ((2 * (m + n - r) + 1 : ℕ) : ℚ)) := (rfl)

/-- The Ferrers–Adams coefficients are symmetric in the two degrees. -/
theorem legendreLinearizationCoeff_comm (m n r : ℕ) :
    legendreLinearizationCoeff m n r = legendreLinearizationCoeff n m r := by
  rw [legendreLinearizationCoeff_def, legendreLinearizationCoeff_def, Nat.add_comm n m]
  ring

/-- The Ferrers–Adams coefficient in the gap indices `a = m - r`, `b = n - r`, `k = r`:
`c = C(2a, a) C(2b, b) C(2k, k) / C(2(a + b + k), a + b + k) · (2(a + b) + 1)/(2(a + b + k) + 1)`.
-/
theorem legendreLinearizationCoeff_add_add (a b k : ℕ) :
    legendreLinearizationCoeff (a + k) (b + k) k =
      (a.centralBinom * b.centralBinom * k.centralBinom : ℚ) / (a + b + k).centralBinom *
        ((2 * (a + b) + 1 : ℚ) / (2 * (a + b + k) + 1)) := by
  -- Resolve the truncated subtractions using the gap indices before casting to `ℚ`.
  rw [legendreLinearizationCoeff_def, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show a + k + (b + k) - k = a + b + k by omega, show a + k + (b + k) - 2 * k = a + b by omega]
  push_cast
  ring

/-- The coefficient of `Pₘ` in `Pₘ P₀ = Pₘ` is `1`. -/
@[simp]
theorem legendreLinearizationCoeff_zero_zero (m : ℕ) : legendreLinearizationCoeff m 0 0 = 1 := by
  have h := legendreLinearizationCoeff_add_add m 0 0
  rw [add_zero, add_zero, add_zero] at h
  rw [h, Nat.centralBinom_zero, Nat.cast_zero, add_zero, add_zero, Nat.cast_one]
  have : (m.centralBinom : ℚ) ≠ 0 := by exact_mod_cast m.centralBinom_ne_zero
  field_simp

/-- The coefficient of `Pₙ` in `P₀ Pₙ = Pₙ` is `1`. -/
@[simp]
theorem legendreLinearizationCoeff_zero_left (n : ℕ) : legendreLinearizationCoeff 0 n 0 = 1 := by
  rw [legendreLinearizationCoeff_comm, legendreLinearizationCoeff_zero_zero]

/-- `legendreLinearizationCoeff` in the gap indices `a = m - r`, `b = n - r`, `k = r`. -/
private def gapCoeff (a b k : ℕ) : ℚ := legendreLinearizationCoeff (a + k) (b + k) k

/-- The coefficient recurrence at the lower end `b = 0` of the gap indices. -/
private theorem gapCoeff_bottom (a k : ℕ) :
    (k + 1 : ℚ) * gapCoeff a 0 (k + 1) =
      (2 * k + 1) * (a + 1) / (2 * a + 3) * gapCoeff (a + 1) 0 k := by
  simp only [gapCoeff, legendreLinearizationCoeff_add_add]
  -- Expose successor indices so `Nat.cast_centralBinom_succ` applies.
  rw [show a + 0 + (k + 1) = a + k + 1 by omega,
    show a + 1 + 0 + k = a + k + 1 by omega]
  simp only [Nat.cast_centralBinom_succ]
  push_cast
  field_simp
  ring

/-- The coefficient recurrence at the upper end `k = 0` of the gap indices. -/
private theorem gapCoeff_top (a b : ℕ) :
    (b + 1 : ℚ) * gapCoeff a (b + 1) 0 =
      (2 * b + 1) * (a + b + 1) / (2 * a + 2 * b + 1) * gapCoeff a b 0 := by
  simp only [gapCoeff, legendreLinearizationCoeff_add_add]
  -- Expose successor indices so `Nat.cast_centralBinom_succ` applies.
  rw [show a + (b + 1) + 0 = a + b + 1 by omega, add_zero]
  simp only [Nat.cast_centralBinom_succ]
  push_cast
  field_simp
  ring

/-- The interior recurrence expresses one coefficient in terms of three others in the gap indices
(the case `λ = ½` of the Gegenbauer product coefficient recurrence). -/
private theorem gapCoeff_inner (a b k : ℕ) :
    (b + k + 2 : ℚ) * gapCoeff a (b + 1) (k + 1) =
      (2 * b + 2 * k + 3) * (a + b + 1) / (2 * a + 2 * b + 1) * gapCoeff a b (k + 1) +
        (2 * b + 2 * k + 3) * (a + b + 2) / (2 * a + 2 * b + 5) * gapCoeff (a + 1) (b + 1) k -
          (b + k + 1) * gapCoeff (a + 1) b k := by
  simp only [gapCoeff, legendreLinearizationCoeff_add_add]
  -- Expose successor indices so `Nat.cast_centralBinom_succ` applies.
  rw [show a + (b + 1) + (k + 1) = a + b + k + 1 + 1 by omega,
    show a + b + (k + 1) = a + b + k + 1 by omega,
    show a + 1 + (b + 1) + k = a + b + k + 1 + 1 by omega,
    show a + 1 + b + k = a + b + k + 1 by omega]
  simp only [Nat.cast_centralBinom_succ]
  push_cast
  field_simp
  ring

section Recurrence

variable {P : ℕ → ℚ} {y : ℚ}

/-- Bonnet's recurrence solved for multiplication by the variable. -/
private theorem mul_eq_add_of_bonnet
    (hrec : ∀ k : ℕ, (k + 2 : ℚ) * P (k + 2) = (2 * k + 3) * y * P (k + 1) - (k + 1) * P k)
    (k : ℕ) :
    y * P (k + 1) = (k + 2 : ℚ) / (2 * k + 3) * P (k + 2) +
      (k + 1) / (2 * k + 3) * P k := by
  have hden : (2 * k + 3 : ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden]
  linear_combination -hrec k

/-- The term of `P (p + 2i + 2)` in `(2n + 3) y cᵢ P (p + 2i + 1)` given by Bonnet's recurrence,
with `cᵢ` the coefficient of `x = (k, i)` in the expansion of `P (p + n + 2) P (n + 1)`. -/
private def upTerm (P : ℕ → ℚ) (n p : ℕ) (x : ℕ × ℕ) : ℚ :=
  (2 * n + 3) * (p + 2 * x.2 + 2) / (2 * p + 4 * x.2 + 3) *
    gapCoeff (p + 1 + x.2) x.2 x.1 * P (p + 2 * x.2 + 2)

/-- The term of `P (p + 2i)` in `(2n + 3) y cᵢ P (p + 2i + 1)` given by Bonnet's recurrence. -/
private def downTerm (P : ℕ → ℚ) (n p : ℕ) (x : ℕ × ℕ) : ℚ :=
  (2 * n + 3) * (p + 2 * x.2 + 1) / (2 * p + 4 * x.2 + 3) *
    gapCoeff (p + 1 + x.2) x.2 x.1 * P (p + 2 * x.2)

/-- Bonnet's recurrence applied to each term of the expansion of `P (p + n + 2) P (n + 1)`. -/
private theorem mul_sum_eq_sum_upTerm_add_downTerm
    (hrec : ∀ k : ℕ, (k + 2 : ℚ) * P (k + 2) = (2 * k + 3) * y * P (k + 1) - (k + 1) * P k)
    (p n : ℕ) :
    (2 * n + 3) * y * ∑ x ∈ antidiagonal (n + 1),
        gapCoeff (p + 1 + x.2) x.2 x.1 * P (p + 1 + 2 * x.2) =
      ∑ x ∈ antidiagonal (n + 1), upTerm P n p x +
        ∑ x ∈ antidiagonal (n + 1), downTerm P n p x := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = (2 * n + 3) * gapCoeff (p + 1 + x.2) x.2 x.1 * (y * P (p + 2 * x.2 + 1)) := by
      -- Match the sequence index to the divided recurrence before rearranging the factors.
      rw [show p + 2 * x.2 + 1 = p + 1 + 2 * x.2 by omega]
      ring
    _ = _ := by
      rw [mul_eq_add_of_bonnet hrec]
      simp only [upTerm, downTerm]
      push_cast
      ring

/-- The coefficient recurrences, summed: `(n + 2)` times the expansion of degree `n + 2` is the
sum of the terms `upTerm`, `downTerm` minus `(n + 1)` times the expansion of degree `n`. -/
private theorem mul_sum_antidiagonal_add_two (P : ℕ → ℚ) (p n : ℕ) :
    (n + 2 : ℚ) * ∑ x ∈ antidiagonal (n + 2), gapCoeff (p + x.2) x.2 x.1 * P (p + 2 * x.2) =
      ∑ x ∈ antidiagonal (n + 1), upTerm P n p x + ∑ x ∈ antidiagonal (n + 1), downTerm P n p x -
        (n + 1) * ∑ x ∈ antidiagonal n,
          gapCoeff (p + 2 + x.2) x.2 x.1 * P (p + 2 + 2 * x.2) := by
  have hin (x : ℕ × ℕ) (hx : x ∈ antidiagonal n) :
      (n + 2 : ℚ) * (gapCoeff (p + (x.2 + 1)) (x.2 + 1) (x.1 + 1) * P (p + 2 * (x.2 + 1))) =
        upTerm P n p (x.1 + 1, x.2) + downTerm P n p (x.1, x.2 + 1) -
          (n + 1) * (gapCoeff (p + 2 + x.2) x.2 x.1 * P (p + 2 + 2 * x.2)) := by
    rw [mem_antidiagonal] at hx
    have hc := gapCoeff_inner (p + 1 + x.2) x.2 x.1
    simp only [upTerm, downTerm]
    rw [← hx]
    push_cast at hc ⊢
    -- Normalize the gap indices and sequence degrees together before comparing coefficients.
    have hmul := congrArg (fun c : ℚ => P (p + 2 * x.2 + 2) * c) hc
    ring_nf at hmul ⊢
    linear_combination hmul
  have e₁ : (n + 2 : ℚ) * (gapCoeff (p + (n + 1 + 1)) (n + 1 + 1) 0 *
      P (p + 2 * (n + 1 + 1))) =
      upTerm P n p (0, n + 1) := by
    have hc := gapCoeff_top (p + n + 2) (n + 1)
    simp only [upTerm]
    have hmul := congrArg (fun c : ℚ => P (p + 2 * (n + 1) + 2) * c) hc
    push_cast at hmul ⊢
    ring_nf at hmul ⊢
    linear_combination hmul
  have e₂ : (n + 2 : ℚ) * (gapCoeff (p + 0) 0 (n + 1 + 1) * P (p + 2 * 0)) =
      downTerm P n p (n + 1, 0) := by
    have hc := gapCoeff_bottom p (n + 1)
    simp only [downTerm, add_zero, mul_zero]
    push_cast at hc ⊢
    linear_combination P p * hc
  rw [Nat.sum_antidiagonal_succ (f := upTerm P n p),
    Nat.sum_antidiagonal_succ' (f := downTerm P n p), Nat.antidiagonal_succ_succ',
    sum_cons, sum_cons, sum_map]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Prod.map_fst, Prod.map_snd, Nat.succ_eq_add_one]
  have hsum := sum_congr rfl hin
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  linear_combination e₁ + e₂ + hsum

/-- The step `n, n + 1 → n + 2` of the linearization, for a sequence `P` obeying Bonnet's
recurrence in the variable `y`. -/
private theorem linearization_step
    (hrec : ∀ k : ℕ, (k + 2 : ℚ) * P (k + 2) = (2 * k + 3) * y * P (k + 1) - (k + 1) * P k)
    (p n : ℕ)
    (h₁ : P (p + (n + 2)) * P (n + 1) = ∑ x ∈ antidiagonal (n + 1),
      gapCoeff (p + 1 + x.2) x.2 x.1 * P (p + 1 + 2 * x.2))
    (h₀ : P (p + (n + 2)) * P n = ∑ x ∈ antidiagonal n,
      gapCoeff (p + 2 + x.2) x.2 x.1 * P (p + 2 + 2 * x.2)) :
    P (p + (n + 2)) * P (n + 2) = ∑ x ∈ antidiagonal (n + 2),
      gapCoeff (p + x.2) x.2 x.1 * P (p + 2 * x.2) := by
  have hden : (n + 2 : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hden
  linear_combination P (p + (n + 2)) * hrec n + (2 * n + 3) * y * h₁ - (n + 1) * h₀ +
    mul_sum_eq_sum_upTerm_add_downTerm hrec p n - mul_sum_antidiagonal_add_two P p n

/-- The linearization in gap indices, for a sequence `P` with `P 0 = 1`, `P 1 = y` obeying
Bonnet's recurrence: `P (p + n) P n = ∑_{k + i = n} c(p + i + k, i + k, k) P (p + 2 i)`. -/
private theorem mul_eq_sum_antidiagonal (hP₀ : P 0 = 1) (hP₁ : P 1 = y)
    (hrec : ∀ k : ℕ, (k + 2 : ℚ) * P (k + 2) = (2 * k + 3) * y * P (k + 1) - (k + 1) * P k)
    (n p : ℕ) :
    P (p + n) * P n =
      ∑ x ∈ antidiagonal n, gapCoeff (p + x.2) x.2 x.1 * P (p + 2 * x.2) := by
  induction n using Nat.twoStepInduction generalizing p with
  | zero => simp [hP₀, gapCoeff]
  | one =>
    have ht := gapCoeff_top (p + 1) 0
    have hb := gapCoeff_bottom p 0
    simp only [gapCoeff, add_zero, zero_add, legendreLinearizationCoeff_zero_zero] at ht hb
    rw [Nat.sum_antidiagonal_succ, Nat.antidiagonal_zero, sum_singleton, hP₁]
    simp only [gapCoeff, add_zero, zero_add, mul_zero, mul_one]
    rw [mul_comm (P (p + 1)), mul_eq_add_of_bonnet hrec]
    push_cast at ht hb ⊢
    linear_combination -P (p + 2) * ht - P p * hb
  | more n ih₀ ih₁ =>
    -- The induction hypotheses use the smaller degree, with the offset increased by one or two.
    refine linearization_step hrec p n ?_ ?_
    · rw [show p + (n + 2) = p + 1 + (n + 1) by ring]
      exact ih₁ (p + 1)
    · rw [show p + (n + 2) = p + 2 + n by ring]
      exact ih₀ (p + 2)

end Recurrence

/-- The linearization formula for the shifted Legendre polynomials at a rational point. -/
private theorem shiftedLegendre_eval_mul_eval_rat (m n : ℕ) (u : ℚ) :
    ((shiftedLegendre m).map (Int.castRingHom ℚ)).eval u *
        ((shiftedLegendre n).map (Int.castRingHom ℚ)).eval u =
      ∑ r ∈ range (min m n + 1), legendreLinearizationCoeff m n r *
        ((shiftedLegendre (m + n - 2 * r)).map (Int.castRingHom ℚ)).eval u := by
  wlog h : n ≤ m generalizing m n
  · rw [mul_comm, this n m (by omega), min_comm]
    exact sum_congr rfl fun r _ => by rw [legendreLinearizationCoeff_comm, Nat.add_comm]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h
  have hrec (k : ℕ) := shiftedLegendre_eval₂_succ_succ k u
  simp only [eval₂_eq_eval_map] at hrec
  rw [mul_eq_sum_antidiagonal (P := fun k => ((shiftedLegendre k).map (Int.castRingHom ℚ)).eval u)
      (by simp) (by simp) hrec n p,
    min_eq_right (by omega), Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  -- Membership in the range makes the truncated subtractions exact.
  rw [gapCoeff, show p + (n - r) + r = p + n by omega, Nat.sub_add_cancel hr,
    show p + 2 * (n - r) = p + n + n - 2 * r by omega]

/-- The Ferrers–Adams linearization identity for shifted Legendre polynomials in `ℚ[X]`. -/
theorem shiftedLegendre_map_mul_map_eq_sum (m n : ℕ) :
    (shiftedLegendre m).map (Int.castRingHom ℚ) *
      (shiftedLegendre n).map (Int.castRingHom ℚ) =
        ∑ r ∈ range (min m n + 1), C (legendreLinearizationCoeff m n r) *
          (shiftedLegendre (m + n - 2 * r)).map (Int.castRingHom ℚ) := by
  refine Polynomial.funext fun u => ?_
  simpa only [eval_mul, eval_finsetSum, eval_C] using shiftedLegendre_eval_mul_eval_rat m n u

/-- The Ferrers–Adams linearization formula for shifted Legendre polynomials evaluated at any
point of a `ℚ`-algebra, not necessarily commutative. -/
theorem shiftedLegendre_eval_mul_eval {A : Type*} [Ring A] [Algebra ℚ A] (m n : ℕ) (u : A) :
    ((shiftedLegendre m).map (Int.castRingHom A)).eval u *
        ((shiftedLegendre n).map (Int.castRingHom A)).eval u =
      ∑ r ∈ range (min m n + 1), algebraMap ℚ A (legendreLinearizationCoeff m n r) *
        ((shiftedLegendre (m + n - 2 * r)).map (Int.castRingHom A)).eval u := by
  have hmap (q : ℤ[X]) : aeval u (q.map (Int.castRingHom ℚ)) =
      (q.map (Int.castRingHom A)).eval u := by
    rw [← aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (RingHom.ext_int _ _),
      ← eval_map_algebraMap, algebraMap_int_eq]
  have h := congrArg (aeval u) (shiftedLegendre_map_mul_map_eq_sum m n)
  simpa only [map_mul, map_sum, aeval_C, hmap] using h

/-- **The Ferrers–Adams linearization formula** (Andrews–Askey–Roy, Corollary 6.8.3, (6.8.9)):
over a division ring of characteristic zero, the product of the Legendre polynomials
`Pₖ(z) = P*ₖ((1 - z)/2)` is `Pₘ(z) Pₙ(z) = ∑_{r ≤ min(m, n)} cᵣ P_{m+n-2r}(z)`, with
`cᵣ = legendreLinearizationCoeff m n r`. Since `z ↦ (1 - z)/2` is a bijection, this is also the
identity `P*ₘ(u) P*ₙ(u) = ∑ᵣ cᵣ P*_{m+n-2r}(u)` for the shifted polynomials. -/
theorem legP_mul_legP {K : Type*} [DivisionRing K] [CharZero K] (m n : ℕ) (z : K) :
    ((shiftedLegendre m).map (Int.castRingHom K)).eval ((1 - z) / 2) *
        ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2) =
      ∑ r ∈ range (min m n + 1), (legendreLinearizationCoeff m n r : K) *
        ((shiftedLegendre (m + n - 2 * r)).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  simpa only [eq_ratCast] using shiftedLegendre_eval_mul_eval m n ((1 - z) / 2)

end TauCeti
