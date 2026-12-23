/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

/-!
# The q-Vandermonde identity

Over every semiring, the Gaussian binomial coefficients satisfy the q-analogue of Vandermonde's
convolution

`[a + m r]_t = ∑_{j + k = r} t^(k (a - j)) [a j]_t [m k]_t`.

Choosing an `r`-dimensional subspace of `𝔽_q^(a + m)` is choosing its intersection with the first
`a` coordinates, of dimension `j`, and its image in the last `m`, of dimension `k`; the power
`q^(k (a - j))` counts the subspaces with these data. At `t = 1` it is Vandermonde's identity for
binomial coefficients. The proof is by induction on `a`, from the successor recursion
`TauCeti.gaussianBinomial_succ_succ` alone, so no division is needed; it is carried out at the
variable of `ℕ[X]` and transported to every semiring by evaluation. The same convolution for the
symmetric quantum binomials, at a nonzero parameter of a semifield, is
`TauCeti.quantumBinomial_add_left_eq`.

## Main results

* `TauCeti.gaussianBinomial_add_eq_sum`: the q-Vandermonde identity.
* `TauCeti.gaussianBinomial_add_succ_eq_sum_pow_mul`: the specialisation
  `[m + a m+1]_t = ∑_{c ≤ m} t^(c (c + 1)) [a c+1]_t [m c]_t`, the form taken by the recursion
  behind Hall's identity for the inverse automorphism counts of finite abelian `p`-groups.

## References

* G. E. Andrews, *The Theory of Partitions*, Addison-Wesley, 1976, Chapter 3.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Section 1.5 (the
  q-Chu–Vandermonde formula).
-/

public section

open Finset Polynomial

namespace TauCeti

private theorem gaussianBinomial_add_eq_sum_of_comm {R : Type*} [CommSemiring R] (t : R)
    (a m r : ℕ) :
    gaussianBinomial t (a + m) r =
      ∑ j ∈ range (r + 1),
        t ^ ((r - j) * (a - j)) * gaussianBinomial t a j * gaussianBinomial t m (r - j) := by
  induction a generalizing r with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun i _ ↦ by
      rw [gaussianBinomial_eq_zero_of_lt t (Nat.succ_pos i), mul_zero, zero_mul]]
    simp
  | succ a ih =>
    cases r with
    | zero => simp
    | succ r =>
      -- Split both sides by the successor recursion, in `a + m` on the left and in `a` on the
      -- right, and compare the terms containing `[a i+1]_t`.
      have hterm (i : ℕ) (hi : i ∈ range (r + 1)) :
          t ^ (r + 1) * (t ^ ((r + 1 - (i + 1)) * (a - (i + 1))) * gaussianBinomial t a (i + 1) *
              gaussianBinomial t m (r + 1 - (i + 1))) =
            t ^ ((r - i) * (a - i)) * (t ^ (i + 1) * gaussianBinomial t a (i + 1)) *
              gaussianBinomial t m (r - i) := by
        rw [Nat.add_sub_add_right]
        rcases le_or_gt (i + 1) a with h | h
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.1 hi))
          simp only [Nat.add_sub_cancel_left, show i + 1 + c - i = c + 1 by omega]
          ring
        · simp [gaussianBinomial_eq_zero_of_lt t h]
      rw [show a + 1 + m = a + m + 1 by omega, gaussianBinomial_succ_succ, ih r, ih (r + 1),
        sum_range_succ' _ (r + 1), sum_range_succ' _ (r + 1), mul_add, mul_sum,
        sum_congr rfl hterm]
      simp only [Nat.add_sub_add_right, gaussianBinomial_succ_succ, mul_add, add_mul,
        sum_add_distrib, Nat.sub_zero, gaussianBinomial_zero_right, mul_one]
      ring

private theorem gaussianBinomial_add_succ_eq_sum_pow_mul_of_comm {R : Type*} [CommSemiring R]
    (t : R) (m a : ℕ) :
    gaussianBinomial t (m + a) (m + 1) =
      ∑ c ∈ range (m + 1),
        t ^ (c * (c + 1)) * gaussianBinomial t a (c + 1) * gaussianBinomial t m c := by
  rw [gaussianBinomial_add_eq_sum_of_comm, sum_range_succ,
    gaussianBinomial_eq_zero_of_lt t m.lt_succ_self, mul_zero, zero_mul, add_zero,
    ← sum_range_reflect]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc := Nat.le_of_lt_succ (mem_range.1 hc)
  rw [show m + 1 - 1 - c = m - c by omega, show m + 1 - (m - c) = c + 1 by omega,
    show m - (m - c) = c by omega, gaussianBinomial_symm t hc, mul_comm (c + 1) c]
  ring

variable {R : Type*} [Semiring R]

/-- The evaluation `ℕ[X] → R` at `t`, a ring homomorphism since natural numbers commute with `t`;
it transports identities between Gaussian binomial coefficients at the variable of the
commutative ring `ℕ[X]` to every semiring. -/
private noncomputable abbrev evalNat (t : R) : ℕ[X] →+* R :=
  Polynomial.eval₂RingHom' (Nat.castRingHom R) t fun n ↦ Nat.cast_commute n t

private theorem evalNat_X (t : R) : evalNat t X = t := eval₂_X _ _

/-- **The q-Vandermonde identity** `[a + m r]_t = ∑_{j + k = r} t^(k (a - j)) [a j]_t [m k]_t`,
over every semiring. The terms with `j > a` vanish, so the truncated subtraction `a - j` is
harmless. -/
theorem gaussianBinomial_add_eq_sum (t : R) (a m r : ℕ) :
    gaussianBinomial t (a + m) r =
      ∑ j ∈ range (r + 1),
        t ^ ((r - j) * (a - j)) * gaussianBinomial t a j * gaussianBinomial t m (r - j) := by
  simpa only [map_sum, map_mul, map_pow, map_gaussianBinomial, evalNat_X] using
    congrArg (evalNat t) (gaussianBinomial_add_eq_sum_of_comm (X : ℕ[X]) a m r)

/-- **A specialisation of the q-Vandermonde identity**:
`[m + a m+1]_t = ∑_{c ≤ m} t^(c (c + 1)) [a c+1]_t [m c]_t`, obtained from
`TauCeti.gaussianBinomial_add_eq_sum` by exchanging the roles of `a` and `m` and reflecting the
index with the symmetry `[m m-c]_t = [m c]_t`. -/
theorem gaussianBinomial_add_succ_eq_sum_pow_mul (t : R) (m a : ℕ) :
    gaussianBinomial t (m + a) (m + 1) =
      ∑ c ∈ range (m + 1),
        t ^ (c * (c + 1)) * gaussianBinomial t a (c + 1) * gaussianBinomial t m c := by
  simpa only [map_sum, map_mul, map_pow, map_gaussianBinomial, evalNat_X] using
    congrArg (evalNat t) (gaussianBinomial_add_succ_eq_sum_pow_mul_of_comm (X : ℕ[X]) m a)

end TauCeti
