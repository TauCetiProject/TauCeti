/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Choose.Central
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The generating series of the central binomial coefficients

The series `B = ∑ₙ (2n).choose n Xⁿ` is the expansion of `(1 - 4X)^(-1/2)`. Over a field of
characteristic `0` this can be read off from the binomial series, but the two identities that
characterize `B` hold over every commutative ring: `B` satisfies the differential equation
`(1 - 4X) B' = 2B` and the algebraic equation `(1 - 4X) B² = 1`. In particular `B` is algebraic of
degree at most `2` over the polynomials, in every characteristic; over `ZMod 3` the algebraic equation
reads `(1 - X) B² = 1`.

The differential equation is the recurrence `(n + 1) (2n + 2).choose (n + 1) = 2 (2n + 1)
(2n).choose n` (`Nat.succ_mul_centralBinom_succ`). For the algebraic equation, the series
`G = (1 - 4X) B²` over `ℤ` has derivative `-4 B² + 2 B (1 - 4X) B' = 0` and constant coefficient
`1`, so `G = 1`; the identity over `ℤ` then maps to every commutative ring. On coefficients it is the
convolution identity `∑ₖ (2k).choose k (2(n - k)).choose (n - k) = 4ⁿ`.

## Main results

* `PowerSeries.one_sub_four_mul_X_mul_derivative_mk_centralBinom`: `(1 - 4X) B' = 2B`.
* `PowerSeries.one_sub_four_mul_X_mul_mk_centralBinom_sq`: `(1 - 4X) B² = 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  Example 6.3.2, pp. 194–195.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (5.39), p. 187, for the convolution identity.
-/

public section

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The generating series `B = ∑ₙ (2n).choose n Xⁿ` of the central binomial coefficients satisfies
the differential equation `(1 - 4X) B' = 2B`, over every commutative ring. -/
theorem one_sub_four_mul_X_mul_derivative_mk_centralBinom :
    (1 - 4 * X) * d⁄dX (mk fun n ↦ (n.centralBinom : R)) =
      2 * mk fun n ↦ (n.centralBinom : R) := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, ← map_ofNat C 4, ← map_ofNat C 2, map_sub, coeff_C_mul,
    coeff_C_mul, coeff_derivative, coeff_mk, coeff_mk]
  rcases n with _ | n
  · simp [Nat.centralBinom]
  · have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ (n + 1))
    push_cast at h
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    push_cast
    linear_combination h

/-- The generating series `B = ∑ₙ (2n).choose n Xⁿ` of the central binomial coefficients satisfies
the algebraic equation `(1 - 4X) B² = 1`, over every commutative ring: `B` is the expansion of
`(1 - 4X)^(-1/2)`. -/
theorem one_sub_four_mul_X_mul_mk_centralBinom_sq :
    (1 - 4 * X) * (mk fun n ↦ (n.centralBinom : R)) ^ 2 = 1 := by
  -- The identity over `ℤ` maps to every commutative ring.
  suffices h : (1 - 4 * X) * (mk fun n ↦ (n.centralBinom : ℤ)) ^ 2 = 1 by
    have hmap : map (Int.castRingHom R) (mk fun n ↦ (n.centralBinom : ℤ)) =
        mk fun n ↦ (n.centralBinom : R) := by
      ext n
      simp
    simpa [hmap, map_ofNat] using congrArg (map (Int.castRingHom R)) h
  -- Over `ℤ`, the series `(1 - 4X) B²` has derivative `0` and constant coefficient `1`.
  set B : ℤ⟦X⟧ := mk fun n ↦ (n.centralBinom : ℤ)
  have hB := one_sub_four_mul_X_mul_derivative_mk_centralBinom ℤ
  have h4 : d⁄dX (1 - 4 * X : ℤ⟦X⟧) = -4 := by
    rw [← map_ofNat C 4, map_sub, derivative_one, derivative_C_mul_X, zero_sub]
  refine derivative.ext ?_ (by simp [B])
  rw [Derivation.leibniz, Derivation.leibniz_pow, h4, derivative_one]
  simp only [smul_eq_mul, nsmul_eq_mul]
  linear_combination (2 * B) * hB

end PowerSeries
