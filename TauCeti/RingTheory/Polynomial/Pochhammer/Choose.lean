/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination

/-!
# Binomial coefficients times falling factorials

For a natural number `n` and an element `x` of a commutative ring, the products
`C(n, k) (x)_k` of a binomial coefficient and the falling factorial
`(x)_k = x (x - 1) ⋯ (x - k + 1)` satisfy the recurrence
`C(n, k + 1) (x)_{k+1} (k + 1) = C(n, k) (x)_k (n - k) (x - k)`, the product of the recurrences
`C(n, k + 1) (k + 1) = C(n, k) (n - k)` and `(x)_{k+1} = (x)_k (x - k)`.

## Main results

* `TauCeti.choose_succ_mul_descPochhammer_succ_eval`: the recurrence of `C(n, k) (x)_k` in `k`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., §2.6 and §5.1.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The recurrence of `C(n, k) (x)_k` in `k`**: for natural numbers `n` and `k` and `x : R`,
`C(n, k + 1) (x)_{k+1} (k + 1) = C(n, k) (x)_k (n - k) (x - k)`, where `(x)_k` is the falling
factorial `(descPochhammer R k).eval x`. -/
theorem choose_succ_mul_descPochhammer_succ_eval (n k : ℕ) (x : R) :
    (n.choose (k + 1) : R) * (descPochhammer R (k + 1)).eval x * (k + 1) =
      n.choose k * (descPochhammer R k).eval x * ((n - k : ℕ) * (x - k)) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n k)
  push_cast at h
  rw [descPochhammer_succ_eval]
  linear_combination (descPochhammer R k).eval x * (x - k) * h

end TauCeti
