/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Associative
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Divided powers in subrings of an associative algebra

The divided powers of `-a` are those of `a` up to sign, so a subring of an associative algebra over
`ℚ` contains the one if and only if it contains the other. The subring need not contain `ℚ`.

## Main results

* `Subring.dividedPower_neg_mem_iff`.
-/

public section

namespace TauCeti.Associative

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A subring contains the `n`-th divided power of `-a` exactly when it contains that of `a`. -/
theorem _root_.Subring.dividedPower_neg_mem_iff (T : Subring A) (a : A) (n : ℕ) :
    dividedPower n (-a) ∈ T ↔ dividedPower n a ∈ T := by
  rw [dividedPower_neg]
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn.neg_one_pow]
  · simp [hn.neg_one_pow]

end TauCeti.Associative
