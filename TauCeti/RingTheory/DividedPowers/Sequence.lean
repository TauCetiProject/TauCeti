/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Sequences with the multiplication law of divided powers

The divided powers `aₙ = xⁿ / n!` of an element satisfy `a₀ = 1` and `aₙ a₁ = (n + 1) aₙ₊₁`. This
file shows that these two relations imply `n! aₙ = a₁ⁿ` in every semiring, in which the factorials
need not be invertible.

For the divided powers of an element of a `ℚ`-algebra see `TauCeti.Associative.dividedPower`. For
locally finite families of operators with the full multiplication law
`aᵢ aⱼ = (i + j choose i) aᵢ₊ⱼ` see `TauCeti.AdditiveGroup.IsDividedPowerFamily`.

## Main results

* `TauCeti.factorial_nsmul_eq_pow`: `n! aₙ = a₁ⁿ`.
-/

public section

namespace TauCeti

/-- If `a₀ = 1` and `aₙ a₁ = (n + 1) aₙ₊₁` for every `n`, then `n! aₙ = a₁ⁿ`. -/
theorem factorial_nsmul_eq_pow {A : Type*} [Semiring A] {a : ℕ → A} (h0 : a 0 = 1)
    (h : ∀ n, a n * a 1 = (n + 1) • a (n + 1)) (n : ℕ) : n.factorial • a n = a 1 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, h, Nat.factorial_succ, mul_nsmul]

end TauCeti
