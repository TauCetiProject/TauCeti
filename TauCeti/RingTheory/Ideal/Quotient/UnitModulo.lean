/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

/-!
# Elements invertible modulo an ideal

Two elementary ways to see that an element is invertible modulo an ideal, stated so that they
apply to explicit congruences without passing to the quotient ring.

* If `1 - x y ∈ I` for an ideal `I` of a commutative ring, then the class of `x` in `R ⧸ I` is a
  unit, with inverse the class of `y`.
* If `x a + y b = 1` in a commutative semiring and `b² ∈ J`, then `a` is invertible modulo `J`.
  So `a z ∈ J` forces `z ∈ J`, since `z = (x a + y b)² z = x² a (a z) + 2 x y b (a z) + y² b² z`.

The second is how one inverts `a` modulo `(b b') + 𝔫` for a coprime pair `(a, b)`, when comparing
the cusps of a congruence subgroup `Γ₀(𝔫)`.

## Main results

* `Ideal.Quotient.isUnit_mk_of_one_sub_mul_mem`: `1 - x y ∈ I` makes the class of `x` a unit.
* `Ideal.mem_of_mul_mem_of_add_mul_eq_one`: if `x a + y b = 1` and `b² ∈ J`, then `a z ∈ J`
  implies `z ∈ J`.
-/

public section

namespace Ideal

/-- If `1 - x y ∈ I`, then the class of `x` modulo `I` is a unit, with inverse the class of `y`. -/
theorem Quotient.isUnit_mk_of_one_sub_mul_mem {R : Type*} [CommRing R] {I : Ideal R} {x y : R}
    (h : 1 - x * y ∈ I) : IsUnit (Quotient.mk I x) :=
  IsUnit.of_mul_eq_one (Quotient.mk I y) (by
    rw [← map_mul, ← map_one (Quotient.mk I), Quotient.mk_eq_mk_iff_sub_mem, ← neg_sub,
      neg_mem_iff]
    exact h)

/-- If `x a + y b = 1` and `b² ∈ J`, then `a` is invertible modulo `J`, so `a z ∈ J` implies
`z ∈ J`: indeed `z = (x a + y b)² z = (x² a + 2 x y b) (a z) + y² b² z`. -/
theorem mem_of_mul_mem_of_add_mul_eq_one {R : Type*} [CommSemiring R] {J : Ideal R}
    {a b x y z : R} (hxy : x * a + y * b = 1) (hb : b * b ∈ J) (h : a * z ∈ J) : z ∈ J := by
  have : z = (x * x * a + 2 * x * y * b) * (a * z) + y * y * (b * b) * z := calc
    z = (x * a + y * b) ^ 2 * z := by rw [hxy, one_pow, one_mul]
    _ = _ := by ring
  exact this ▸ add_mem (mul_mem_left _ _ h) (mul_mem_right _ _ (mul_mem_left _ _ hb))

end Ideal
