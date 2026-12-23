/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Exp
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.Derivation.Leibniz
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# The exponential of a locally nilpotent derivation is multiplicative

Let `f` be a linear endomorphism of an algebra `A` that satisfies the Leibniz rule
`f (x * y) = f x * y + x * f y` and is locally nilpotent. If the additive group of `A` is a
`ℚ`-module, then the exponential `∑ fⁿ / n!` of `f` is multiplicative. The algebra need not be
associative or commutative. For a commutative algebra this is the content of `Derivation.taylorExp`;
the present form applies to derivations of universal enveloping algebras.

## Main results

* `Module.End.locallyNilpotentExp_mul_of_leibniz`: the exponential of a locally nilpotent Leibniz
  endomorphism is multiplicative.
-/

public section

open Finset
open scoped Nat

namespace Module.End

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A] [Module ℚ A]
  {f : Module.End R A}

/-- **The exponential of a locally nilpotent derivation is multiplicative.** Neither associativity
nor commutativity of the multiplication is required. -/
theorem locallyNilpotentExp_mul_of_leibniz (hleib : ∀ x y : A, f (x * y) = f x * y + x * f y)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) (x y : A) :
    locallyNilpotentExp f hf (x * y) = locallyNilpotentExp f hf x * locallyNilpotentExp f hf y := by
  obtain ⟨n, hx⟩ := hf x
  obtain ⟨m, hy⟩ := hf y
  rw [locallyNilpotentExp_apply_eq_sum f hf (pow_apply_mul_eq_zero_of_leibniz hleib hx hy),
    locallyNilpotentExp_apply_eq_sum f hf hx, locallyNilpotentExp_apply_eq_sum f hf hy, sum_mul_sum,
    ← TauCeti.sum_range_add_antidiagonal_of_support n m
      fun ij ↦ ((ij.1 ! : ℚ)⁻¹ • (f ^ ij.1) x) * ((ij.2 ! : ℚ)⁻¹ • (f ^ ij.2) y)]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [pow_apply_mul_of_leibniz hleib, smul_sum]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hl := map_rat_smul (AddMonoidHom.mulRight ((ij.2 ! : ℚ)⁻¹ • (f ^ ij.2) y))
      (ij.1 ! : ℚ)⁻¹ ((f ^ ij.1) x)
    have hr := map_rat_smul (AddMonoidHom.mulLeft ((f ^ ij.1) x)) (ij.2 ! : ℚ)⁻¹ ((f ^ ij.2) y)
    simp only [AddMonoidHom.mulRight_apply, AddMonoidHom.coe_mulLeft] at hl hr
    rw [hl, hr, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
      Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.1 hij)]
  · rintro i j (h | h)
    · simp only [pow_map_zero_of_le h hx, smul_zero, zero_mul]
    · simp only [pow_map_zero_of_le h hy, smul_zero, mul_zero]

end Module.End
