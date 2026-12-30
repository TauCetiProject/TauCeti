/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility

/-!
# Elements divisible by every power of a nilpotent element

In a monoid with zero, let `τ` be nilpotent. An element `b` vanishes if `τ ∣ g` whenever
`b = τ ^ i * g` with `τ ^ i ≠ 0`, since then `τ ^ i ∣ b` for every `i`. This is how a lowest-order
coefficient in `τ` is shown to exist.

## Main results

* `IsNilpotent.eq_zero_of_forall_eq_pow_mul_dvd`: in a monoid with zero, an element whose
  cofactors with respect to a nilpotent `τ` are all divisible by `τ` vanishes.

## References

Adapted from `New.Variety.eq_zero_of_dvd_cofactor` in
`src/Lib/Shimura/Deformation/TangentCount.lean` of leanprover-community/riemann-hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

namespace IsNilpotent

/-- In a monoid with zero, let `τ` be nilpotent and `b` an element such that `τ` divides `g`
whenever `b = τ ^ i * g` with `τ ^ i ≠ 0`. Then `b = 0`. -/
theorem eq_zero_of_forall_eq_pow_mul_dvd {M : Type*} [MonoidWithZero M] {τ b : M}
    (hτ : IsNilpotent τ) (h_dvd : ∀ (i : ℕ) (g : M), b = τ ^ i * g → τ ^ i ≠ 0 → τ ∣ g) :
    b = 0 := by
  obtain ⟨N, hN⟩ := hτ
  -- By induction, `τ ^ i ∣ b` for every `i`.
  have h_pow (i : ℕ) : τ ^ i ∣ b := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases hi : τ ^ i = 0
      · simp [hg, hi]
      · simpa only [hg, _root_.pow_succ] using mul_dvd_mul_left _ (h_dvd i g hg hi)
  exact zero_dvd_iff.mp (by simpa [hN] using h_pow N)

end IsNilpotent
