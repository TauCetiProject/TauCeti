/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Prime.Defs

/-!
# Clearing denominators using a prime of a subalgebra

An element lies in a subalgebra if a power of an ambient-regular prime clears it into that
subalgebra and a second clearing factor is not divisible by the prime.

## References

* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 3.
* AxiomMath, *ClusterAlgebras*, `ClusterAlgebras/LaurentPhenomenon/StepOne.lean` at
  `c597eceb9b394614005208ea9c62fd4cfff7b589`.
-/

public section

namespace Subalgebra

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- An element is in the subalgebra if a power of a prime regular in the ambient semiring
clears it into the subalgebra and another clearing factor is not divisible by that prime. -/
theorem mem_of_mul_prime_pow_mem_of_mul_mem (A : Subalgebra R B) {p q : A}
    (hp : Prime p) (hregular : IsRightRegular (p : B)) (hn : ¬ p ∣ q)
    {x : B} {n : ℕ} (hpow : x * (p : B) ^ n ∈ A) (hq : x * (q : B) ∈ A) : x ∈ A := by
  induction n with
  | zero => simpa only [pow_zero, mul_one] using hpow
  | succ n ih =>
    let a : A := ⟨x * (p : B) ^ (n + 1), hpow⟩
    let b : A := ⟨x * (q : B), hq⟩
    have hd : p ∣ a * q := by
      refine ⟨b * p ^ n, Subtype.ext ?_⟩
      simp only [a, b, Subalgebra.coe_mul, Subalgebra.coe_pow, pow_succ]
      ac_rfl
    obtain ⟨w, hw⟩ := (hp.dvd_or_dvd hd).resolve_right hn
    have hw' : x * (p : B) ^ n * (p : B) = (w : B) * (p : B) := by
      simpa only [a, Subalgebra.coe_mul, pow_succ, ← mul_assoc, mul_comm (p : B) (w : B)] using
        congrArg Subtype.val hw
    exact ih ((hregular hw').symm ▸ w.property)

end Subalgebra
