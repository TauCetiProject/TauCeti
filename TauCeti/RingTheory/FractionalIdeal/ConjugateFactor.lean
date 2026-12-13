/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Radical

/-!
# Inverting a factor of an ideal and its conjugate

For a nonzero ideal `I` of a domain `R` and `J = I e(I)` with `I` supported at primes containing
an element `b` coprime to `e b`, the inverse of `I` is `I⁻¹ = 1 + (e b)^j J⁻¹` for any `j` with
`(b * e b)^j ∈ J`, where `1` is the unit fractional ideal `R` (`Ideal.conjugate_factor_inv_eq`).
It is the case `C = e(I)`, `a = (e b)^j` of the inverse formula `I⁻¹ = 1 + a (I C)⁻¹` for
`a ∈ C` coprime to `I` (`Ideal.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv`).

The statement does not need `I` to be invertible. It is adapted from Tau Ceti PR #50771 by
sqrt-of-2.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

/-- The inverse of a factor `I` whose primes all contain `b`, with `b` coprime to `e b`, is the
sum of the unit fractional ideal `R` and the inverse of `J` scaled by the conjugate power
`(e b)^j`. Here `J` is the product of `I` and its image under `e`, and contains `(b * e b)^j`. -/
theorem conjugate_factor_inv_eq {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (e : R →+* R) {J : Ideal R} {b : R} {j : ℕ}
    (hprod : I * I.map e = J) (hsupport : ∀ P : Ideal R, P.IsPrime → I ≤ P → b ∈ P)
    (hb : IsCoprime b (e b)) (hj : (b * e b) ^ j ∈ J) :
    (I : FractionalIdeal R⁰ K)⁻¹ =
      1 + FractionalIdeal.spanSingleton R⁰ (algebraMap R K ((e b) ^ j)) *
        (J : FractionalIdeal R⁰ K)⁻¹ := by
  have hcop : I ⊔ span {(e b) ^ j} = ⊤ :=
    sup_span_singleton_pow_eq_top_of_forall_prime hb hsupport j
  have hcop' : I.map e ⊔ span {b ^ j} = ⊤ :=
    sup_span_singleton_pow_eq_top_of_forall_prime hb.symm
    (fun P hP hIP ↦ hsupport (P.comap e) (hP.comap e) (map_le_iff_le_comap.mp hIP)) j
  have hin : (e b) ^ j ∈ I.map e := by
    refine (span_singleton_le_iff_mem _).mp (le_of_sup_eq_top_of_mul_le hcop' ?_)
    rw [span_singleton_mul_span_singleton, ← mul_pow, span_singleton_le_iff_mem]
    exact (mul_le_right (I := I)) (hprod ▸ hj)
  obtain ⟨hb₀, heb₀⟩ := hb.ne_zero_and_map_ne_zero
  have hI : I ≠ ⊥ := fun h ↦
    pow_ne_zero _ (mul_ne_zero hb₀ heb₀) (mem_bot.mp (by simpa [← hprod, h] using hj))
  exact hprod ▸ I.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv K hin hcop hI

end Ideal
