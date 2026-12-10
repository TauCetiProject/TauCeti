/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Ideal.ConjugateFactor
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Radical

/-!
# Inverting a factor of an ideal and its conjugate

For a nonzero ideal `I` of a Dedekind domain `R` and `J = I C`, an element `a ∈ C` coprime to `I`
gives `I⁻¹ = 1 + a J⁻¹`, where `1` is the unit fractional ideal `R`
(`Ideal.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv`). For `J = I e(I)` with `I` supported at
primes containing an element `b` coprime to `e b`, this gives `I⁻¹ = 1 + (e b)^j J⁻¹` for any
`j` with `(b * e b)^j ∈ J` (`Ideal.conjugate_factor_inv_eq`).

Both statements and proofs are adapted from Tau Ceti PR #50771 by sqrt-of-2.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

/-- For a nonzero ideal `I`, if `a` belongs to the complementary factor `C` and is coprime to
`I`, the inverse of `I` is the sum of the unit fractional ideal `R` and `a` times the inverse of
the product `I * C`. -/
theorem inv_coeIdeal_eq_one_add_spanSingleton_mul_inv {R : Type*} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Ideal R} {a : R} (ha : a ∈ C) (hcop : I ⊔ span {a} = ⊤) (hI₀ : I ≠ ⊥) :
    (I : FractionalIdeal R⁰ K)⁻¹ =
      1 + FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) *
        (↑(I * C) : FractionalIdeal R⁰ K)⁻¹ := by
  by_cases hC : C = ⊥
  · have ha₀ := Ideal.mem_bot.mp (hC ▸ ha)
    have hI : I = ⊤ := by simpa [ha₀] using hcop
    simp [ha₀, hI]
  have hspan : I * C ⊔ span {a} = C := by
    rw [mul_sup_eq_of_coprime_left hcop, sup_eq_left.mpr ((span_singleton_le_iff_mem C).mpr ha)]
  have hsum : (↑(I * C) : FractionalIdeal R⁰ K) +
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) = C := by
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_span_singleton] using
      congrArg (fun J : Ideal R ↦ (J : FractionalIdeal R⁰ K)) hspan
  have hI : (I : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI₀
  have hJ : (↑(I * C) : FractionalIdeal R⁰ K) ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_mul]
    exact mul_ne_zero hI (FractionalIdeal.coeIdeal_ne_zero.mpr hC)
  apply (mul_left_inj' hJ).mp
  calc
    _ = (C : FractionalIdeal R⁰ K) := by
      rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
    _ = _ := by rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hJ, mul_one, hsum]

/-- The inverse of a factor `I` whose primes all contain `b`, with `b` coprime to `e b`, is the
sum of the unit fractional ideal `R` and the inverse of `J` scaled by the conjugate power
`(e b)^j`. Here `J` is the product of `I` and its image under `e`, and contains `(b * e b)^j`. -/
theorem conjugate_factor_inv_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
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
