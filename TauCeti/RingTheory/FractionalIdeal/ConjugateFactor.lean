/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Radical

/-!
# Inverting a factor of an ideal and its conjugate

For a nonzero ideal `I` of a domain `R` and `J = I C`, an element `a ∈ C` coprime to `I`
gives `I⁻¹ = 1 + a J⁻¹`, where `1` is the unit fractional ideal `R`
(`Ideal.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv`). For `J = I e(I)` with `I` supported at
primes containing an element `b` coprime to `e b`, this gives `I⁻¹ = 1 + (e b)^j J⁻¹` for any
`j` with `(b * e b)^j ∈ J` (`Ideal.conjugate_factor_inv_eq`).

Neither statement needs `I` to be invertible: both inclusions follow from the description of
`I⁻¹` as `{x | x I ⊆ R}`. Both statements are adapted from Tau Ceti PR #50771 by sqrt-of-2.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

/-- For a nonzero ideal `I` of a domain, if `a` belongs to the complementary factor `C` and is
coprime to `I`, the inverse of `I` is the sum of the unit fractional ideal `R` and `a` times the
inverse of the product `I * C`. -/
theorem inv_coeIdeal_eq_one_add_spanSingleton_mul_inv {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Ideal R} {a : R} (ha : a ∈ C) (hcop : I ⊔ span {a} = ⊤) (hI₀ : I ≠ ⊥) :
    (I : FractionalIdeal R⁰ K)⁻¹ =
      1 + FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) *
        (↑(I * C) : FractionalIdeal R⁰ K)⁻¹ := by
  open FractionalIdeal in
  by_cases hC : C = ⊥
  · have ha₀ := Ideal.mem_bot.mp (hC ▸ ha)
    have hI : I = ⊤ := by simpa [ha₀] using hcop
    simp [ha₀, hI]
  have hI : (I : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI₀
  have hJ : (↑(I * C) : FractionalIdeal R⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.mpr (mul_ne_zero_iff.mpr ⟨hI₀, hC⟩)
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- Write `1 = i + r * a` with `i ∈ I`; then `x = x * i + a * (r * x)`.
    obtain ⟨i, hi, _, hy, hiy⟩ := Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top (x := (1 : R)))
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
    rw [mem_inv_iff hI] at hx
    refine (mem_add _ _ _).mpr ⟨_, hx _ (mem_coeIdeal_of_mem _ hi), _,
      mem_singleton_mul.mpr ⟨algebraMap R K r * x, (mem_inv_iff hJ).mpr fun z hz ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨z, hz', rfl⟩ := (mem_coeIdeal _).mp hz
      obtain ⟨t, ht⟩ := (mem_one_iff _).mp (hx _ (mem_coeIdeal_of_mem _ (mul_le_inf hz').1))
      rw [mul_assoc, ← ht, ← map_mul]
      exact coe_mem_one _ _
    · have h1 := congrArg (algebraMap R K) hiy
      simp only [map_add, map_mul, map_one] at h1
      calc _ = x * (algebraMap R K i + algebraMap R K r * algebraMap R K a) := by ring
        _ = x := by rw [h1, mul_one]
  rw [inv_eq (I := (I : FractionalIdeal R⁰ K)), le_div_iff_mul_le hI, add_mul, one_mul,
    ← sup_eq_add]
  refine sup_le coeIdeal_le_one ?_
  calc spanSingleton R⁰ (algebraMap R K a) * (↑(I * C))⁻¹ * ↑I
      = (↑(I * C))⁻¹ * ↑(span {a} * I) := by
        simp only [coeIdeal_mul, coeIdeal_span_singleton]; ring
    _ ≤ (↑(I * C))⁻¹ * ↑(I * C) := by
      refine mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr ?_) _
      rw [mul_comm]
      exact mul_mono_right ((span_singleton_le_iff_mem C).mpr ha)
    _ ≤ 1 := by rw [inv_eq, mul_comm]; exact mul_one_div_le_one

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
