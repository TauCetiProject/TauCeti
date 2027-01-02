/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Derivation.DerivationIdeal

/-!
# Derivative ideals and division by an exceptional factor

A lift of each derivation scaled by a regular element controls the derivative ideal after
division by a power of that element. Iteration gives the local algebra used in the
derivative-transform argument of Bierstone and Milman, Proposition 4.12.
-/

public section

namespace Ideal

open Function

variable {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
  [Algebra k A] [Algebra k B]

/-- If each derivation lifts after multiplying by the image of a regular factor, taking
derivative ideals reduces the required exponent of that factor by one. -/
theorem map_derivativeIdeal_le_span_singleton_pow_mul
    (I : Ideal A) (f : A →+* B) (t : A) (ht : IsLeftRegular (f t))
    (hlift : ∀ D : Derivation k A A, ∃ E : Derivation k B B,
      ∀ x : A, E (f x) = f t * f (D x))
    {J : Ideal B} {n : ℕ} (h : I.map f ≤ span {f t} ^ (n + 1) * J) :
    (I.derivativeIdeal k).map f ≤ span {f t} ^ n * J.derivativeIdeal k := by
  have hf {x : A} (hx : x ∈ I) : ∃ z ∈ J, f t ^ (n + 1) * z = f x := by
    have hm := h (Ideal.mem_map_of_mem f hx)
    rwa [span_singleton_pow, mem_span_singleton_mul] at hm
  rw [span_singleton_pow, map_le_iff_le_comap, derivativeIdeal_le_iff]
  constructor
  · intro x hx
    obtain ⟨z, hz, heq⟩ := hf hx
    exact mem_span_singleton_mul.mpr
      ⟨f t * z, (J.derivativeIdeal k).mul_mem_left _ (le_derivativeIdeal k J hz),
        by rwa [← mul_assoc, ← pow_succ]⟩
  · intro D x hx
    obtain ⟨z, hz, heq⟩ := hf hx
    obtain ⟨E, hE⟩ := hlift D
    let b := E z + ((n + 1 : ℕ) : B) * f (D t) * z
    have hb : b ∈ J.derivativeIdeal k :=
      (J.derivativeIdeal k).add_mem (apply_mem_derivativeIdeal k E hz)
        ((J.derivativeIdeal k).mul_mem_left _ (le_derivativeIdeal k J hz))
    refine mem_span_singleton_mul.mpr ⟨b, hb, ht ?_⟩
    have hpow : E (f t ^ (n + 1)) = f t ^ (n + 1) * (((n + 1 : ℕ) : B) * f (D t)) := by
      rw [E.leibniz_pow, hE t]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, pow_succ]
      ring
    calc
      f t * (f t ^ n * b) = E (f t ^ (n + 1) * z) := by
        rw [E.leibniz, hpow]
        simp only [b, smul_eq_mul, pow_succ]
        ring
      _ = E (f x) := congrArg E heq
      _ = f t * f (D x) := hE x

/-- Each iteration of the derivative ideal removes one power of a regular factor when
all derivations admit lifts scaled by that factor. -/
theorem map_iterate_derivativeIdeal_le_span_singleton_pow_mul
    (I : Ideal A) (f : A →+* B) (t : A) (ht : IsLeftRegular (f t))
    (hlift : ∀ D : Derivation k A A, ∃ E : Derivation k B B,
      ∀ x : A, E (f x) = f t * f (D x))
    (J : Ideal B) (j n : ℕ) (h : I.map f ≤ span {f t} ^ (n + j) * J) :
    ((derivativeIdeal k)^[j] I).map f ≤ span {f t} ^ n * (derivativeIdeal k)^[j] J := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    have h' : I.map f ≤ span {f t} ^ (n + 1 + j) * J := by
      rwa [show n + 1 + j = n + (j + 1) by omega]
    simpa only [iterate_succ_apply'] using
      ((derivativeIdeal k)^[j] I).map_derivativeIdeal_le_span_singleton_pow_mul
        f t ht hlift (ih (n + 1) h')

end Ideal
