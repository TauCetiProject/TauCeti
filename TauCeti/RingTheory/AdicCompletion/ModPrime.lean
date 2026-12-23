/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Reduction modulo `p` of `p`-adically separated rings

Let `p` be a prime number. A nonzero `p`-adically separated ring `A` has a reduction `A ⧸ (p)` of
characteristic `p` (`IsHausdorff.charP_quotient_span_natCast`); without separatedness this fails, as
`ℚ ⧸ (p) = 0`. Ring homomorphisms into a `p`-adically separated ring are determined modulo `p` if
every element of the reduction of the source is a `p`-th power
(`RingHom.eq_of_natCast_dvd_sub`). This fails for `ℤ_p⟦X⟧`, whose endomorphisms `X ↦ X` and
`X ↦ X + p X` agree modulo `p`.
-/

public section

open Ideal

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The reduction `A ⧸ (p)` of a nonzero `p`-adically separated ring `A` has characteristic `p`. -/
theorem IsHausdorff.charP_quotient_span_natCast [Fact p.Prime] [Nontrivial A]
    (h : IsHausdorff (span {(p : A)}) A) :
    CharP (A ⧸ span {(p : A)}) p :=
  CharP.quotient A p fun hp ↦ not_subsingleton A <|
    IsHausdorff.subsingleton (R := A) (by rwa [← span_singleton_eq_top.2 hp])

/-- Let every element of `A ⧸ (p)` be a `p`-th power, and let `B` be `p`-adically separated. Two
ring homomorphisms `A → B` which agree modulo `p` are equal. -/
theorem RingHom.eq_of_natCast_dvd_sub [IsHausdorff (span {(p : B)}) B]
    (hA : Function.Surjective fun x : A ⧸ span {(p : A)} ↦ x ^ p) {f g : A →+* B}
    (h : ∀ x, (p : B) ∣ f x - g x) : f = g := by
  suffices key : ∀ n x, (p : B) ^ (n + 1) ∣ f x - g x from RingHom.ext fun x ↦ sub_eq_zero.1 <|
    IsHausdorff.eq_zero_of_forall_pow_dvd (p : B) fun n ↦ (pow_dvd_pow _ n.le_succ).trans (key n x)
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x
    -- write `x = y ^ p + p z`
    obtain ⟨y, hy⟩ := hA (Ideal.Quotient.mk _ x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz⟩ : (p : A) ∣ x - y ^ p := by
      rw [← mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hy, map_pow]
    obtain rfl : x = y ^ p + p * z := by rw [← hz]; ring
    have h₁ : (p : B) ^ (n + 2) ∣ f y ^ p - g y ^ p := by
      rw [← geom_sum₂_mul, pow_succ']
      exact mul_dvd_mul (dvd_geom_sum₂_self (h y)) (ih y)
    have h₂ : (p : B) ^ (n + 2) ∣ p * (f z - g z) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih z)
    convert dvd_add h₁ h₂ using 1
    simp only [map_add, map_mul, map_pow, map_natCast]
    ring
