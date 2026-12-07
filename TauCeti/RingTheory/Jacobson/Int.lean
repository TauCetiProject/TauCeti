/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ring

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# The integers are a Jacobson ring

Every nonzero prime ideal of the integers is maximal. The zero ideal is an intersection of
maximal ideals, since every nonzero integer has absolute value smaller than some prime.
Consequently, maximal ideals of finitely generated algebras over the integers have finite
residue fields.
-/

public section

open Ideal

/-- The integers are a Jacobson ring. -/
instance Int.instIsJacobsonRing : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  rcases eq_or_ne P ⊥ with rfl | hP₀
  · refine le_antisymm (fun x hx => mem_bot.mpr ?_) bot_le
    by_contra hx₀
    obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hprime := Nat.prime_iff_prime_int.mp hpPrime
    have hm : (span {(p : ℤ)}).IsMaximal :=
      ((span_singleton_prime hprime.ne_zero).mpr hprime).isMaximal (by simp [hpPrime.ne_zero])
    have hdvd : (p : ℤ) ∣ x :=
      mem_span_singleton.mp (mem_sInf.mp hx ⟨bot_le, hm⟩)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx₀)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
    omega
  · have : P.IsMaximal := hP.isMaximal hP₀
    exact jacobson_eq_self_of_isMaximal

/-- The residue field at a maximal ideal of a finite-type `ℤ`-algebra is finite. -/
theorem Ideal.finite_quotient_of_isMaximal_of_finiteType_int {A : Type*} [CommRing A]
    [inst : Algebra ℤ A] [Algebra.FiniteType ℤ A] (P : Ideal A) [P.IsMaximal] :
    Finite (A ⧸ P) := by
  -- Use the canonical integer action when passing between the quotient modules.
  cases Subsingleton.elim inst (Ring.toIntAlgebra A)
  let := Ideal.Quotient.field P
  have hP : (P.under ℤ).IsMaximal := P.isMaximal_under_of_finiteType ℤ
  have : Finite (ℤ ⧸ P.under ℤ) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hP Int.not_isField)
  have : Module.Finite ℤ (A ⧸ P) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ P)
  have : Module.Finite (ℤ ⧸ P.under ℤ) (A ⧸ P) := .of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ℤ ⧸ P.under ℤ)
