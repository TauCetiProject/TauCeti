/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ring

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.KrullDimension.PID

/-!
# The integers are a Jacobson ring

Every nonzero prime ideal of the integers is maximal. The zero ideal is an intersection of
maximal ideals, since every nonzero integer has absolute value smaller than some prime.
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
